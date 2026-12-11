import Lean

namespace CRO

structure Method where
  object : String
  name : String
  deriving Repr, DecidableEq, Inhabited, Lean.ToExpr

inductive CallKind where
  | sync
  | async
  deriving Repr, DecidableEq, Inhabited, Lean.ToExpr

structure Call where
  caller : Method
  callee : Method
  kind : CallKind
  deriving Repr, DecidableEq, Lean.ToExpr

structure ObjectInfo where
  name : String
  implementation : String
  links : List (String × String)
  deriving Repr, DecidableEq, Lean.ToExpr

structure MethodInfo where
  method : Method
  kind : CallKind
  stateful : Bool
  deriving Repr, DecidableEq, Inhabited, Lean.ToExpr

structure Model where
  objects : List ObjectInfo
  methods : List MethodInfo
  calls : List Call
  startup : Method
  inputs : List (String × Method) := []
  idle : Option Method := none
  deriving Repr, Lean.ToExpr

private def reachableMethods (calls : List Call) : Nat → List Method → List Method → List Method
  | 0, _, visited => visited
  | _, [], visited => visited
  | fuel + 1, frontier, visited =>
    let visited := frontier ++ visited
    let next := calls.filterMap fun edge =>
      if frontier.contains edge.caller && !visited.contains edge.callee then
        some edge.callee
      else none
    reachableMethods calls fuel next.eraseDups visited

/-- The conservative object-state footprint, following synchronous calls only. -/
def Model.resources (model : Model) (entry : Method) : List String :=
  let reachable := reachableMethods (model.calls.filter (·.kind == .sync)) model.methods.length [entry] []
  (model.methods.filterMap fun info =>
    if info.stateful && reachable.contains info.method then some info.method.object else none).eraseDups

/-- The relative deadline in microseconds that determines a task's static preemption level. -/
inductive TaskDeadline where
  | finite (microseconds : Nat)
  | infinite
  | unresolved
  deriving Repr, DecidableEq, Lean.ToExpr

inductive TaskKind where
  | startup
  | idle
  | input (port : String)
  | message
  deriving Repr, DecidableEq, Lean.ToExpr

structure SRPTask where
  kind : TaskKind
  entry : Method
  deadline : TaskDeadline
  /-- Larger numbers denote higher priorities. Zero denotes startup or idle. -/
  priority : Nat
  resources : List String
  deriving Repr, DecidableEq, Lean.ToExpr

structure SRPPlan where
  tasks : List SRPTask
  /-- Each resource's ceiling is the highest priority of a task that can claim it. -/
  ceilings : List (String × Nat)
  deriving Repr, DecidableEq, Lean.ToExpr

/-- Build the SRP task and ceiling tables or report message handlers with unresolved deadlines. -/
def Model.analyzeSRP (model : Model) (sends : List (Method × Method × TaskDeadline)) :
    Except (List Method) SRPPlan := do
  let roots := model.startup :: model.idle.toList ++ model.inputs.map Prod.snd
  let reachable := reachableMethods model.calls model.methods.length roots []
  let messages := (sends.filterMap fun (source, target, deadline) =>
    if reachable.contains source then some (target, deadline) else none).eraseDups
  let unresolved := messages.filterMap fun (target, deadline) =>
    if deadline == .unresolved then some target else none
  unless unresolved.isEmpty do
    throw unresolved
  let deadlines := (messages.filterMap fun (_, deadline) =>
    match deadline with
    | .finite duration => some duration
    | _ => none).eraseDups
  let hasInfinite := !model.inputs.isEmpty || messages.any (fun (_, deadline) => deadline == .infinite)
  let task (kind : TaskKind) (entry : Method) (deadline : TaskDeadline) : SRPTask :=
    let priority := if kind == .startup || kind == .idle then 0 else
      match deadline with
      | .finite duration => 1 + hasInfinite.toNat + (deadlines.filter (duration < ·)).length
      | _ => 1
    ⟨kind, entry, deadline, priority, model.resources entry⟩
  let tasks := task .startup model.startup .infinite ::
    (model.idle.toList.map fun entry => task .idle entry .infinite) ++
    (model.inputs.map fun (port, entry) => task (.input port) entry .infinite) ++
    (messages.map fun (entry, deadline) => task .message entry deadline)
  let ceilings := model.objects.filterMap fun object =>
    let claiming := tasks.filter fun task => task.kind != .startup && task.resources.contains object.name
    if claiming.isEmpty then none
    else some (object.name, claiming.foldl (fun ceiling task => max ceiling task.priority) 0)
  return ⟨tasks, ceilings⟩

structure Ticket where
  id : Nat
  target : Method
  deriving Repr, DecidableEq

inductive Event where
  | entered (method : Method)
  | returned (method : Method)
  | queued (ticket : Ticket)
  | scheduled (ticket : Ticket) (release : Nat)
  | cancelled (ticket : Ticket)
  | dispatched (ticket : Ticket)
  | input (port : String) (atTime : Nat)
  | output (line : String)
  deriving Repr, DecidableEq

structure Pending (Message : Type) where
  ticket : Ticket
  message : Message
  /-- Absolute baseline, in microseconds. -/
  release : Nat
  /-- Completion deadline relative to the baseline. None represents infinity. -/
  relativeDeadline : Option Nat := none

def Pending.absoluteDeadline (entry : Pending Message) : Option Nat :=
  entry.relativeDeadline.map (entry.release + ·)

structure Window where
  baseline : Nat
  relativeDeadline : Option Nat

/-- A send whose finite absolute deadline precedes its parent’s finite deadline. -/
structure DeadlineError where
  target : Method
  parent : Nat
  child : Nat
  deriving Repr, DecidableEq

structure Machine (State Message : Type) where
  private mk ::
  store : State
  /-- Monotonic time in microseconds. -/
  time : Nat
  pending : List (Pending Message)
  nextId : Nat
  /-- Newest event first. Use `trace` to read in execution order. -/
  private history : List Event
  private pendingWasQueued : ∀ entry ∈ pending, .queued entry.ticket ∈ history
  activeWindow : Option Window := none
  /-- The first deadline violation encountered during execution. -/
  deadlineError : Option DeadlineError := none

def Machine.initial (store : State) : Machine State Message :=
  ⟨store, 0, [], 0, [], by simp, none, none⟩

def Machine.trace (machine : Machine State Message) : List Event :=
  machine.history.reverse

def Machine.pendingCount (machine : Machine State Message) : Nat :=
  machine.pending.length

def Machine.nextRelease (machine : Machine State Message) : Option Nat :=
  machine.pending.head?.map Pending.release

theorem Machine.pending_was_queued (machine : Machine State Message)
    (entry : Pending Message) (pending : entry ∈ machine.pending) :
    .queued entry.ticket ∈ machine.trace :=
  List.mem_reverse.mpr (machine.pendingWasQueued entry pending)

/-- A pure model of platform output. A host or embedded backend interprets its lines. -/
structure ConsoleCommand (α : Type) where
  result : α
  lines : List String

structure Console where
  println : String → ConsoleCommand Unit

def Console.capture : Console :=
  ⟨fun line => ⟨(), [line]⟩⟩

def Console.silent : Console :=
  ⟨fun _ => ⟨(), []⟩⟩

abbrev Execution (State Message α : Type) := StateM (Machine State Message) α

/-- A sleep request supplied by the platform environment. -/
inductive IdleSleep : Type → Type
  | forMilliseconds (duration : UInt32) : IdleSleep Unit

/-- The runtime's interpretation of a sleep request, including any dispatch while waiting. -/
structure IdlePlatform (State Message : Type) where
  sleep : UInt32 → Machine State Message → IO (Machine State Message)

private abbrev IdleHostM (State Message : Type) :=
  ReaderT (IdlePlatform State Message) (StateT (Machine State Message) IO)

/-- Execution of a divergent idle body with explicitly lifted environment operations. -/
def IdleExecution (State Message α : Type) := IdleHostM State Message α

instance : Monad (IdleExecution State Message) :=
  inferInstanceAs (Monad (IdleHostM State Message))

instance : Lean.Order.MonadTail (IdleExecution State Message) :=
  inferInstanceAs (Lean.Order.MonadTail (IdleHostM State Message))

instance : Inhabited (IdleExecution State Message α) :=
  ⟨show IdleHostM State Message α from fun _ _ =>
    throw (IO.userError "uninitialized idle computation")⟩

def IdleExecution.run (action : IdleExecution State Message α)
    (platform : IdlePlatform State Message) (machine : Machine State Message) :
    IO (α × Machine State Message) :=
  StateT.run (ReaderT.run action platform) machine

def readIdleField (field : State → α) : IdleExecution State Message α :=
  show IdleHostM State Message α from fun _ machine => pure (field machine.store, machine)

def updateIdleStore (update : State → State) : IdleExecution State Message Unit :=
  show IdleHostM State Message Unit from fun _ machine =>
    pure ((), { machine with store := update machine.store })

instance : MonadLift (Execution State Message) (IdleExecution State Message) where
  monadLift action := show IdleHostM State Message _ from fun _ machine =>
    pure (action.run machine)

instance : MonadLift IdleSleep (IdleExecution State Message) where
  monadLift action := match action with
    | .forMilliseconds duration =>
      show IdleHostM State Message Unit from fun platform machine => do
        return ((), ← platform.sleep duration machine)

instance (priority := high) : MonadLift ConsoleCommand (IdleExecution State Message) where
  monadLift command := show IdleHostM State Message _ from fun _ machine => do
    let stdout ← IO.getStdout
    for line in command.lines do
      stdout.putStrLn line
    stdout.flush
    return (command.result, machine)

def milliseconds (amount : Nat) : Nat := amount * 1000

def seconds (amount : Nat) : Nat := milliseconds (amount * 1000)

def now : Execution State Message Nat :=
  return (← get).time

def advanceTo (time : Nat) : Execution State Message Unit :=
  modify fun machine => { machine with time := max machine.time time }

def readField (field : State → α) : Execution State Message α :=
  return field (← get).store

def updateStore (update : State → State) : Execution State Message Unit :=
  modify fun machine => { machine with store := update machine.store }

private def Machine.record (machine : Machine State Message) (event : Event) : Machine State Message :=
  { machine with
    history := event :: machine.history
    pendingWasQueued := fun entry member => List.mem_cons_of_mem _ (machine.pendingWasQueued entry member) }

instance : MonadLift ConsoleCommand (Execution State Message) where
  monadLift command := fun machine => (command.result, {
    machine with
    history := (command.lines.map Event.output).reverse ++ machine.history
    pendingWasQueued := fun entry member =>
      List.mem_append_right _ (machine.pendingWasQueued entry member)
  })

def observe (method : Method) (handler : Execution State Message α) : Execution State Message α := do
  modify (·.record (.entered method))
  let result ← handler
  modify (·.record (.returned method))
  return result

private def withWindow (window : Window) (handler : Execution State Message Unit) :
    Execution State Message Unit := fun machine =>
  let (_, next) := handler.run { machine with activeWindow := some window }
  ((), { next with activeWindow := machine.activeWindow })

def receiveInput (port : String) (handler : Execution State Message Unit) :
    Execution State Message Unit := do
  modify fun machine => machine.record (.input port machine.time)
  withWindow ⟨(← now), none⟩ handler

private def insertPending (item : Pending Message) : List (Pending Message) → List (Pending Message)
  | [] => [item]
  | head :: rest =>
    if item.release < head.release then item :: head :: rest else head :: insertPending item rest

private theorem mem_insertPending (item candidate : Pending Message) (pending : List (Pending Message)) :
    candidate ∈ insertPending item pending ↔ candidate = item ∨ candidate ∈ pending := by
  induction pending with
  | nil => simp [insertPending]
  | cons head rest ih =>
    simp only [insertPending]
    split <;> simp [ih, or_left_comm]

private def Machine.baseline (machine : Machine State Message) : Nat :=
  (machine.activeWindow.map Window.baseline).getD machine.time

private def enqueueWithDelay (delay : Nat) (deadline : Option Nat)
    (target : Method) (message : Message) :
    Execution State Message (Ticket × Bool) := fun machine => Id.run do
  let ticket : Ticket := ⟨machine.nextId, target⟩
  let release := machine.baseline + delay
  let entry : Pending Message := ⟨ticket, message, release, deadline⟩
  let parentDeadline := machine.activeWindow.bind fun window =>
    window.relativeDeadline.map (window.baseline + ·)
  if let (some child, some parent) := (entry.absoluteDeadline, parentDeadline) then
    if child < parent then
      let error := machine.deadlineError.orElse fun () => some ⟨target, parent, child⟩
      return ((ticket, false), { machine with nextId := machine.nextId + 1, deadlineError := error })
  return ((ticket, true), {
    machine with
    pending := insertPending entry machine.pending
    nextId := machine.nextId + 1
    history := .queued ticket :: machine.history
    pendingWasQueued := by
      intro candidate member
      rcases (mem_insertPending entry candidate machine.pending).mp member with eq | member
      · subst candidate
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (machine.pendingWasQueued candidate member)
  })

/-- Queue an immediate message and return its cancellation ticket. -/
def enqueueTicket (target : Method) (message : Message) : Execution State Message Ticket :=
  Prod.fst <$> enqueueWithDelay 0 none target message

def enqueue (target : Method) (message : Message) : Execution State Message Unit := do
  let _ ← enqueueTicket target message
  pure ()

/-- Preserve the identity of a finite-deadline send site for elaboration. -/
@[inline] def sendDeadline (_site : Nat) (duration : Nat) : Nat :=
  duration

def scheduleWithDeadline (delay : Nat) (deadline : Option Nat) (target : Method)
    (message : Message) : Execution State Message Ticket := do
  let (ticket, accepted) ← enqueueWithDelay delay deadline target message
  if accepted then
    modify fun machine => machine.record (.scheduled ticket (machine.baseline + delay))
  return ticket

def schedule (delay : Nat) (target : Method) (message : Message) : Execution State Message Ticket :=
  scheduleWithDeadline delay none target message

private def Machine.cancel (machine : Machine State Message) (ticket : Ticket) :
    Machine State Message :=
  if machine.pending.any (fun entry => entry.ticket == ticket) then
    { machine with
      pending := machine.pending.filter (fun entry => entry.ticket != ticket)
      pendingWasQueued := fun entry member => machine.pendingWasQueued entry (List.mem_filter.mp member).1
    }.record (.cancelled ticket)
  else machine

/-- Cancel a pending occurrence. A dispatched or already cancelled ticket has no effect. -/
def abort (ticket : Ticket) : Execution State Message Unit :=
  fun machine => ((), machine.cancel ticket)

theorem aborted_not_pending (machine : Machine State Message) (ticket : Ticket) (entry : Pending Message)
    (member : entry ∈ ((abort ticket).run machine).2.pending) : entry.ticket ≠ ticket := by
  intro same
  change entry ∈ (machine.cancel ticket).pending at member
  unfold Machine.cancel at member
  split at member
  · have retained := (List.mem_filter.mp member).2
    simp [same] at retained
  · rename_i missing
    exact missing (List.any_eq_true.mpr ⟨entry, member, by simp [same]⟩)

/-- Remove the earliest released occurrence before its handler runs. Ties are FIFO. -/
def dequeue : Execution State Message (Option (Pending Message)) := fun machine =>
  match same : machine.pending with
  | [] => (none, machine)
  | entry :: rest => if entry.release ≤ machine.time then (some entry, {
      machine with
      pending := rest
      history := .dispatched entry.ticket :: machine.history
      pendingWasQueued := by
        intro candidate member
        apply List.mem_cons_of_mem
        apply machine.pendingWasQueued
        rw [same]
        exact List.mem_cons_of_mem _ member
    }) else (none, machine)

theorem dequeued_was_queued (machine : Machine State Message) (entry : Pending Message)
    (found : (dequeue.run machine).1 = some entry) :
    .queued entry.ticket ∈ machine.trace := by
  apply machine.pending_was_queued
  unfold StateT.run dequeue at found
  split at found
  · contradiction
  · rename_i head tail same
    split at found
    · have eq : head = entry := Option.some.inj found
      subst entry
      rw [same]
      exact List.mem_cons_self
    · contradiction

def dispatchPending (dispatch : Message → Execution State Message Unit) (entry : Pending Message) :
    Execution State Message Unit :=
  withWindow ⟨entry.release, entry.relativeDeadline⟩ (dispatch entry.message)

def step (dispatch : Message → Execution State Message Unit) : Execution State Message Bool := do
  match ← dequeue with
  | none => return false
  | some entry =>
    dispatchPending dispatch entry
    return true

/-- A released queue head is dispatched without advancing the clock before the handler. -/
theorem step_ready (dispatch : Message → Execution State Message Unit)
    (machine : Machine State Message) (entry : Pending Message) (rest : List (Pending Message))
    (pending : machine.pending = entry :: rest) (ready : entry.release ≤ machine.time) :
    ∃ beforeHandler : Machine State Message,
      (step dispatch).run machine = (true, ((dispatchPending dispatch entry).run beforeHandler).2) ∧
      beforeHandler.time = machine.time := by
  have outcome : (dequeue.run machine).1 = some entry ∧ (dequeue.run machine).2.time = machine.time := by
    unfold StateT.run dequeue
    split
    · simp_all
    · rename_i head tail current
      obtain ⟨sameHead, sameTail⟩ := List.cons.inj (current.symm.trans pending)
      subst head tail
      simp [ready]
  cases pop : dequeue.run machine with
  | mk item next =>
    rw [pop] at outcome
    have same : item = some entry := outcome.1
    subst item
    refine ⟨next, ?_, outcome.2⟩
    simp [step, pop]
    rfl

theorem step_before_release (dispatch : Message → Execution State Message Unit)
    (machine : Machine State Message) (entry : Pending Message) (rest : List (Pending Message))
    (pending : machine.pending = entry :: rest) (waiting : machine.time < entry.release) :
    (step dispatch).run machine = (false, machine) := by
  have pop : dequeue.run machine = (none, machine) := by
    unfold StateT.run dequeue
    split
    · simp_all
    · rename_i head tail current
      obtain ⟨sameHead, sameTail⟩ := List.cons.inj (current.symm.trans pending)
      subst head tail
      simp [Nat.not_le.mpr waiting]
  simp [step, pop]
  rfl

def drain (dispatch : Message → Execution State Message Unit) :
    Nat → Execution State Message Nat
  | 0 => pure 0
  | fuel + 1 => do
    if (← get).deadlineError.isSome then return 0
    if ← step dispatch then return 1 + (← drain dispatch fuel)
    else return 0

def outputLines (trace : List Event) : List String :=
  trace.filterMap fun
    | .output line => some line
    | _ => none

/-- Read the buffered output and discard history, retaining enqueue records for pending messages. -/
def Machine.takeOutput (machine : Machine State Message) : List String × Machine State Message :=
  let keep : Event → Bool
    | .queued ticket => machine.pending.any fun entry => entry.ticket == ticket
    | _ => false
  (outputLines machine.trace, {
    machine with
    history := machine.history.filter keep
    pendingWasQueued := by
      intro entry member
      apply List.mem_filter.mpr
      exact ⟨machine.pendingWasQueued entry member, List.any_eq_true.mpr ⟨entry, member, by simp⟩⟩
  })

end CRO
