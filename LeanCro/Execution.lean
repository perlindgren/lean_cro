import Lean

namespace CRO

structure Method where
  object : String
  name : String
  deriving Repr, DecidableEq

inductive CallKind where
  | sync
  | async
  deriving Repr, DecidableEq, Inhabited

structure Call where
  caller : Method
  callee : Method
  kind : CallKind
  deriving Repr, DecidableEq

structure ObjectInfo where
  name : String
  implementation : String
  links : List (String × String)
  deriving Repr, DecidableEq

structure MethodInfo where
  method : Method
  kind : CallKind
  stateful : Bool
  deriving Repr, DecidableEq

structure Model where
  objects : List ObjectInfo
  methods : List MethodInfo
  calls : List Call
  startup : Method
  deriving Repr

private def synchronousMethods (calls : List Call) : Nat → List Method → List Method → List Method
  | 0, _, visited => visited
  | _, [], visited => visited
  | fuel + 1, frontier, visited =>
    let visited := frontier ++ visited
    let next := calls.filterMap fun edge =>
      if edge.kind == .sync && frontier.contains edge.caller && !visited.contains edge.callee then
        some edge.callee
      else none
    synchronousMethods calls fuel next.eraseDups visited

/-- The conservative object-state footprint, following synchronous calls only. -/
def Model.resources (model : Model) (entry : Method) : List String :=
  let reachable := synchronousMethods model.calls model.methods.length [entry] []
  (model.methods.filterMap fun info =>
    if info.stateful && reachable.contains info.method then some info.method.object else none).eraseDups

structure Ticket where
  id : Nat
  target : Method
  deriving Repr, DecidableEq

inductive Event where
  | entered (method : Method)
  | returned (method : Method)
  | queued (ticket : Ticket)
  | dispatched (ticket : Ticket)
  | output (line : String)
  deriving Repr, DecidableEq

structure Pending (Message : Type) where
  ticket : Ticket
  message : Message

structure Machine (State Message : Type) where
  private mk ::
  store : State
  pending : List (Pending Message)
  nextId : Nat
  /-- Newest event first. Use `trace` to read in execution order. -/
  private history : List Event
  private pendingWasQueued : ∀ entry ∈ pending, .queued entry.ticket ∈ history

def Machine.initial (store : State) : Machine State Message :=
  ⟨store, [], 0, [], by simp⟩

def Machine.trace (machine : Machine State Message) : List Event :=
  machine.history.reverse

def Machine.pendingCount (machine : Machine State Message) : Nat :=
  machine.pending.length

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

def readField (field : State → α) : Execution State Message α :=
  return field (← get).store

def updateStore (update : State → State) : Execution State Message Unit :=
  modify fun machine => { machine with store := update machine.store }

private def Machine.record (machine : Machine State Message) (event : Event) : Machine State Message :=
  { machine with
    history := event :: machine.history
    pendingWasQueued := fun entry member => List.mem_cons_of_mem _ (machine.pendingWasQueued entry member) }

instance : MonadLift ConsoleCommand (Execution State Message) where
  monadLift command := fun machine =>
    (command.result, command.lines.foldl (fun machine line => machine.record (.output line)) machine)

def observe (method : Method) (handler : Execution State Message α) : Execution State Message α := do
  modify (·.record (.entered method))
  let result ← handler
  modify (·.record (.returned method))
  return result

def enqueue (target : Method) (message : Message) : Execution State Message Unit := fun machine => Id.run do
  let ticket : Ticket := ⟨machine.nextId, target⟩
  let entry : Pending Message := ⟨ticket, message⟩
  return ((), {
    machine with
    pending := machine.pending ++ [entry]
    nextId := machine.nextId + 1
    history := .queued ticket :: machine.history
    pendingWasQueued := by
      intro candidate member
      rcases List.mem_append.mp member with member | member
      · exact List.mem_cons_of_mem _ (machine.pendingWasQueued candidate member)
      · have : candidate = entry := by simpa using member
        subst candidate
        exact List.mem_cons_self
  })

/-- An item is removed and recorded as dispatched before its handler runs. -/
def dequeue : Execution State Message (Option (Pending Message)) := fun machine =>
  match same : machine.pending with
  | [] => (none, machine)
  | entry :: rest => (some entry, {
      machine with
      pending := rest
      history := .dispatched entry.ticket :: machine.history
      pendingWasQueued := by
        intro candidate member
        apply List.mem_cons_of_mem
        apply machine.pendingWasQueued
        rw [same]
        exact List.mem_cons_of_mem _ member
    })

theorem dequeued_was_queued (machine : Machine State Message) (entry : Pending Message)
    (found : (dequeue.run machine).1 = some entry) :
    .queued entry.ticket ∈ machine.trace := by
  apply machine.pending_was_queued
  unfold StateT.run dequeue at found
  split at found
  · contradiction
  · rename_i head tail same
    have eq : head = entry := Option.some.inj found
    subst entry
    rw [same]
    exact List.mem_cons_self

def step (dispatch : Message → Execution State Message Unit) : Execution State Message Bool := do
  match ← dequeue with
  | none => return false
  | some entry =>
    dispatch entry.message
    return true

def drain (dispatch : Message → Execution State Message Unit) :
    Nat → Execution State Message Nat
  | 0 => pure 0
  | fuel + 1 => do
    if ← step dispatch then return 1 + (← drain dispatch fuel)
    else return 0

def outputLines (trace : List Event) : List String :=
  trace.filterMap fun
    | .output line => some line
    | _ => none

end CRO
