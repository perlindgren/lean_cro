import LeanCro.Static

open CRO

namespace AfterInt32Example

structure Startup where
  run : Request Unit

structure Counter where
  value : Request Int32
  increase : Request Unit
  decrease : Request Unit
  tick : Action

reactive LinkedCounter (env : Console) (id : Nat) (friend : Ref Counter) : Counter where
  count : Int32 := 0

  value : Request Int32 := pure count

  increase : Request Unit := do
    count := count + 1
    env.println s!"increase {id}: count = {count}"
    let _ ← after (seconds 1) friend.tick

  decrease : Request Unit := do
    count := count - 1
    env.println s!"decrease {id}: count = {count}"

  tick : Action := do
    sync self.increase
    sync friend.decrease

reactive CounterRoot (env : Console) (first : Nat) (second : Nat) : Startup where
  ca := LinkedCounter env first cb
  cb := LinkedCounter env second ca

  run : Request Unit := do
    env.println "root -- start"
    let _ ← async ca.tick
    env.println "root -- done"

system Counters (env : Console) (first : Nat) (second : Nat) where
  root := CounterRoot env first second

abbrev HostState := Machine Counters.Store Counters.Message

def boot (env : Console) (time : Nat := 0) : HostState :=
  let startup : Execution Counters.Store Counters.Message Unit := do
    advanceTo time
    Counters.start env 1 2
  (startup.run (Counters.initial env 1 2)).2

def tickAt (env : Console) (time : Nat) : Execution Counters.Store Counters.Message Unit := do
  advanceTo time
  let _ ← step (Counters.dispatch env 1 2)

/-- Startup posts exactly one tick to the initially empty queue. -/
theorem boot_posts_one (env : Console) (time : Nat) :
    (boot env time).pendingCount = 1 ∧ (boot env time).nextId = 1 :=
  ⟨rfl, rfl⟩

-- The ticket counter advances once per enqueue, including delayed sends.
private theorem dispatch_posts_one (env : Console) (entry : Pending Counters.Message)
    (machine : HostState) (empty : machine.pending = []) :
    let next := ((dispatchPending (Counters.dispatch env 1 2) entry).run machine).2
    next.pendingCount = 1 ∧ next.nextId = machine.nextId + 1 := by
  cases machine
  rename_i store time pending nextId history queued window fault
  change pending = [] at empty
  subst pending
  rcases entry with ⟨ticket, message, release, deadline⟩
  cases message <;> exact ⟨rfl, rfl⟩

private theorem tickAt_singleton (env : Console) (time : Nat) (machine : HostState)
    (entry : Pending Counters.Message) (singleton : machine.pending = [entry]) :
    let next := ((tickAt env time).run machine).2
    (next.pending = [entry] ∧ next.store = machine.store) ∨
      ∃ beforeHandler : HostState,
        beforeHandler.pending = [] ∧ beforeHandler.store = machine.store ∧
        next = ((dispatchPending (Counters.dispatch env 1 2) entry).run beforeHandler).2 := by
  let advanced := ((advanceTo time).run machine).2
  have advancedSingleton : advanced.pending = [entry] := singleton
  let next := ((step (Counters.dispatch env 1 2)).run advanced).2
  change (next.pending = [entry] ∧ next.store = machine.store) ∨ _
  by_cases ready : entry.release ≤ advanced.time
  · have pop : ∃ beforeHandler : HostState,
        dequeue.run advanced = (some entry, beforeHandler) ∧
        beforeHandler.pending = [] ∧ beforeHandler.store = machine.store := by
      unfold StateT.run dequeue
      split
      · simp_all
      · rename_i head tail pending
        have ⟨sameHead, sameTail⟩ := List.cons.inj (pending.symm.trans advancedSingleton)
        subst head tail
        simp only [ready]
        exact ⟨_, rfl, rfl, rfl⟩
    obtain ⟨beforeHandler, dequeued, empty, store⟩ := pop
    right
    refine ⟨beforeHandler, empty, store, ?_⟩
    change ((step (Counters.dispatch env 1 2)).run advanced).2 = _
    simp [step, dequeued]
    rfl
  · left
    dsimp only [next]
    rw [step_before_release _ advanced entry [] singleton (Nat.lt_of_not_ge ready)]
    exact ⟨singleton, rfl⟩

/-- Every clock update preserves the singleton queue, even before the next release. -/
theorem tickAt_pendingCount (env : Console) (time : Nat) (machine : HostState)
    (one : machine.pendingCount = 1) :
    ((tickAt env time).run machine).2.pendingCount = 1 := by
  obtain ⟨entry, singleton⟩ := List.length_eq_one_iff.mp one
  rcases tickAt_singleton env time machine entry singleton with ⟨waiting, _⟩ |
    ⟨beforeHandler, empty, _, dispatched⟩
  · simp [Machine.pendingCount, waiting]
  · rw [dispatched]
    exact (dispatch_posts_one env entry beforeHandler empty).1

private theorem invariant_after_updates (env : Console) (startTime : Nat) (times : List Nat)
    (invariant : HostState → Prop) (initial : invariant (boot env startTime))
    (preserve : ∀ machine time, invariant machine →
      invariant (((tickAt env time).run machine.takeOutput.2).2)) :
    invariant (times.foldl (fun machine time => ((tickAt env time).run machine.takeOutput.2).2)
      (boot env startTime)) := by
  generalize boot env startTime = machine at initial ⊢
  induction times generalizing machine with
  | nil => exact initial
  | cons time times ih => exact ih _ (preserve machine time initial)

/-- Any finite prefix of live runner updates preserves the queue invariant. -/
theorem pendingCount_after_updates (env : Console) (startTime : Nat) (times : List Nat) :
    (times.foldl (fun machine time => ((tickAt env time).run machine.takeOutput.2).2)
      (boot env startTime)).pendingCount = 1 :=
  invariant_after_updates env startTime times (·.pendingCount = 1) (boot_posts_one env startTime).1
    (fun machine time one => tickAt_pendingCount env time machine.takeOutput.2 one)

-- The two generated message constructors are the ticks for ca and cb, respectively.
private def countsBeforeTick : Counters.Message → Counters.Store
  | .action_4 => ⟨0, 0⟩
  | .action_8 => ⟨1, -1⟩

private def counterPhase (machine : HostState) : Prop :=
  ∃ entry : Pending Counters.Message,
    machine.pending = [entry] ∧ machine.store = countsBeforeTick entry.message

private theorem dispatch_counterPhase (env : Console) (entry : Pending Counters.Message)
    (machine : HostState) (empty : machine.pending = [])
    (store : machine.store = countsBeforeTick entry.message) :
    counterPhase (((dispatchPending (Counters.dispatch env 1 2) entry).run machine).2) := by
  cases machine
  rename_i fields time pending nextId history queued window fault
  change pending = [] at empty
  change fields = countsBeforeTick entry.message at store
  subst pending fields
  rcases entry with ⟨ticket, message, release, deadline⟩
  cases message with
  | action_4 => exact ⟨_, rfl, rfl⟩
  | action_8 =>
    refine ⟨_, rfl, ?_⟩
    change (⟨(1 : Int32) - 1, (-1 : Int32) + 1⟩ : Counters.Store) = ⟨0, 0⟩
    have ca : (1 : Int32) - 1 = 0 := by decide
    have cb : (-1 : Int32) + 1 = 0 := by decide
    rw [ca, cb]

private theorem tickAt_counterPhase (env : Console) (time : Nat) (machine : HostState)
    (phase : counterPhase machine) : counterPhase (((tickAt env time).run machine).2) := by
  obtain ⟨entry, singleton, counts⟩ := phase
  rcases tickAt_singleton env time machine entry singleton with ⟨waiting, store⟩ |
    ⟨beforeHandler, empty, store, dispatched⟩
  · exact ⟨entry, waiting, store.trans counts⟩
  · rw [dispatched]
    exact dispatch_counterPhase env entry beforeHandler empty (store.trans counts)

/-- In every live runner state, ca is between 0 and 1 and cb is between -1 and 0. -/
theorem counter_bounds_after_updates (env : Console) (startTime : Nat) (times : List Nat) :
    let machine := times.foldl (fun machine time => ((tickAt env time).run machine.takeOutput.2).2)
      (boot env startTime)
    let ca := machine.store.root__ca__count.toInt
    let cb := machine.store.root__cb__count.toInt
    (0 ≤ ca ∧ ca ≤ 1) ∧ (-1 ≤ cb ∧ cb ≤ 0) := by
  have initial : counterPhase (boot env startTime) := ⟨_, rfl, rfl⟩
  obtain ⟨entry, _, counts⟩ := invariant_after_updates env startTime times counterPhase initial
    (fun machine time phase => tickAt_counterPhase env time machine.takeOutput.2 phase)
  dsimp only
  rw [counts]
  cases entry.message <;> decide

/-- Run a finite prefix against virtual time for deterministic checks. -/
def simulate (env : Console) (ticks : Nat) : HostState :=
  let runTicks : Execution Counters.Store Counters.Message Unit := do
    for _ in [:ticks] do
      let some release := (← get).nextRelease | break
      tickAt env release
  (runTicks.run (boot env)).2

example :
    let machine := simulate Console.capture 4
    machine.time = seconds 3 ∧ machine.nextRelease = some (seconds 4) ∧
      outputLines machine.trace = [
        "root -- start", "root -- done",
        "increase 1: count = 1", "decrease 2: count = -1",
        "increase 2: count = 0", "decrease 1: count = 0",
        "increase 1: count = 1", "decrease 2: count = -1",
        "increase 2: count = 0", "decrease 1: count = 0"
      ] := by native_decide

end AfterInt32Example
