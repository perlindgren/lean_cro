import Examples.PointExample

open CRO

private def counts (steps : Nat) (amount : Int) : Int × Int × Nat × Nat :=
  let ((_, executed), machine) := AmountCounters.run amount steps
  (machine.store.root__ca__count, machine.store.root__cb__count, executed, machine.pendingCount)

-- Startup queues an action without executing it.
example : counts 0 7 = (0, 0, 0, 1) := by native_decide
example : counts 1 7 = (7, -7, 1, 1) := by native_decide
example : counts 1 (-4) = (-4, 4, 1, 1) := by native_decide
example : counts 2 7 = (0, 0, 2, 1) := by native_decide

-- The generated graph resolves the synchronous call through ca.friend to cb.
example : Counters.model.resources Counters.model.startup = ["root.ca", "root.cb"] := by decide

private def firstTicket : Ticket := ⟨0, ⟨"root.cb", "tick"⟩⟩

private def counterMilestones : List Event :=
  (Counters.run Console.capture 1).2.trace.filter fun event =>
    event == .queued firstTicket || event == .dispatched firstTicket ||
      event == .returned Counters.model.startup

-- The sample enqueues during startup and dispatches after the root returns.
example : counterMilestones =
    [.queued firstTicket, .returned Counters.model.startup, .dispatched firstTicket] := by
  native_decide

-- This holds for arbitrary messages and states in the execution model.
example (machine : Machine State Message) (entry : Pending Message)
    (found : (dequeue.run machine).1 = some entry) :
    .queued entry.ticket ∈ machine.trace :=
  dequeued_was_queued machine entry found

structure Fifo where
  run : Request Unit
  append : Nat → Action

reactive FifoRoot : Fifo where
  values : List Nat := []

  run : Request Unit := do
    async self.append 1
    async self.append 2

  append (value : Nat) : Action := do
    values := values ++ [value]

system FifoSystem where
  root := FifoRoot

example : (FifoSystem.run 10).2.store.root__values = [1, 2] := by native_decide
example : (FifoSystem.run 10).1.2 = 2 := by native_decide

structure TriangleNode where
  increment : Request Unit
  visit : Request Unit

reactive Node (left : Ref TriangleNode) (right : Ref TriangleNode) : TriangleNode where
  count : Int := 0

  increment : Request Unit := do
    count := count + 1

  visit : Request Unit := do
    sync left.increment
    sync right.increment

reactive TriangleRoot : Startup where
  a := Node b c
  b := Node a c
  c := Node a b

  run : Request Unit := do
    sync a.visit

system Triangle where
  root := TriangleRoot

example :
    let store := (Triangle.run 0).2.store
    (store.root__a__count, store.root__b__count, store.root__c__count) = (0, 1, 1) := by
  native_decide

reactive InlineRoot : Startup where
  count : Int := 0
  seen : Int := 0

  run : Request Unit := do
    let mut localValue : Int := 3
    let _ ← after 2 Action (snapshot : Int := localValue) do
      count := count + snapshot
      async Action (result : Int := count) do
        seen := result
      count := count + 1
    localValue := 10
    count := localValue
    async Action do
      seen := count

system InlineSystem where
  root := InlineRoot

-- Immediate actions run at the current time. Delayed actions keep the captured
-- payload, read live object state, and may themselves enqueue an inline action.
private def immediate := (InlineSystem.run 10).2
private def afterDelay :=
  let finish : Execution InlineSystem.Store InlineSystem.Message Nat := do
    advanceTo 2
    drain InlineSystem.dispatch 10
  (finish.run immediate).2

example : (immediate.store.root__count, immediate.store.root__seen, immediate.pendingCount) =
    (10, 10, 1) := by native_decide

example : (afterDelay.store.root__count, afterDelay.store.root__seen, afterDelay.pendingCount) =
    (14, 13, 0) := by native_decide

example : InlineSystem.model.calls =
    [⟨⟨"root", "run"⟩, ⟨"root", "run.action1"⟩, .async⟩,
      ⟨⟨"root", "run"⟩, ⟨"root", "run.action2"⟩, .async⟩,
      ⟨⟨"root", "run.action1"⟩, ⟨"root", "run.action1.action1"⟩, .async⟩] := by decide

namespace ComposedInterfaces

namespace API

structure Reader where
  read : Request Int

structure Resettable where
  reset : Request Unit

structure Meter extends Reader, Resettable

end API

section
open API

reactive Sensor : Meter where
  count : Int := 7
  read : Request Int := pure count
  reset : Request Unit := do
    count := 0

reactive Consumer (reader : Ref Reader) : Startup where
  seen : Int := 0
  run : Request Unit := do
    let value ← sync reader.read
    seen := value

end

reactive Root : Startup where
  sensor := Sensor
  consumer := Consumer sensor
  run : Request Unit := do
    sync consumer.run
    sync sensor.reset

system Meters where
  root := Root

example :
    let store := (Meters.run 0).2.store
    (store.root__consumer__seen, store.root__sensor__count) = (7, 0) := by
  native_decide

end ComposedInterfaces

namespace QueueCapacity

structure Boot where
  run : Request Unit
  fan : Action
  leaf : Action

reactive Finite : Boot where
  run : Request Unit := do
    async self.fan
  fan : Action := do
    async self.leaf
    async self.leaf
  leaf : Action := pure ()

system Fanout where
  root := Finite

reactive Growing : Boot where
  run : Request Unit := do
    async self.fan
  fan : Action := do
    async self.fan
    async self.fan
  leaf : Action := pure ()

system Unbounded where
  root := Growing

private def capacityIs (exported : String) (expected : Option Nat) : Bool :=
  match Lean.Json.parse exported >>= (·.getObjValAs? (Option Nat) "queueCapacity") with
  | .ok bound => bound == expected
  | .error _ => false

example : capacityIs Fanout.backendIR (some 2) = true := by native_decide
example : capacityIs Unbounded.backendIR none = true := by native_decide

end QueueCapacity
