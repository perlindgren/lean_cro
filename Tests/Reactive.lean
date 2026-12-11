import Examples.PointExample
import Examples.SharedResourceExample
import Examples.TimedActionsExample
import Examples.TimedActionsExample2
import Examples.AfterRunner
import Examples.InitIdleExample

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
    let value ← reader.read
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

namespace SharedResourceChecks

open SharedResourceExample

example : SharedResources.model.resources SharedResources.model.startup = ["root"] := by decide
example : SharedResources.model.resources ⟨"root", "a1.action1"⟩ = ["root.b", "root"] := by decide
example : SharedResources.model.resources ⟨"root.b", "b1.action1"⟩ = ["root", "root.b"] := by decide

example :
    let env := Console.capture
    let started := AfterRunner.startAt (SharedResources.initial env) (SharedResources.start env) 0
    let tickAt := AfterRunner.dispatchAt (SharedResources.dispatch env)
    let afterB := ((tickAt (milliseconds 1075)).run started).2
    let afterA := ((tickAt (milliseconds 1500)).run afterB).2
    started.nextRelease = some (seconds 1) ∧
      started.pending.head?.bind Pending.relativeDeadline = some (milliseconds 100) ∧
      started.pending.head?.bind Pending.absoluteDeadline = some (milliseconds 1100) ∧
      afterB.nextRelease = some (milliseconds 1500) ∧
      afterB.pending.head?.bind Pending.relativeDeadline = none ∧
      afterA.nextRelease = some (milliseconds 2500) ∧
      afterA.deadlineError = none ∧
      afterA.store.root__b__count = 2 ∧
      outputLines afterA.trace = ["A: (1, 1)", "B: 1", "A: (2, 2)"] := by native_decide

end SharedResourceChecks

-- The deadline comparison uses baselines, even when dispatch occurs much later.
private def deadlineSend (parent child : Option Nat) : Machine Unit Unit :=
  let target : Method := ⟨"root", "tick"⟩
  let entry : Pending Unit := ⟨⟨0, target⟩, (), 100, parent⟩
  let dispatch : Unit → Execution Unit Unit Unit := fun _ => do
    let _ ← scheduleWithDeadline 20 child target ()
  let run : Execution Unit Unit Unit := do
    advanceTo 500
    dispatchPending dispatch entry
  (run.run (Machine.initial ())).2

example : (deadlineSend (some 50) (some 29)).deadlineError =
    some ⟨⟨"root", "tick"⟩, 150, 149⟩ ∧
    (deadlineSend (some 50) (some 29)).pendingCount = 0 := by native_decide

example : (deadlineSend (some 50) (some 30)).pendingCount = 1 ∧
    (deadlineSend (some 50) (some 31)).pendingCount = 1 ∧
    (deadlineSend none (some 0)).pendingCount = 1 ∧
    (deadlineSend (some 50) none).pendingCount = 1 ∧
    (deadlineSend none none).pendingCount = 1 := by native_decide

namespace SRPChecks

open SharedResourceExample

example : SharedResources.srp.ceilings = [("root", 2), ("root.b", 2)] := by decide

example : SharedResources.srp.tasks.map (fun task => (task.entry.name, task.priority)) =
    [("run", 0), ("a1.action1", 2), ("b1.action1", 1)] := by decide

structure Startup where
  run : Request Unit

reactive Timed : Startup where
  run : Request Unit := do
    let _ ← after (seconds 1) before (milliseconds 10) Action do pure ()
    let _ ← after 0 before (milliseconds 20) Action do pure ()
    let short := milliseconds 10
    let _ ← after 0 before short Action do pure ()

system Ordered where
  root := Timed

example : Ordered.srp.tasks.map SRPTask.priority = [0, 2, 1, 2] := by decide

reactive Dynamic (duration : Nat) : Startup where
  run : Request Unit := do
    let _ ← after 0 before duration Action do pure ()

/-- error: SRP requires a compile-time relative deadline for root.run.action1 -/
#guard_msgs in
system Unresolved (duration : Nat) where
  root := Dynamic duration

open TimedActionsExample

example : TimedActions.srp.ceilings = [("root", 1), ("root.b", 2)] := by decide

example : (TimedActions.srp.tasks.filter (·.kind == .message)).map (fun task =>
    (task.entry.name, task.priority, task.resources)) =
    [("b1", 2, ["root.b"]), ("a1", 1, ["root"])] := by decide

example :
    let env := Console.capture
    let boot := AfterRunner.startAt (TimedActions.initial env) (TimedActions.start env) 0
    let dispatch := AfterRunner.dispatchAt (TimedActions.dispatch env)
    let afterB := ((dispatch (seconds 1)).run boot).2
    let afterA := ((dispatch (milliseconds 1500)).run afterB).2
    boot.pending.head?.bind Pending.absoluteDeadline = some (milliseconds 1100) ∧
      afterB.pending.head?.bind Pending.absoluteDeadline = some (milliseconds 1700) ∧
      afterA.pending.head?.bind Pending.absoluteDeadline = some (milliseconds 2600) ∧
      afterA.deadlineError = none ∧
      outputLines afterA.trace = ["B: 1", "A: (1, 1)"] := by native_decide

structure Repeat where
  run : Request Unit
  tick : Action

reactive Repeated : Repeat where
  run : Request Unit := do
    let _ ← after 0 before 10 self.tick
    let _ ← after 0 before 20 self.tick

  tick : Action := pure ()

system MultipleDeadlines where
  root := Repeated

example : MultipleDeadlines.srp.tasks.map SRPTask.deadline =
    [.infinite, .finite 10, .finite 20] := by decide

example : TimedActionsExample2.TimedActions.srp.ceilings =
    [("root", 1), ("root.b", 2)] := by decide

example :
    let env := Console.silent
    let boot := AfterRunner.startAt (TimedActionsExample2.TimedActions.initial env)
      (TimedActionsExample2.TimedActions.start env) 0
    let dispatch := AfterRunner.dispatchAt (TimedActionsExample2.TimedActions.dispatch env)
    let afterB := ((dispatch (seconds 1)).run boot).2
    boot.pending.head?.bind Pending.relativeDeadline = some (milliseconds 100) ∧
      afterB.pending.head?.bind Pending.relativeDeadline = some (milliseconds 200) ∧
      afterB.deadlineError = none := by native_decide

private def tickDeadline : Nat := milliseconds 25

reactive ConstructorTimed (duration : Nat) : Repeat where
  run : Request Unit := do
    async self.tick

  tick : Action := before duration do
    pure ()

system ConstructorDeadline where
  root := ConstructorTimed tickDeadline

example : ConstructorDeadline.srp.tasks.map SRPTask.deadline =
    [.infinite, .finite (milliseconds 25)] := by decide

example : (ConstructorDeadline.run 0).2.pending.head?.bind Pending.absoluteDeadline =
    some (milliseconds 25) := by native_decide

reactive DuplicateDeadline : Repeat where
  run : Request Unit := do
    let _ ← after 0 before 15 self.tick

  tick : Action := before 20 do
    pure ()

/-- error: the target action already declares its deadline -/
#guard_msgs in
system Duplicate where
  root := DuplicateDeadline

end SRPChecks


example :
    InitIdleExample.Environment → IdleExecution InitIdleExample.InitIdle.Store InitIdleExample.InitIdle.Message Empty :=
  InitIdleExample.InitIdle.idle

example :
    let env : InitIdleExample.Environment := ⟨Console.capture, IdleSleep.forMilliseconds⟩
    let boot := (InitIdleExample.InitIdle.start env |>.run (InitIdleExample.InitIdle.initial env)).2
    boot.store.root__count.toNat = 0 ∧ boot.pendingCount = 1 ∧ outputLines boot.trace = ["init", "updateX (0, 0)"] :=
  by native_decide

example : True := by
  fail_if_success
    have : MonadLift IO (IdleExecution Unit Unit) := inferInstance
  trivial

#guard
  let env : InitIdleExample.Environment := ⟨Console.silent, IdleSleep.forMilliseconds⟩
  let (_, machine) := InitIdleExample.InitIdle.run env 0
  (machine.store.root__a__point.x.toNat, machine.store.root__a__point.y.toNat,
    machine.store.root__b__count.toNat, machine.pendingCount) == (0, 0, 0, 1)

#guard
  let env : InitIdleExample.Environment := ⟨Console.silent, IdleSleep.forMilliseconds⟩
  let boot := (InitIdleExample.InitIdle.run env 0).2
  let next := ((AfterRunner.dispatchAt (InitIdleExample.InitIdle.dispatch env) (milliseconds 400)).run boot).2
  next.pendingCount == 1 && next.nextRelease == some (milliseconds 800)

example : InitIdleExample.InitIdle.model.resources ⟨"root.a", "updateX"⟩ =
    ["root.a", "root.b"] := by decide

example : InitIdleExample.InitIdle.model.resources ⟨"root.a", "setY"⟩ =
    ["root.a"] := by decide

example : InitIdleExample.InitIdle.model.resources InitIdleExample.InitIdle.model.startup =
    ["root", "root.a", "root.b"] := by decide

example : InitIdleExample.InitIdle.model.resources ⟨"root", "idle"⟩ =
    ["root", "root.a"] := by decide

namespace AsyncTicketChecks

structure RootInterface where
  run : Request Unit
  tick : Action

reactive Root : RootInterface where
  count : Nat := 0

  run : Request Unit := do
    let ticket : Ticket ← async self.tick
    abort ticket
    let inlineTicket : Ticket ← async Action do
      count := count + 10
    abort inlineTicket
    let _ : Unit ← sync self.tick

  tick : Action := do
    count := count + 1

system Tickets where
  root := Root

example : (Tickets.run 0).2.store.root__count = 1 ∧
    (Tickets.run 0).2.pendingCount = 0 := by native_decide

end AsyncTicketChecks

namespace RequestExpressionChecks

structure RootInterface where
  run : Request (Nat × Nat × Bool × Bool)
  next : Request Nat
  check : Request Bool

reactive Root : RootInterface where
  count : Nat := 0

  run : Request (Nat × Nat × Bool × Bool) := do
    let ordered := self.next * 10 + self.next
    let conditional := if false then self.next else 9
    let conjunction := false && self.check
    let disjunction := true || self.check
    return (ordered, conditional, conjunction, disjunction)

  next : Request Nat := do
    count := count + 1
    return count

  check : Request Bool := do
    count := count + 10
    return true

system Requests where
  root := Root

#guard
  let ((result, _), machine) := Requests.run 0
  result == (12, 9, false, true) && machine.store.root__count == 2

end RequestExpressionChecks
