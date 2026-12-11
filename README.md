# LeanCro

LeanCro is an experiment in expressing statically wired reactive systems as a Lean DSL. The runtime supplies environment values, initializes one root and its declared objects, and invokes the root's `run` request. The elaborator resolves object identities and message targets at compile time.

## Counter example

Run the new example from the repository root.

```sh
lake build
lake env lean Examples/ReactiveExample.lean
```

[ReactiveExample](Examples/ReactiveExample.lean) declares the counter interface as an ordinary Lean structure. The result type of `reactive … : Counter where` determines which handlers the object exposes. The body supplies each handler by name and declares local state.

```lean
structure Counter where
  value : Request Int
  increase : Request Unit
  decrease : Request Unit
  tick : Action

reactive LinkedCounter (env : Console) (friend : Ref Counter) : Counter where
  count : Int := 0

  value : Request Int := pure count

  increase : Request Unit := do
    count := count + 1
    env.println s!"increase: count = {count}"
    sync friend.decrease
    async friend.tick

  decrease : Request Unit := do
    count := count - 1
    env.println s!"decrease: count = {count}"

  tick : Action := do
    sync self.increase
```

The root declares both instances before resolving either reference. A request runs synchronously and returns a typed result. An action is queued and executed later. The host runner executes startup and then drains up to the supplied number of queued actions.

```lean
structure Startup where
  run : Request Unit

reactive CounterRoot (env : Console) : Startup where
  ca := LinkedCounter env cb
  cb := LinkedCounter env ca

  run : Request Unit := do
    env.println "root -- start"
    sync ca.increase
    env.println "root -- done"

system Counters (env : Console) where
  root := CounterRoot env
```

The example supplies `Console.capture` and prints the captured lines from the host. The counter calls the environment inside its own handlers. Startup executes one increase synchronously, then the host drains four queued actions. The final counts are `1` and `-1`, with one message still pending.

[AmountCounter](Examples/AmountCounter.lean) demonstrates typed request arguments and action payloads. [PointExample](Examples/PointExample.lean) wires a point and counters into one heterogeneous system.

## Continuous counter example

Run [AfterExample](Examples/AfterExample.lean) with `lake exe after`. Startup queues the first tick. Each counter then schedules its peer's tick one second later. The host waits on a monotonic clock and prints the output as each tick completes. Press Ctrl+C to stop.

Run [AfterInt32Example](Examples/AfterInt32Example.lean) with `lake exe after-int32` for the same example with signed 32-bit counter state. The runner reports a snapshot of the main mimalloc heap to standard error after startup and each completed tick. `blocks` sums each area's used block count. `usable_bytes` weights that count by the area's block size. The totals include host and runtime allocations in the same heap.

## Native POSIX backend

Run `sh Backend/run-after-int32` to build the native prototype with Python 3 and a C compiler. The elaborator exports resolved objects, handlers, and sends as `backendIR`. The backend emits C handlers and static object state. A separate Lean generator emits the queue operations and slot layout. The POSIX adapter supplies timing and terminal output. The executable links the platform C runtime, and the Lean runtime stays on the build and reference-model side. The native path has been exercised on Linux and uses POSIX APIs for macOS.

Use `sh Backend/run-after-int32 --ticks N` for a finite run without wall-clock waits. Compare its output with `lake env lean --run Backend/AfterInt32.lean N`, which runs the Lean reference model. For other modules use `sh Backend/run-native MODULE QUALIFIED_SYSTEM "NUMERIC_INPUTS" --ticks N`. Supply space-separated numeric inputs in declaration order. The native subset supports literal-initialized `Int32` state, handlers with at most one `Int32` argument, and the straight-line operations used by the counter. External input ports, larger payloads, and general Lean expressions require further lowering.

[Queue.lean](Backend/Queue.lean) defines the selection rules used by the Lean queue model and generates the native queue operations. The elaborator follows synchronous calls and counts sends with multiplicity. For the closed straight-line native subset, it assigns each pending action a weight sufficient to cover the messages it can post. Startup determines the initial budget, and dispatch can only preserve or reduce that budget. The native compiler validates the subset before the queue generator uses the inferred capacity. A system without an inferred finite bound is rejected by the native build.

The generated queue selects the earliest release and uses slot order for ties. An inferred capacity of zero uses a one-element backing array for portable C. Both counter examples infer one slot. The generator also reads the elaborated action signatures. It omits payload storage if all actions are parameterless, and includes one 32-bit field if any action carries an `Int32`.

[ArgI32Example](Examples/ArgI32Example.lean) passes an `Int32` amount through every delayed tick. Run it on the Lean host with `lake exe arg-i32` or run five native ticks with `sh Backend/run-native Examples.ArgI32Example ArgI32Example.Counters "1 2 3" --ticks 5`. The inputs are the two counter IDs and the amount.

The queue proof in [AfterInt32Example](Examples/AfterInt32Example.lean) gives one pending message at each reference runner boundary. Its range proof gives `0 ≤ ca ≤ 1` and `-1 ≤ cb ≤ 0`. The native bound inference is a separate analysis of the supported straight-line handlers. End-to-end proof of the native lowering remains open.

### Allocation and root layout

At idle, a future application-heap collector would start from the static object state and the occupied message slots, including delayed messages. Elaboration knows the object fields and action payload types. Their runtime values determine which heap objects actually remain reachable. A boxed payload would reserve space for a reference in the slot and need a separate bound for its backing storage.

The native subset currently uses inline values and statically allocated application storage. It has no application heap or collector. POSIX and libc allocations are outside that storage model. The heap numbers from `lake exe after-int32` describe the separate stock Lean host, including its logging, instrumentation, and runtime allocations.

## Shared-resource example

Run [SharedResourceExample](Examples/SharedResourceExample.lean) with `lake exe shared-resource`. Object A stores a point with two `UInt32` coordinates. Object B stores a `UInt32` counter. Startup calls A's request. A sends to B with `after (seconds 1) before (milliseconds 100)`. B sends back to A with `after (milliseconds 500)` and an infinite deadline.

The offset in `after` adds to the current activation's absolute baseline. A synchronous request shares that activation's window. The optional `before` gives a completion deadline relative to the new baseline.
The reference runner records the window and dispatches by baseline. The generic
native backend currently supports the subset without finite deadlines.

Run [TimedActionsExample](Examples/TimedActionsExample.lean) with `lake exe timed-actions`.
A and B send directly to each other's named actions. A sends to `b.b1` with
`after (seconds 1) before (milliseconds 100) b.b1`. B sends to `peer.a1` with a
500 ms offset and a 200 ms deadline. Each action accesses just its own state.
The generated SRP plan therefore gives A ceiling 1 and B ceiling 2.

In a handler's `do` block, write `a1` or `self.a1` to call the owning object's request, and `peer.a1` to call a statically wired peer. The same forms work on the right of a `let x ←` binding. In these call positions, the reactive operation names and static receivers take precedence. Existing `sync` calls continue to work and generate the same synchronous edges.

The Lean checks show that startup reaches only A's state and that each delayed activation has both objects in its conservative resource footprint. That footprint includes the stateful owner of the activation and the state reached by its synchronous call.

[TimedActionsExample2](Examples/TimedActionsExample2.lean) puts the deadlines
on the receiving actions. Write `b1 : Action := before (milliseconds 100) do`
to declare a fixed deadline or `a1 (t : Nat) : Action := before t do` to take
it from a typed argument. A deadline can also use an object constructor
parameter bound to a named Lean constant. The sender supplies the release
offset with `after`. The declared duration is measured from the child
message's baseline. A send to an action with a declared deadline cannot
also supply `before`. SRP still requires a statically resolvable duration.

## Reflex reaction timer

Run the interactive [Reflex example](Examples/Reflex.lean) with `lake exe reflex`. Press Return to start, wait for **Go!**, then press Return to see your reaction time. An early press cancels the round. Use EOF to exit (`Ctrl+D` in a Unix terminal).

The system has a fixed root, reaction tester, stopwatch, and random generator. The environment supplies a seed and renders display cues. The static `input returnKey := root.reflex.enter` binding delivers Return to a parameterless `Request Unit`. In the handler, `after delay Action do` schedules the local action and returns a ticket, which `abort` uses to cancel that occurrence.

Both `async Action do` and `after delay Action do` define an action local to the send site. The generated system assigns it a private handler, a message constructor, and its own call-graph node, such as `enter.action1`. The action sees the owning object's fields and references when it runs. To pass a handler-local value, declare a typed capture before `do`:

```lean
let ticket ← after delay Action (line : String := message) do
  env.println line
```

Capture expressions are evaluated at the send site. Their results travel as typed message payloads. The calls inside the inline body are attributed to the action's activation, so its synchronous resource footprint is computed independently of the sender's.

The host advances a monotonic clock in microseconds. The runner serves released messages in release-time order, with FIFO ties. In Reflex, if a timer and a Return have the same timestamp, the timer is dispatched first. The terminal runner uses the host clock and scheduler. The same application can also run against a virtual clock for deterministic tests.

`ReflexExample.ideal_waiting_to_counting` proves that a round starting idle with an empty queue stays in `Waiting` until the scheduled release. With no intervening Return and zero scheduling and execution overhead, it enters `Counting` and resets the stopwatch at that release, at least two seconds and strictly less than four seconds after entering `Waiting`.

## Execution and analysis

A `system` declaration generates an ordinary Lean namespace containing its state type, typed messages, startup and dispatch functions, bounded runner, and static model. The model lists concrete objects, constructor links, methods, and explicit synchronous and asynchronous edges. `Model.resources` follows synchronous edges and conservatively includes the states of the reachable objects. Synchronous call cycles and recursive object instantiation are compiler errors. Circular links and asynchronous feedback are supported.

The reference runner uses pure Lean state and a release-time queue. Its trace records handler entry and return, environment output, input delivery, enqueues, scheduling, cancellation, and dispatch. A message ticket distinguishes separate occurrences of the same action. `CRO.dequeued_was_queued` proves that every successful dequeue takes a message that already appears in the preceding enqueue history. `CRO.aborted_not_pending` proves that cancellation removes the matching ticket from the queue.

Each reactive definition names one interface structure. Use Lean's `structure … extends …` to combine interfaces or add operations. A `Ref Parent` can point to an object exposing a structure that extends `Parent`. Calls through that reference use the operations declared by `Parent` and reach the same static object and state.

Interface fields end in `Request α` or `Action` and can take explicit, nondependent arguments. The elaborator reads the field types from Lean and checks the corresponding handlers. A `where` body supplies every interface operation. Object constructor arguments can be named references, Lean constants, or values forwarded from the system. Forwarded values can use field projections, as in `a := A env.console b`. State names are reserved within their handlers. The static model covers explicit DSL calls and sends. Effect-summary soundness for arbitrary Lean helpers, parameterized interfaces, handler defaults, timing analysis, and a bare-metal or RTIC backend remain open.

Within a handler, use `point.y` to project from an object state field and
`point.x := value` to update one field of a stored structure. Lean checks the
projection and its type. The update writes back to the current object's state.

## Validation

```sh
lake build
lake env lean Tests/Reactive.lean
lake env lean Tests/Reflex.lean
python3 Tests/check_reactive.py
python3 Tests/check_editor.py
python3 Tests/check_native.py
```

`import LeanCro` loads the new DSL. For older scratch examples, build the original prototype with `lake build LeanCro.Reactive` and import `LeanCro.Reactive` explicitly.

### System diagrams

Run `lake run system-docs Examples.SharedResourceExample SharedResourceExample.SharedResources`
from the workspace root. It builds the system and writes Mermaid Markdown and a PDF under
`.lake/build/system-docs/`. Use `--output DIR` to select another directory. PDF export uses
`merman-cli` and Poppler's `pdfunite` on `PATH`. Install Merman with
`cargo install merman-cli --version 0.12.3 --locked`. The Poppler package is
`poppler-utils` on Debian/Ubuntu. On Arch Linux, run `sudo pacman -S poppler`.
On macOS, run `brew install poppler`.
Use `--markdown-only` to skip the PDF and its rendering dependencies.

The structure view distinguishes containment from `Ref` bindings and labels each
resource with its SRP ceiling. The interaction view
shows synchronous calls and asynchronous sends, including their baseline offsets and
relative deadlines. Both file formats use the same diagrams extracted from the compiled system.

### Deadline validation

At a send, the reference model compares absolute deadlines (baseline plus relative deadline).
When both are finite, an earlier child deadline is a model error. Either deadline may be
infinite. A rejected send does not enter the queue, and the first violation is available
as `Machine.deadlineError`. The hosted runner reports the violation and exits.
The generic C backend currently supports the subset without finite deadlines.

### Static SRP analysis

Each `system` declaration computes an SRP plan during elaboration and emits it as
`SystemName.srp`. Reachable asynchronous handlers are tasks, with one task per
handler and relative deadline. Input handlers are entries with infinite deadlines.
Startup is recorded at level 0 and is excluded from ceilings because it runs
before dispatch begins. A task inherits the state footprint of the synchronous calls
it can make. Asynchronous sends start separate tasks. The analysis conservatively
counts state-bearing objects reached by a task as resources, including code on
branches the task may never take.

A shorter relative deadline gives a higher static priority. Equal relative
deadlines share a level. The lowest dispatched priority is 1. An infinite
deadline uses that level when an unconstrained task is present.
The ceiling of a resource is the highest priority of any task that can claim it.
A reachable finite deadline must reduce to a compile-time `Nat` in microseconds.
Release offsets can still depend on runtime values because they do not determine
static priority.

`SharedResourceExample.SharedResources.srp` assigns priority 2 to the action
with the 100 ms deadline and priority 1 to the unconstrained action. Both
`root` and `root.b` have ceiling 2. This table is available for scheduler
generation. Execution-time bounds and deadline feasibility are separate analyses.

### Root initialization and idle

Run [InitIdleExample](Examples/InitIdleExample.lean) with `lake exe init-idle`.
Its root implements the ordinary Lean structure `CroSystem`. The runtime calls
`init : Request Unit` once and then enters the root's `idle : Idle` body once. The idle body uses
Lean's `repeat` loop to sleep for one second, increment the root's
`UInt32` counter, set A's `point.y` synchronously, and print the new count. It elaborates to an IO-backed computation returning
`Empty` and runs until interrupted.

The root constructs sibling objects `a := A env.console b` and `b := B`.
Startup calls A's `updateX` synchronously, which reads B and schedules the
first periodic update. A's `setY` action changes only A's state. Its `updateX`
action also reads B synchronously, so its resource footprint includes both
objects.

After updating `point.x`, A schedules another call to `self.updateX` 400 ms
after the current activation's baseline. The example uses explicit
`milliseconds` because bare offsets are in microseconds. The hosted runner
services these releases while the root is waiting in `env.sleep`. Arbitrary
`IO` remains outside the idle body's implicit effects.

Actions may be called synchronously with a bare call or explicit `sync`. The
call returns `Unit` in the caller's execution window and shares its resource
footprint. An `async` send queues a separate message and can bind a cancellation
ticket with `let ticket ← async receiver.action`. An immediate send used as a statement
discards its ticket. A standalone `← after delay receiver.action` also discards
the ticket, with the same effect as `let _ ← after delay receiver.action`.

As an experiment, qualified synchronous requests can also yield a value
directly in an expression, as in `point.x := point.y + counter.read`.
Calls in an expression run left to right. In `if`, `&&`, and `||`
expressions, calls run only in the branches that are evaluated. Explicit
`(← counter.read)` remains available.
