# LeanCro

LeanCro is an experiment in expressing statically wired reactive systems as a Lean DSL. The runtime supplies environment values, initializes one root and its declared objects, and invokes the root's `run` request. The elaborator resolves object identities and message targets at compile time.

## Counter example

Run the new example from the repository root.

```sh
lake build
lake env lean Examples/ReactiveExample.lean
```

[ReactiveExample](Examples/ReactiveExample.lean) declares a counter interface and a reactive implementation.

```lean
interface Counter where
  value : Request Int
  increase : Request Unit
  decrease : Request Unit
  tick : Action

reactive LinkedCounter (env : Console) (friend : Ref Counter) implements Counter where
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
interface Startup where
  run : Request Unit

reactive CounterRoot (env : Console) implements Startup where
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

Run [AfterInt32Example](Examples/AfterInt32Example.lean) with `lake exe after-int32` for the same example with signed 32-bit counter state.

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

This version supports one interface per object definition. Interface operations take zero or more explicit arguments. Object constructor arguments are named references or values forwarded from the system. State names are reserved within their handlers. The static model covers explicit DSL calls and sends. Effect-summary soundness for arbitrary Lean helpers, parameterized interfaces, defaults, timing analysis, and a bare-metal or RTIC backend remain open.

## Validation

```sh
lake build
lake env lean Tests/Reactive.lean
lake env lean Tests/Reflex.lean
python3 Tests/check_reactive.py
```

`import LeanCro` loads the new DSL. For older scratch examples, build the original prototype with `lake build LeanCro.Reactive` and import `LeanCro.Reactive` explicitly.
