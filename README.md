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

## Execution and analysis

A `system` declaration generates an ordinary Lean namespace containing its state type, typed messages, startup and dispatch functions, bounded runner, and static model. The model lists concrete objects, constructor links, methods, and explicit synchronous and asynchronous edges. `Model.resources` follows synchronous edges and conservatively includes the states of the reachable objects. Synchronous call cycles and recursive object instantiation are compiler errors. Circular links and asynchronous feedback are supported.

The reference runner uses pure Lean state and a FIFO queue. Its trace records handler entry and return, environment output, enqueues, and dispatches. A message ticket distinguishes separate occurrences of the same action. `CRO.dequeued_was_queued` proves that every successful dequeue takes a message that already appears in the preceding enqueue history.

This version supports one interface per object definition. Interface operations take zero or more explicit arguments. Object constructor arguments are named references or values forwarded from the system. State names are reserved within their handlers. The static model covers explicit DSL calls and sends. Effect-summary soundness for arbitrary Lean helpers, parameterized interfaces, defaults, timing analysis, and a bare-metal or RTIC backend remain open.

## Validation

```sh
lake build
lake env lean Tests/Reactive.lean
python3 Tests/check_reactive.py
```

`import LeanCro` loads the new DSL. For older scratch examples, build the original prototype with `lake build LeanCro.Reactive` and import `LeanCro.Reactive` explicitly.
