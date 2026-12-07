import LeanCro.Static

open CRO

interface Startup where
  run : Request Unit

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

reactive CounterRoot (env : Console) implements Startup where
  ca := LinkedCounter env cb
  cb := LinkedCounter env ca

  run : Request Unit := do
    env.println "root -- start"
    sync ca.increase
    env.println "root -- done"

system Counters (env : Console) where
  root := CounterRoot env

def reactiveExample : Int × Int × Nat :=
  let ((_, queuedSteps), machine) := Counters.run Console.silent 4
  -- The root executes the first increase synchronously.
  (machine.store.root__ca__count, machine.store.root__cb__count, queuedSteps + 1)

#eval do
  let (_, machine) := Counters.run Console.capture 4
  for line in outputLines machine.trace do
    IO.println line

#eval reactiveExample

example : reactiveExample = (1, -1, 5) := by native_decide
