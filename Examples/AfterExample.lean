import LeanCro.Static

open CRO

namespace AfterExample

interface Startup where
  run : Request Unit

interface Counter where
  value : Request Int
  increase : Request Unit
  decrease : Request Unit
  tick : Action

reactive LinkedCounter (env : Console) (id : Nat) (friend : Ref Counter) implements Counter where
  count : Int := 0

  value : Request Int := pure count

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

reactive CounterRoot (env : Console) (first : Nat) (second : Nat) implements Startup where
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

end AfterExample
