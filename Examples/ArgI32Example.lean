import LeanCro.Static

open CRO

namespace ArgI32Example

structure Startup where
  run : Request Unit

structure Counter where
  value : Request Int32
  increase : Int32 → Request Unit
  decrease : Int32 → Request Unit
  tick : Int32 → Action

reactive LinkedCounter (env : Console) (id : Nat) (friend : Ref Counter) : Counter where
  count : Int32 := 0

  value : Request Int32 := pure count

  increase (amount : Int32) : Request Unit := do
    count := count + amount
    env.println s!"increase {id}: count = {count}"
    let _ ← after (seconds 1) friend.tick amount

  decrease (amount : Int32) : Request Unit := do
    count := count - amount
    env.println s!"decrease {id}: count = {count}"

  tick (amount : Int32) : Action := do
    sync self.increase amount
    sync friend.decrease amount

reactive CounterRoot (env : Console) (first : Nat) (second : Nat) (amount : Int32) : Startup where
  ca := LinkedCounter env first cb
  cb := LinkedCounter env second ca

  run : Request Unit := do
    env.println "root -- start"
    let _ ← async ca.tick amount
    env.println "root -- done"

system Counters (env : Console) (first : Nat) (second : Nat) (amount : Int32) where
  root := CounterRoot env first second amount

abbrev HostState := Machine Counters.Store Counters.Message

def boot (env : Console) (amount : Int32) (time : Nat := 0) : HostState :=
  let startup : Execution Counters.Store Counters.Message Unit := do
    advanceTo time
    Counters.start env 1 2 amount
  (startup.run (Counters.initial env 1 2 amount)).2

def tickAt (env : Console) (amount : Int32) (time : Nat) : Execution Counters.Store Counters.Message Unit := do
  advanceTo time
  let _ ← step (Counters.dispatch env 1 2 amount)


def simulate (env : Console) (amount : Int32) (ticks : Nat) : HostState :=
  let runTicks : Execution Counters.Store Counters.Message Unit := do
    for _ in [:ticks] do
      let some release := (← get).nextRelease | break
      tickAt env amount release
  (runTicks.run (boot env amount)).2

example :
    let machine := simulate Console.capture 3 3
    machine.time = seconds 2 ∧ machine.nextRelease = some (seconds 3) ∧
      outputLines machine.trace = [
        "root -- start", "root -- done",
        "increase 1: count = 3", "decrease 2: count = -3",
        "increase 2: count = 0", "decrease 1: count = 0",
        "increase 1: count = 3", "decrease 2: count = -3"
      ] := by native_decide

end ArgI32Example
