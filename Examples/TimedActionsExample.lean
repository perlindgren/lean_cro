import Examples.SharedResourceExample
import LeanCro.Static

open CRO

namespace TimedActionsExample

open SharedResourceExample (Point)

structure AInterface where
  run : Request Unit
  a1 : Action

structure BInterface where
  b1 : Action

reactive B (env : Console) (peer : Ref AInterface) : BInterface where
  count : UInt32 := 0
  b1 : Action := do
    count := count + 1
    env.println s!"B: {count}"
    let _ ← after (milliseconds 500) before (milliseconds 200) peer.a1

reactive A (env : Console) : AInterface where
  point : Point := ⟨0, 0⟩
  b := B env self
  run : Request Unit := do
    let _ ← after (seconds 1) before (milliseconds 100) b.b1
  a1 : Action := do
    let previous := point
    point := { x := previous.x + 1, y := previous.y + 1 }
    let current := point
    env.println s!"A: ({current.x}, {current.y})"
    let _ ← after (seconds 1) before (milliseconds 100) b.b1

system TimedActions (env : Console) where
  root := A env

end TimedActionsExample
