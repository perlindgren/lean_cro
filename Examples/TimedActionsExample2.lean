import Examples.SharedResourceExample
import LeanCro.Static

open CRO

namespace TimedActionsExample2

open SharedResourceExample (Point)

structure AInterface where
  run : Request Unit
  a1 : Nat → Action

structure BInterface where
  b1 : Action

reactive B (env : Console) (peer : Ref AInterface) : BInterface where
  count : UInt32 := 0
  b1 : Action := before (milliseconds 100) do
    count := count + 1
    env.println s!"B: {count}"
    let _ ← after (milliseconds 500) peer.a1 (milliseconds 200)

reactive A (env : Console) : AInterface where
  point : Point := ⟨0, 0⟩
  b := B env self
  run : Request Unit := do
    let _ ← after (seconds 1) b.b1
  a1 (t : Nat) : Action := before t do
    let previous := point
    point := { x := previous.x + 1, y := previous.y + 1 }
    let current := point
    env.println s!"A: ({current.x}, {current.y})"
    let _ ← after (seconds 1) b.b1

system TimedActions (env : Console) where
  root := A env

end TimedActionsExample2
