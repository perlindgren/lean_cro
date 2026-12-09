import LeanCro.Static

open CRO

namespace SharedResourceExample

structure Point where
  x : UInt32
  y : UInt32

structure AInterface where
  run : Request Unit
  a1 : Request Unit

structure BInterface where
  b1 : Request Unit

reactive B (env : Console) (peer : Ref AInterface) : BInterface where
  count : UInt32 := 0
  b1 : Request Unit := do
    count := count + 1
    env.println s!"B: {count}"
    let _ ←
      after (milliseconds 500) Action do
        count := count + 1
        peer.a1

reactive A (env : Console) : AInterface where
  point : Point := ⟨0, 0⟩
  b := B env self
  run : Request Unit := do
    a1
  a1 : Request Unit := do
    let previous := point
    point := { x := previous.x + 1, y := previous.y + 1 }
    let current := point
    env.println s!"A: ({current.x}, {current.y})"
    let _ ←
      after (seconds 1) before (milliseconds 100) Action do
        b.b1

system SharedResources (env : Console) where
  root := A env

end SharedResourceExample
