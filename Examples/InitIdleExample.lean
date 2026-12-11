import LeanCro.Static

open CRO

namespace InitIdleExample

structure Environment where
  console : Console
  sleep : UInt32 → IdleSleep Unit

structure Point where
  x : UInt32 := 0
  y : UInt32 := 0

structure Counter where
  read : Request UInt32
  increment : Request Unit
  decrement : Request Unit

reactive B : Counter where
  count : UInt32 := 0
  read : Request UInt32 := pure count
  increment : Request Unit := do
    count := count + 1
  decrement : Request Unit := do
    count := count - 1

structure PointActions where
  updateX : Action
  setY : UInt32 → Action

reactive A (console : Console) (counter : Ref Counter) : PointActions where
  point : Point := {}
  updateX : Action := do
    point.x := point.y + counter.read
    console.println s!"updateX ({point.x}, {point.y})";
    ← after (milliseconds 400) updateX
  setY (value : UInt32) : Action := do
    point.y := value

reactive Root (env : Environment) : CroSystem where
  count : UInt32 := 0
  a := A env.console b
  b := B
  init : Request Unit := do
    count := 0
    env.console.println "init"
    a.updateX
  idle : Idle := do
    repeat
      env.sleep 1000
      count := count + 1
      a.setY count
      env.console.println s!"idle: count = {count}"

system InitIdle (env : Environment) where
  root := Root env

end InitIdleExample
