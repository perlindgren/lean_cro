import Examples.AmountCounter

open CRO

namespace PointExample

structure Point where
  x : Int := 0
  y : Int := 0
  deriving Repr, DecidableEq

interface PointView where
  value : Request Point
  increaseX : Int → Request Unit
  decreaseY : Int → Request Unit

reactive LinkedPoint (friend : Ref AmountCounter) implements PointView where
  position : Point := {}

  value : Request Point := pure position

  increaseX (amount : Int) : Request Unit := do
    sync friend.increase amount
    let x ← sync friend.value
    position := { position with x := x }

  decreaseY (amount : Int) : Request Unit := do
    let y ← sync friend.decrease amount
    position := { position with y := y }

interface PointStartup where
  run : Request (Point × Point)

reactive PointRoot implements PointStartup where
  ca := LinkedAmountCounter cb
  cb := LinkedAmountCounter ca
  point := LinkedPoint ca

  run : Request (Point × Point) := do
    sync point.increaseX 7
    let first ← sync point.value
    sync point.decreaseY 2
    let second ← sync point.value
    return (first, second)

system Points where
  root := PointRoot

def exampleResult : Point × Point × Int × Int :=
  let (((first, second), _), machine) := Points.run 0
  (first, second, machine.store.root__ca__count, machine.store.root__cb__count)

#eval exampleResult

example : exampleResult = ({ x := 7, y := 0 }, { x := 7, y := 5 }, 5, -7) :=
  by native_decide

end PointExample
