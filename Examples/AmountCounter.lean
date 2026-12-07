import Examples.ReactiveExample

open CRO

interface AmountCounter where
  value : Request Int
  increase : Int → Request Unit
  decrease : Int → Request Int
  tick : Int → Action

reactive LinkedAmountCounter (friend : Ref AmountCounter) implements AmountCounter where
  count : Int := 0

  value : Request Int := pure count

  increase (amount : Int) : Request Unit := do
    count := count + amount
    let _ ← sync friend.decrease amount
    async friend.tick amount

  decrease (amount : Int) : Request Int := do
    count := count - amount
    return count

  tick (amount : Int) : Action := do
    sync self.increase amount

reactive AmountRoot (amount : Int) implements Startup where
  ca := LinkedAmountCounter cb
  cb := LinkedAmountCounter ca

  run : Request Unit := do
    async ca.tick amount

system AmountCounters (amount : Int) where
  root := AmountRoot amount

def amountCounterExample : Int × Int × Nat :=
  let ((_, steps), machine) := AmountCounters.run 7 1
  (machine.store.root__ca__count, machine.store.root__cb__count, steps)

#eval amountCounterExample

example : amountCounterExample = (7, -7, 1) := by native_decide
