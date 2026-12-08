import Examples.AfterInt32Example

open CRO AfterInt32Example

def main (args : List String) : IO Unit := do
  let [ticks] := args | throw (IO.userError "expected tick count")
  let some ticks := ticks.toNat? | throw (IO.userError "invalid tick count")
  for line in outputLines (simulate Console.capture ticks).trace do
    IO.println line
