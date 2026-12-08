import LeanCro.Execution

open CRO

namespace AfterRunner

private def waitUntil (release : Nat) : IO Nat := do
  repeat
    let time := (← IO.monoNanosNow) / 1000
    if release ≤ time then return time
    let remainingMs := (release - time + 999) / 1000
    IO.sleep (min remainingMs 1000).toUInt32

def run (boot : Console → Nat → Machine Store Message)
    (tickAt : Console → Nat → Execution Store Message Unit)
    (onIdle : IO Unit := pure ()) : IO Unit := do
  let stdout ← IO.getStdout
  let env := Console.capture
  let mut machine := boot env ((← IO.monoNanosNow) / 1000)
  repeat
    let (lines, next) := machine.takeOutput
    for line in lines do
      stdout.putStrLn line
    stdout.flush
    onIdle
    let some release := next.nextRelease | break
    let time ← waitUntil release
    machine := ((tickAt env time).run next).2

end AfterRunner
