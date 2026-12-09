import LeanCro.Execution

open CRO

namespace AfterRunner

def startAt (initial : Machine Store Message) (startup : Execution Store Message Unit)
    (time : Nat) : Machine Store Message :=
  let start : Execution Store Message Unit := do
    advanceTo time
    startup
  (start.run initial).2

def dispatchAt (dispatch : Message → Execution Store Message Unit) (time : Nat) :
    Execution Store Message Unit := do
  advanceTo time
  let _ ← step dispatch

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
    if let some error := next.deadlineError then
      throw (IO.userError s!"model error scheduling {error.target.object}.{error.target.name}: absolute deadline {error.child} µs is earlier than the parent's {error.parent} µs")
    onIdle
    let some release := next.nextRelease | break
    let time ← waitUntil release
    machine := ((tickAt env time).run next).2

def runSystem (initial : Console → Machine Store Message)
    (startup : Console → Execution Store Message Unit)
    (dispatch : Console → Message → Execution Store Message Unit) : IO Unit :=
  run (fun env => startAt (initial env) (startup env)) (fun env => dispatchAt (dispatch env))

end AfterRunner
