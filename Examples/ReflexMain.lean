import Examples.Reflex

open CRO ReflexExample

private def clockMicros : IO Nat := do
  return (← IO.monoNanosNow) / 1000

private def readReturn (stdin : IO.FS.Stream) : IO (Task (Except IO.Error (Option Nat))) :=
  IO.asTask (prio := .dedicated) do
    let line ← stdin.getLine
    if line.isEmpty then return none
    return some (← clockMicros)

private def printNewLines (stdout : IO.FS.Stream) (machine : HostState) (printed : Nat) : IO Nat := do
  let lines := outputLines machine.trace
  for line in lines.drop printed do
    stdout.putStrLn line
  stdout.flush
  return lines.length

def main : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let time ← clockMicros
  let env := Environment.console time.toUInt64
  let mut machine := tickAt env time (boot env)
  let mut printed ← printNewLines stdout machine 0
  let mut key ← readReturn stdin
  repeat
    if let some release := machine.nextRelease then
      unless ← IO.hasFinished key do
        let time ← clockMicros
        if release ≤ time && !(← IO.hasFinished key) then
          machine := tickAt env time machine
          printed ← printNewLines stdout machine printed
        else
          IO.sleep 1
        continue
    let some time ← IO.ofExcept (← IO.wait key) | break
    machine := pressAt env time machine
    printed ← printNewLines stdout machine printed
    key ← readReturn stdin
