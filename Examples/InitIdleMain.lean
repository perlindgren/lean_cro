import Examples.AfterRunner
import Examples.InitIdleExample

open CRO InitIdleExample

def main : IO Unit := do
  let env : Environment := ⟨Console.capture, IdleSleep.forMilliseconds⟩
  let time := (← IO.monoNanosNow) / 1000
  let boot := AfterRunner.startAt (InitIdle.initial env) (InitIdle.start env) time
  let (lines, machine) := boot.takeOutput
  let stdout ← IO.getStdout
  for line in lines do
    stdout.putStrLn line
  stdout.flush
  let (result, _) ←
    (InitIdle.idle env).run (AfterRunner.idlePlatform (InitIdle.dispatch env)) machine
  nomatch result
