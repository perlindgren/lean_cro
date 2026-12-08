import Examples.AfterExample
import Examples.AfterRunner

def main : IO Unit :=
  AfterRunner.run (fun env time => AfterExample.boot env time) AfterExample.tickAt
