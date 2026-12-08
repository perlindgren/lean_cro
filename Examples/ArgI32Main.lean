import Examples.ArgI32Example
import Examples.AfterRunner

def main : IO Unit :=
  AfterRunner.run (fun env time => ArgI32Example.boot env 3 time)
    (fun env time => ArgI32Example.tickAt env 3 time)
