import Examples.AfterInt32Example
import Examples.AfterRunner

def main : IO Unit :=
  AfterRunner.run (fun env time => AfterInt32Example.boot env time) AfterInt32Example.tickAt
