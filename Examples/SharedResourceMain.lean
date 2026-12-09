import Examples.SharedResourceExample
import Examples.AfterRunner

open SharedResourceExample

def main : IO Unit :=
  AfterRunner.runSystem SharedResources.initial SharedResources.start SharedResources.dispatch
