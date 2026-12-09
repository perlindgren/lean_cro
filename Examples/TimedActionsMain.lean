import Examples.AfterRunner
import Examples.TimedActionsExample

open TimedActionsExample

def main : IO Unit :=
  AfterRunner.runSystem TimedActions.initial TimedActions.start TimedActions.dispatch
