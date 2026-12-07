import Examples.Reflex

open CRO ReflexExample

private def env := Environment.console 42
private def started := boot env
private def waiting := pressAt env 0 started
private def release := waiting.nextRelease.getD 0
private def early := pressAt env (release - 1) waiting

example : seconds 2 ≤ release ∧ release < seconds 4 := by native_decide

example : outputLines (tickAt env (release - 1) waiting).trace =
    ["Press Return to start", "Wait..."] := by native_decide

example : outputLines (pressAt env (release + milliseconds 235) (tickAt env release waiting)).trace =
    ["Press Return to start", "Wait...", "Go!", "0.23 secs"] := by native_decide

-- At the same timestamp the timer dispatch wins the tie.
example : outputLines (pressAt env release waiting).trace =
    ["Press Return to start", "Wait...", "Go!", "0.00 secs"] := by native_decide

example : (tickAt env (release + seconds 1) early).pendingCount = 0 := by native_decide

example : outputLines (tickAt env (release + seconds 1) early).trace =
    ["Press Return to start", "Wait...", "Cheat!!!"] := by native_decide

private def goAction : Method := ⟨"root.reflex", "enter.action1"⟩
private def oldTicket : Ticket := ⟨0, goAction⟩
private def newTicket : Ticket := ⟨1, goAction⟩
private def secondRound := pressAt env release early
private def afterRetry := tickAt env (secondRound.nextRelease.getD 0) secondRound

example : Event.cancelled oldTicket ∈ afterRetry.trace ∧
    Event.dispatched oldTicket ∉ afterRetry.trace ∧
    Event.dispatched newTicket ∈ afterRetry.trace := by native_decide

example : ReflexSystem.model.inputs = [("returnKey", ⟨"root.reflex", "enter"⟩)] := by decide

example : (⟨⟨"root.reflex", "enter"⟩, goAction, .async⟩ : Call) ∈ ReflexSystem.model.calls :=
  by decide

example : ReflexSystem.model.resources goAction = ["root.timer", "root.reflex"] := by decide

private def queueExample : Execution Unit Nat (List Nat) := do
  let target : Method := ⟨"root", "test"⟩
  let _ ← schedule 5 target 1
  let _ ← schedule 2 target 2
  let _ ← schedule 2 target 3
  advanceTo 5
  let first ← dequeue
  let second ← dequeue
  let third ← dequeue
  return [first, second, third].filterMap (·.map Pending.message)

example : (queueExample.run (Machine.initial ())).1 = [2, 3, 1] := by native_decide
