import LeanCro.Static

open CRO

namespace ReflexExample

inductive Cue where
  | ready
  | wait
  | go
  | tooEarly
  | result (elapsed : Nat)
  deriving Repr, DecidableEq

def formatElapsed (elapsed : Nat) : String :=
  let centiseconds := elapsed / 10000 % 100
  let fraction := if centiseconds < 10 then s!"0{centiseconds}" else toString centiseconds
  s!"{elapsed / seconds 1}.{fraction} secs"

def render : Cue → String
  | .ready => "Press Return to start"
  | .wait => "Wait..."
  | .go => "Go!"
  | .tooEarly => "Cheat!!!"
  | .result elapsed => formatElapsed elapsed

structure Environment where
  display : Cue → ConsoleCommand Unit
  seed : UInt64

def Environment.console (seed : UInt64) : Environment :=
  ⟨fun cue => Console.capture.println (render cue), seed⟩

structure Timer where
  reset : Request Unit
  sample : Request Nat

reactive Stopwatch : Timer where
  started : Nat := 0

  reset : Request Unit := do
    started := (← now)

  sample : Request Nat := do
    return (← now) - started

structure Generator where
  next : Request Nat

private def nextSeed (seed : UInt64) : UInt64 :=
  seed * 6364136223846793005 + 1442695040888963407

reactive RandomGenerator (env : Environment) : Generator where
  seed : UInt64 := env.seed

  next : Request Nat := do
    seed := nextSeed seed
    return ((seed >>> 32).toNat)

inductive Phase where
  | idle
  | waiting (message : Ticket)
  | counting
  deriving Repr, DecidableEq

def waitDuration (sample : Nat) : Nat :=
  seconds 2 + milliseconds (sample % 2000)

theorem waitDuration_bounds (sample : Nat) :
    seconds 2 ≤ waitDuration sample ∧ waitDuration sample < seconds 4 := by
  have remainder := Nat.mod_lt sample (by decide : 0 < 2000)
  unfold waitDuration seconds milliseconds
  omega

structure Controls where
  enter : Request Unit

reactive Reflex (env : Environment) (timer : Ref Timer) (random : Ref Generator) : Controls where
  phase : Phase := .idle

  enter : Request Unit := do
    match phase with
    | .idle =>
      let randomValue ← sync random.next
      let delay := waitDuration randomValue
      let message ← after delay Action do
        sync timer.reset
        env.display .go
        phase := .counting
      env.display .wait
      phase := .waiting message
    | .waiting message =>
      abort message
      env.display .tooEarly
      phase := .idle
    | .counting =>
      let elapsed ← sync timer.sample
      env.display (.result elapsed)
      phase := .idle

structure Boot where
  run : Request Unit

reactive Root (env : Environment) : Boot where
  timer := Stopwatch
  random := RandomGenerator env
  reflex := Reflex env timer random

  run : Request Unit := do
    env.display .ready

system ReflexSystem (env : Environment) where
  root := Root env
  input returnKey := root.reflex.enter

abbrev HostState := Machine ReflexSystem.Store ReflexSystem.Message

def boot (env : Environment) : HostState :=
  (ReflexSystem.start env |>.run (ReflexSystem.initial env)).2

/-- The state machine has at most one timer pending. At a tie, dispatch it before Return. -/
def tickAt (env : Environment) (time : Nat) (machine : HostState) : HostState :=
  let turn : Execution ReflexSystem.Store ReflexSystem.Message Unit := do
    advanceTo time
    let _ ← step (ReflexSystem.dispatch env)
    pure ()
  (turn.run machine).2

def pressAt (env : Environment) (time : Nat) (machine : HostState) : HostState :=
  (ReflexSystem.returnKey env |>.run (tickAt env time machine)).2

private theorem entersWaiting (env : Environment) (idle : HostState)
    (phase : idle.store.root__reflex__phase = .idle) (empty : idle.pending = []) :
    let waiting := ((ReflexSystem.returnKey env).run idle).2
    waiting.time = idle.time ∧
    ∃ (entry : Pending ReflexSystem.Message) (sample : Nat),
      waiting.store.root__reflex__phase = .waiting entry.ticket ∧
      waiting.pending = [entry] ∧ entry.message = .action_5 ∧
      entry.release = idle.time + waitDuration sample := by
  cases idle
  rename_i store time pending nextId history proof window fault
  rcases store with ⟨started, seed, mode⟩
  change mode = .idle at phase
  change pending = [] at empty
  subst mode pending
  let sample := ((nextSeed seed) >>> 32).toNat
  let ticket : Ticket := ⟨nextId, ⟨"root.reflex", "enter.action1"⟩⟩
  exact ⟨rfl, ⟨ticket, .action_5, time + waitDuration sample, none⟩, sample, rfl, rfl, rfl, rfl⟩

private theorem countsAtRelease (env : Environment) (waiting : HostState)
    (entry : Pending ReflexSystem.Message) (pending : waiting.pending = [entry])
    (message : entry.message = .action_5) (noLateDispatch : waiting.time ≤ entry.release) :
    let counting := tickAt env entry.release waiting
    counting.store.root__reflex__phase = .counting ∧
    counting.time = entry.release ∧ counting.store.root__timer__started = entry.release := by
  let advanced := ((advanceTo entry.release).run waiting).2
  have advancedTime : advanced.time = entry.release := Nat.max_eq_right noLateDispatch
  have ready : entry.release ≤ advanced.time := by simp [advancedTime]
  obtain ⟨beforeHandler, stepResult, beforeTime⟩ :=
    step_ready (ReflexSystem.dispatch env) advanced entry [] pending ready
  have countingState : tickAt env entry.release waiting =
      ((dispatchPending (ReflexSystem.dispatch env) entry).run beforeHandler).2 := by
    change ((step (ReflexSystem.dispatch env)).run advanced).2 = _
    rw [stepResult]
  rw [countingState]
  cases entry
  simp only at message
  subst_vars
  exact ⟨rfl, beforeTime.trans advancedTime, beforeTime.trans advancedTime⟩

/-- With zero overhead and no intervening Return, an idle round enters Waiting immediately,
stays there up to its scheduled release, and enters Counting at that release. -/
theorem ideal_waiting_to_counting (env : Environment) (idle : HostState)
    (phase : idle.store.root__reflex__phase = .idle) (empty : idle.pending = []) :
    let waiting := ((ReflexSystem.returnKey env).run idle).2
    ∃ ticket release,
      waiting.store.root__reflex__phase = .waiting ticket ∧
      waiting.nextRelease = some release ∧
      (∀ time < release, (tickAt env time waiting).store.root__reflex__phase = .waiting ticket) ∧
      let counting := tickAt env release waiting
      counting.store.root__reflex__phase = .counting ∧
      counting.time = release ∧ counting.store.root__timer__started = release ∧
      seconds 2 ≤ counting.time - waiting.time ∧ counting.time - waiting.time < seconds 4 := by
  dsimp only
  let waiting := ((ReflexSystem.returnKey env).run idle).2
  obtain ⟨waitingTime, entry, sample, waitingPhase, pending, message, release⟩ :=
    entersWaiting env idle phase empty
  have bounds := waitDuration_bounds sample
  have beforeRelease : waiting.time < entry.release := by
    change waiting.time = idle.time at waitingTime
    rw [waitingTime, release]
    have positive : 0 < waitDuration sample := Nat.lt_of_lt_of_le (by decide : 0 < seconds 2) bounds.1
    omega
  obtain ⟨countingPhase, countingTime, resetTime⟩ :=
    countsAtRelease env waiting entry pending message (Nat.le_of_lt beforeRelease)
  have elapsed : (tickAt env entry.release waiting).time - waiting.time = waitDuration sample := by
    change waiting.time = idle.time at waitingTime
    rw [countingTime, waitingTime, release, Nat.add_sub_cancel_left]
  refine ⟨entry.ticket, entry.release, waitingPhase, ?_, ?_, countingPhase, countingTime, resetTime, ?_⟩
  · simp [Machine.nextRelease, pending]
  · intro time early
    let advanced := ((advanceTo time).run waiting).2
    have notReady : advanced.time < entry.release := Nat.max_lt.mpr ⟨beforeRelease, early⟩
    have noStep := step_before_release (ReflexSystem.dispatch env) advanced entry [] pending notReady
    change ((step (ReflexSystem.dispatch env)).run advanced).2.store.root__reflex__phase = _
    rw [noStep]
    exact waitingPhase
  · rw [elapsed]
    exact bounds

end ReflexExample
