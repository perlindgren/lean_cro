import Lean.Data.Json

open Lean

namespace NativeQueue

/-- Predicates accepted by the queue's Lean interpreter and native emitter. -/
inductive Rule where
  | occupied
  | found
  | earlier
  | neg (rule : Rule)
  | both (left right : Rule)
  | either (left right : Rule)

def enqueueRule : Rule := .both (.neg .occupied) (.neg .found)
def dispatchRule : Rule := .both .occupied (.either (.neg .found) .earlier)

def Rule.replace (slot : Option Nat) (best : Option (Option Nat)) : Rule → Bool
  | .occupied => slot.isSome
  | .found => best.isSome
  | .earlier => match slot, best with
    | some release, some (some old) => release < old
    | _, _ => false
  | .neg rule => !(rule.replace slot best)
  | .both left right => left.replace slot best && right.replace slot best
  | .either left right => left.replace slot best || right.replace slot best

def select (rule : Rule) (slots : Array (Option Nat)) : Option Nat := Id.run do
  let mut best := none
  for i in [:slots.size] do
    let slot := slots[i]!
    if rule.replace slot (best.map fun j => slots[j]!) then
      best := some i
  return best

def enqueue (slots : Array (Option Nat)) (release : Nat) : Option (Array (Option Nat)) :=
  (select enqueueRule slots).map fun i => slots.setIfInBounds i (some release)

def take (slots : Array (Option Nat)) : Option (Nat × Array (Option Nat)) :=
  (select dispatchRule slots).map fun i => (i, slots.setIfInBounds i none)

theorem enqueue_size (slots : Array (Option Nat)) (release : Nat) (next : Array (Option Nat))
    (ok : enqueue slots release = some next) : next.size = slots.size := by
  unfold enqueue at ok
  cases h : select enqueueRule slots with
  | none => simp [h] at ok
  | some i =>
    simp [h] at ok
    rw [← ok]
    simp

theorem take_size (slots : Array (Option Nat)) (index : Nat) (next : Array (Option Nat))
    (ok : take slots = some (index, next)) : next.size = slots.size := by
  unfold take at ok
  cases h : select dispatchRule slots with
  | none => simp [h] at ok
  | some i =>
    have same : (i, slots.setIfInBounds i none) = (index, next) := by
      simpa [h] using ok
    rw [← (Prod.mk.inj same).2]
    simp

example : enqueue #[some 1, some 4] 7 = none := by native_decide
example : take #[some 10, some 3, some 3] = some (1, #[some 10, none, some 3]) := by native_decide
example : enqueue #[some 10, none, some 3] 8 = some #[some 10, some 8, some 3] := by native_decide

private def Rule.cPredicate : Rule → String
  | .occupied => "queue_slots[i].target != NULL"
  | .found => "best != QUEUE_CAPACITY"
  | .earlier =>
    "(best != QUEUE_CAPACITY && queue_slots[i].release < queue_slots[best].release)"
  | .neg rule => s!"!({rule.cPredicate})"
  | .both left right => s!"({left.cPredicate}) && ({right.cPredicate})"
  | .either left right => s!"({left.cPredicate}) || ({right.cPredicate})"

private def emitSelector (name : String) (rule : Rule) : IO Unit := do
  IO.println (s!"static size_t {name}(void) " ++ "{")
  IO.println "    size_t best = QUEUE_CAPACITY;"
  IO.println "    for (size_t i = 0; i < QUEUE_CAPACITY; ++i)"
  IO.println s!"        if ({rule.cPredicate}) best = i;"
  IO.println "    return best;"
  IO.println "}"

private def hasInt32Payload (program : Json) : Except String Bool := do
  let operations ← program.getObjValAs? (Array Json) "operations"
  let mut payload := false
  for operation in operations do
    if ← operation.getObjValAs? Bool "action" then
      let arguments ← operation.getObjValAs? (Array Json) "arguments"
      if !arguments.isEmpty then
        let types ← arguments.mapM (·.getObjValAs? String "type")
        unless types == #["Int32"] do
          throw "expected a parameterless action or a single Int32 payload"
        payload := true
  return payload

def generate (capacity : Nat) (payload : Bool) : IO Unit := do
  if capacity == 0 then throw (IO.userError "queue capacity must be positive")
  IO.println s!"#define QUEUE_CAPACITY {capacity}"
  IO.println "struct queue_entry {"
  IO.println "    void (*target)(uint32_t);"
  IO.println "    uint64_t release;"
  if payload then IO.println "    uint32_t payload;"
  IO.println "};"
  IO.println "static struct queue_entry queue_slots[QUEUE_CAPACITY];"
  emitSelector "queue_vacant" enqueueRule
  emitSelector "queue_next" dispatchRule
  IO.println "static bool queue_enqueue(void (*target)(uint32_t), uint64_t release, uint32_t payload) {"
  IO.println "    size_t slot = queue_vacant();"
  IO.println "    if (slot == QUEUE_CAPACITY) return false;"
  if payload then
    IO.println "    queue_slots[slot] = (struct queue_entry){target, release, payload};"
  else
    IO.println "    (void)payload;"
    IO.println "    queue_slots[slot] = (struct queue_entry){target, release};"
  IO.println "    return true;"
  IO.println "}"
  IO.println "static struct queue_entry queue_take(size_t slot) {"
  IO.println "    struct queue_entry entry = queue_slots[slot];"
  IO.println "    queue_slots[slot].target = NULL;"
  IO.println "    return entry;"
  IO.println "}"
  IO.println "static void queue_dispatch(struct queue_entry entry) {"
  IO.println (if payload then "    entry.target(entry.payload);" else "    entry.target(0);")
  IO.println "}"

end NativeQueue

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected elaborated backend export")
  let source ← IO.FS.readFile path
  let .ok program := Json.parse source | throw (IO.userError "native backend: invalid backend export")
  let .ok bound := program.getObjValAs? Nat "queueCapacity"
    | throw (IO.userError "native backend: elaboration could not establish a finite queue bound")
  match NativeQueue.hasInt32Payload program with
  | .ok payload => NativeQueue.generate (max 1 bound) payload
  | .error message => throw (IO.userError s!"native backend: {message}")
