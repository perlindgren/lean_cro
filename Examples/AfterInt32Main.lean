import Examples.AfterInt32Example
import Examples.AfterRunner

@[extern "leancro_heap_usage"]
private opaque heapUsage : IO (Option (Nat × Nat))

private def reportHeap : IO Unit := do
  match ← heapUsage with
  | some (blocks, bytes) => IO.eprintln s!"heap: blocks={blocks} usable_bytes={bytes}"
  | none => IO.eprintln "heap: snapshot unavailable"

def main : IO Unit :=
  AfterRunner.run (fun env time => AfterInt32Example.boot env time) AfterInt32Example.tickAt reportHeap
