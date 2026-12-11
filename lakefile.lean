import Lake

open System Lake DSL

package lean_cro where
  version := v!"0.1.0"

require «lean-fmt» from git "https://github.com/jcreinhold/lean-fmt" @ "v4.36.0"

lean_lib LeanCro

@[default_target]
lean_lib Examples

@[default_target]
lean_exe lean_cro where
  root := `Main

@[default_target]
lean_exe reflex where
  root := `Examples.ReflexMain

@[default_target]
lean_exe after where
  root := `Examples.AfterMain

input_file afterHeapSource where
  path := "Examples/AfterHeap.c"
  text := true

target afterHeapO pkg : FilePath := do
  let source ← afterHeapSource.fetch
  buildLeanO (pkg.buildDir / "after_heap.o") source

@[default_target]
lean_exe «after-int32» where
  root := `Examples.AfterInt32Main
  moreLinkObjs := #[afterHeapO]

@[default_target]
lean_exe «arg-i32» where
  root := `Examples.ArgI32Main

@[default_target]
lean_exe «shared-resource» where
  root := `Examples.SharedResourceMain

script «system-docs» (args) do
  let child ← IO.Process.spawn {
    cmd := "python3"
    args := #["Docs/system.py"] ++ args.toArray
  }
  child.wait

@[default_target]
lean_exe «timed-actions» where
  root := `Examples.TimedActionsMain

@[default_target]
lean_exe «init-idle» where
  root := `Examples.InitIdleMain
