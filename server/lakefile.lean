import Lake
open System Lake DSL

package «graphlang-server» where
  version := v!"0.1.0"
  testDriver := "filesTests"

require «graphlang-accounts» from "../accounts"
require «graphlang-formats» from "../formats"

@[default_target]
lean_lib GraphlangServer

/-- The evaluator as one exported function, for the WebAssembly build. -/
@[default_target]
lean_lib GraphlangWasm

@[default_target]
lean_exe «graphlang-db» where
  root := `DatabaseMain

@[default_target]
lean_exe «graphlang-node» where
  root := `NodeMain

/-- The formats, as a capability module that connects to an instance. -/
@[default_target]
lean_exe «graphlang-format-module» where
  root := `FormatsMain

/-- A directory of documents kept in step with a scope of the store, as a capability module. -/
@[default_target]
lean_exe «graphlang-files-module» where
  root := `FilesMain

lean_exe nodeTests where
  root := `NodeTests
  srcDir := "tests"

lean_exe filesTests where
  root := `FilesTests
  srcDir := "tests"

/-- Reads one Lean file in its own process; `LeanFormat` starts it by this name. -/
lean_exe «pudding-lean» where
  root := `LeanMain
  supportInterpreter := true
