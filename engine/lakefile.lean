import Lake
open System Lake DSL

package «graphlang-engine» where
  version := v!"0.1.0"
  testDriver := "storeTests"

require graphlang from "../formal"

require leancrypto from git
  "https://github.com/paulbutcher/leancrypto" @ "19d734813c8e0286d2d3b9c8585e92df2b07f98f"

/-- The store's only C code: a file handle that can read and write at any position. -/
target file.o pkg : FilePath := do
  let source ← inputTextFile <| pkg.dir / "native" / "file.c"
  let flags := #["-I", (← getLeanIncludeDir).toString]
  buildO (pkg.buildDir / "native" / "file.o") source flags
    (traceArgs := #["-fPIC", "-O2", "-Wall", "-Wextra", "-Werror"]) (extraDepTrace := getLeanTrace)

extern_lib puddingfile pkg := do
  buildStaticLib (pkg.staticLibDir / nameToStaticLib "puddingfile") #[← file.o.fetch]

@[default_target]
lean_lib GraphlangEngine

lean_exe fileTests where
  root := `FileTests
  srcDir := "tests"

lean_exe storeTests where
  root := `StoreTests
  srcDir := "tests"

lean_exe graphTests where
  root := `GraphTests
  srcDir := "tests"
