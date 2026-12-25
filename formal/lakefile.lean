import Lake
open Lake DSL System

package graphlang where
  version := v!"0.2.0"
  moreLinkArgs := if System.Platform.isOSX then #[] else #["-lcrypto"]

target shim.o pkg : FilePath := do
  let src ← inputTextFile (pkg.dir / "shim.c")
  let flags := #["-I", (← getLeanIncludeDir).toString]
  buildO (pkg.buildDir / "native" / "shim.o") src flags
    (traceArgs := #["-fPIC", "-O2", "-Wall", "-Werror"]) (extraDepTrace := getLeanTrace)

extern_lib graphlang_io pkg := do
  buildStaticLib (pkg.staticLibDir / nameToStaticLib "graphlang_io") #[← shim.o.fetch]

target stdlibRows pkg : FilePath := do
  let output ← IO.Process.output { cmd := "python3", args :=
    #[(pkg.dir / "closure.py").toString, "--stdlib", pkg.dir.toString] }
  unless output.exitCode == 0 do error output.stderr
  logInfo output.stdout.trimAscii.toString
  inputTextFile (pkg.dir / ".lake" / "stdlib.rows")

target dataVersion pkg : FilePath := inputTextFile (pkg.dir / "data.version")

lean_lib Graphlang where
  roots := #[`Graphlang, `GraphlangWasm]
  needs := #[`@/stdlibRows, `@/dataVersion]
  precompileModules := true
@[default_target] lean_exe graphlang where
  root := `Native
