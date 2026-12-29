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
  let rows := pkg.dir / ".lake" / "stdlib.rows"
  -- Use the WASM build's existing CID index for the native library as well.
  -- include_str needs text, so encode the binary table once at build time.
  let index := pkg.dir / ".lake" / "stdlib.hex"
  let changed ← if ← index.pathExists then
      pure ((← index.metadata).modified < (← rows.metadata).modified ||
        (← index.metadata).modified < (← (pkg.dir / "closure.py").metadata).modified)
    else pure true
  if changed then
    IO.FS.withTempFile fun _ temp => do
      let result ← IO.Process.output {cmd := "python3", args :=
        #[(pkg.dir / "closure.py").toString,"--index-wasm",rows.toString,temp.toString]}
      unless result.exitCode == 0 do error result.stderr
      let bytes ← IO.FS.readBinFile temp
      let mut pos := 1
      while bytes[pos]! ≥ 128 do pos := pos + 1
      let start := pos + 2 + bytes[pos+1]!.toNat
      let digits := "0123456789abcdef".toUTF8
      let mut encoded := ByteArray.emptyWithCapacity (bytes.size*2)
      for i in [start:bytes.size] do
        let b := bytes[i]!.toNat
        encoded := (encoded.push digits[b/16]!).push digits[b%16]!
      IO.FS.writeBinFile index encoded
  inputTextFile rows

target dataVersion pkg : FilePath := inputTextFile (pkg.dir / "data.version")

lean_lib Graphlang where
  roots := #[`Graphlang, `GraphlangWasm]
  needs := #[`@/stdlibRows, `@/dataVersion]
  precompileModules := true
@[default_target] lean_exe graphlang where
  root := `Native
