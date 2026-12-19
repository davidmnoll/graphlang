import Lake
open System Lake DSL

package «graphlang-formats» where
  version := v!"0.1.0"
  testDriver := "formatTests"

require «graphlang-engine» from "../engine"

require MD4Lean from git
  "https://github.com/acmepjz/md4lean.git" @ "1651a1ae9f51979811c934203503a2c383c79d3e"

require L4YAML from git
  "https://github.com/nasa-jpl/L4YAML.git" @ "d5cf364dd623863b4c4ccae06bb6753e2c12df72"

@[default_target]
lean_lib GraphlangFormats

lean_exe formatTests where
  root := `FormatTests
  srcDir := "tests"

lean_exe yamlTests where
  root := `YamlTests
  srcDir := "tests"

lean_exe latexTests where
  root := `LatexTests
  srcDir := "tests"
