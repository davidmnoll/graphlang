import GraphlangWasm
/-! Prints the native evaluator's answer to each case, one per line, for the WebAssembly test. -/
def main (args : List String) : IO Unit := do
  let text ← IO.FS.readFile args.head!
  for line in text.splitOn "\n" do
    if line != "" then IO.println (Graphlang.Wasm.eval line)
