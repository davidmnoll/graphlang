import GraphlangEngine.Graph
import GraphlangEngine.NodeQuery
import Graphlang.Mesh.Cid
open Graphlang Graphlang.Persist Graphlang.Mesh
def chk (b : Bool) (s : String) : IO Unit := unless b do throw (IO.userError s!"FAILED {s}")
/-- What runs in place of two definitions is proved equal to them (`canon_eq_canonFast`,
`dedupExactEdges_eq_fast`); this runs the compiled code against them as well. -/
def fastForms : IO Unit := do
  let mut seed := 12345
  for size in [0, 1, 2, 5, 40, 300] do
    let mut nats : List Nat := []
    for _ in [0:size] do
      seed := (seed * 1103515245 + 12345) % 2147483648
      nats := (seed / 65536 % 17) :: nats
    -- Rows of nodes, with repeats.
    let rows := nats.map fun n => (Read.ofNat (n % 5), Read.ofStr (toString (n % 7)))
    let spec := rows.foldr (Rows.insert Canon.rowOrder) []
    chk (Rows.canon Canon.rowOrder rows == spec) s!"canon of {size} rows"
    -- Edges, with repeats and with two places for one hash.
    let edges := nats.map fun n =>
      ((⟨.at (n % 3), n % 5⟩ : PuddingDB.Log.Stored), (⟨.at (n % 2), n % 4⟩ : PuddingDB.Log.Stored))
    let rec dedup : List (PuddingDB.Log.Stored × PuddingDB.Log.Stored) → List (PuddingDB.Log.Stored × PuddingDB.Log.Stored)
      | [] => []
      | x :: xs => x :: (dedup xs).filter (· != x)
    chk (Stored.dedupExactEdges edges == dedup edges) s!"dedup of {size} edges"

/-- The five rules over stored nodes (`Mesh/Unfold`): the kernel's first program, kept
beside a long text, steps to what the kernel's evaluator finds on trees, and the text is
never read. -/
def overStored (dir : System.FilePath) : IO Unit := do
  let path := dir / "u" / "graph"
  let h ← graph path
  let env := Fos.Core.Finite.ws1
  let x := Fos.Core.Finite.prog1
  let big := Read.ofStr (String.ofList (List.replicate 70000 'q'))
  let writes := [put "s" "env" env, put "s" "x" x, put "s" "big" big]
  let .ok _ ← h.commit "ada" { base := emptyId, message := "kept", writes } none [] false
    | throw (IO.userError "kept")
  let t0 ← IO.monoMsNow
  let found ← withGraph path fun g => do
    let v ← g.head
    let some e ← g.heldAt v "s" (Cid.cid (Read.ofStr "env")) | throw (IO.userError "env")
    let some a ← g.heldAt v "s" (Cid.cid (Read.ofStr "x")) | throw (IO.userError "x")
    let zero ← g.log.putNode []
    let outs ← Unfold.steps g.asNodes zero 16 1 e a
    outs.mapM fun s => g.get s.link
  let t1 ← IO.monoMsNow
  let want := (Fos.Core.Finite.evalStepData 1 [] [] env x).map fun w => Canon.canon w.1
  let got := found.map Canon.canon
  chk (!want.isEmpty && got.all want.contains && want.all got.contains) "steps over stored nodes"
  IO.println s!"steps over stored nodes: {got.length} found in {t1 - t0} ms"

def main : IO Unit := IO.FS.withTempDir fun dir => do
  overStored dir
  fastForms
  let h ← graph (dir / "g" / "graph")
  let a := Read.obj [("b", Read.ofNat 1), ("a", Read.ofItems [Read.ofStr "x", Read.null, Fos.Core.Finite.fZero])]
  let .ok v1 ← h.commit "ada" { base := emptyId, message := "one", writes := [put "s" "a" a, add "s" (Read.ofStr "m")] } none [] false | throw (IO.userError "c1")
  chk ((← h.head) == v1) "head"
  chk ((← h.at? v1 "s" "a") == some (Canon.canon a)) "held"
  chk ((← h.members v1 "s") == [Read.ofStr "m"]) "members"
  chk ((← h.named v1 "s").map (·.1) == ["a"]) "named"
  chk ((← h.scopes v1) == ["s"]) "scopes"
  let some i ← h.info v1 | throw (IO.userError "info")
  chk (i.author == "ada" && i.message == "one" && i.previous == emptyId) "info"
  -- conflict
  let .ok v2 ← h.commit "ada" { base := v1.id, message := "two", writes := [put "s" "a" (Read.ofNat 2)] } none [] false | throw (IO.userError "c2")
  match ← h.commit "bob" { base := v1.id, message := "three", writes := [put "s" "a" (Read.ofNat 3)] } none [] false with
  | .error (.conflict hd sc) => chk (hd == v2.id && sc == #["s"]) "conflict detail"
  | _ => throw (IO.userError "expected conflict")
  let .ok v3 ← h.commit "bob" { base := v1.id, message := "other", writes := [put "s" "c" (Read.ofNat 3)] } none [put "x" "k" a] false | throw (IO.userError "c3")
  chk ((← h.at? v3 "s" "a") == some (Read.ofNat 2) && (← h.at? v3 "x" "k") == some (Canon.canon a)) "merged"
  -- stage on a line
  let .ok l1 ← h.commit "ada" { base := v3.id, message := "line", writes := [drop "s" "a", remove "s" (Read.ofStr "m")] } (some v3.id) [] false | throw (IO.userError "l1")
  chk ((← h.head) == v3 && (← h.at? l1 "s" "a") == none && (← h.members l1 "s") == []) "line"
  let net ← h.net v3 l1
  chk (net.length == 2 && net.all (·.node.isNone)) "net"
  chk ((← h.find? l1.id).map (·.offset) == some l1.offset && (← h.find? (hexId 5)).isNone) "find"
  chk ((← h.mark v3 "s") != (← h.mark l1 "s") && (← h.mark v3 "nope") == 0) "mark"
  -- An identity worked out from the rows is the one the store gives them.
  let viaStore ← h.commit "ada" { base := v3.id, message := "id", writes := [put "ids" "a" a] } (some v3.id) [] true
  chk (viaStore matches .ok _) "dry"
  let r ← graph (dir / "g" / "graph") (writable := false)
  chk ((← r.head) == v3 && (← r.at? v3 "s" "c") == some (Read.ofNat 3) && (← r.scopes v3) == ["s", "x"]) "read only"
  chk ((← (← graph (dir / "none") (writable := false)).head) == .empty) "nothing kept"
  -- reopen
  let h2 ← graph (dir / "g" / "graph")
  chk ((← h2.head) == v3 && (← h2.at? v3 "x" "k") == some (Canon.canon a)) "reopen"
  chk ((← h2.find? l1.id).isSome) "staged survives"
  -- Packed literals preserve exact `Mesh/Cid` identity AND unfold lazily when stepped into!
  for s in ["", "a", "hello world", "éü😀", String.ofList (List.replicate 50 'x')] do
    chk (Cid.cidStr s == Cid.cid (Read.ofStr s)) s!"cidStr matches cid on '{s}'"
  for i in [(0 : Int), 1, -1, 42, -999999, 9223372036854775807, -9223372036854775808] do
    chk (Cid.cidInt i == Cid.cid (Read.ofInt i)) s!"cidInt matches cid on {i}"
  -- Step inside a packed literal via `Unfold.steps`: replacing kind 3 with kind 2 turns a packed
  -- string's outer row lazily into its exact expanded row result!
  let lazyOk ← withGraph (dir / "g" / "graph") fun g => do
    let packed ← g.put (Read.ofStr "hi")
    let k3 ← g.put (Data.kind 3)
    let target ← g.put (Read.ofNat 9)
    let env ← g.asNodes.ofRows [(target, k3)]
    let zero ← g.log.putNode []
    let outs ← Unfold.steps g.asNodes zero 2 0 env packed
    let got ← outs.mapM fun s => g.get s.link
    let want := (Fos.Core.Finite.evalStepData 0 [] [] (Fos.Core.Finite.ofFRows [(Read.ofNat 9, Data.kind 3)]) (Read.ofStr "hi")).map fun w => Canon.canon w.1
    return !want.isEmpty && got.all (fun x => want.contains (Canon.canon x)) && want.all (fun x => got.any (fun y => Canon.canon y == x))
  chk lazyOk "packed literal unfolds lazily under Unfold.steps"
  -- long text: packed literal keeps disk size ~70 KB instead of 3.4 MB!
  let big := Read.ofStr (String.ofList (List.replicate 70000 'q'))
  let t1 ← IO.monoMsNow
  h2.keep "big" [put "s" "big" big]
  let t2 ← IO.monoMsNow
  let hd ← h2.head
  let back ← h2.at? hd "s" "big"
  let t3 ← IO.monoMsNow
  let bytes := (← (dir / "g" / "graph").metadata).byteSize
  chk (back.bind Read.str? |>.map (·.length) |> (· == some 70000)) "big back"
  chk (bytes < 200000) s!"packed 70,000-char string should be < 200 KB on disk, got {bytes} bytes"
  -- Trie-sharded scope test: 1,000 keys shard into a radix-16 trie of ordinary nodes;
  -- single-key point lookup, update, walk, and `net` diff touch only O(log₁₆ N) nodes!
  let ht ← graph (dir / "trie" / "graph")
  let manyWrites := (List.range 1000).map fun i => put "bigscope" s!"k{i}" (Read.ofNat i)
  let .ok vt1 ← ht.commit "ada" { base := emptyId, message := "1000 keys", writes := manyWrites } none [] false
    | throw (IO.userError "trie bulk commit")
  let tLookup0 ← IO.monoMsNow
  let got500 ← ht.at? vt1 "bigscope" "k500"
  let tLookup1 ← IO.monoMsNow
  chk (got500 == some (Read.ofNat 500)) "trie point read k500"
  let walked ← ht.walk vt1 [Read.ofStr "state", Read.ofStr "bigscope", Read.ofStr "k777"]
  chk (match walked with | some (some (.literal .int "777"), []) => true | _ => false) "trie walk k777"
  let tUpd0 ← IO.monoMsNow
  let .ok vt2 ← ht.commit "ada" { base := vt1.id, message := "update 1", writes := [put "bigscope" "k500" (Read.ofNat 9999)] } none [] false
    | throw (IO.userError "trie 1-key update")
  let tUpd1 ← IO.monoMsNow
  let diff ← ht.net vt1 vt2
  chk (diff.length == 1 && (← ht.at? vt2 "bigscope" "k500") == some (Read.ofNat 9999) &&
       (← ht.at? vt2 "bigscope" "k501") == some (Read.ofNat 501)) "trie 1-key update + net diff"
  let allEntries ← ht.named vt2 "bigscope"
  chk (allEntries.length == 1000) s!"trie named count: {allEntries.length}"
  -- Cursor capability tests: O(1) .index locate (including read-only reader), direct byte-slice
  -- streaming of a 70,000-char packed literal, and disk-cursor Unfold.evalModal!
  let some bigCur ← h2.cursorOf hd ⟨"s", Read.ofStr "big"⟩ | throw (IO.userError "cursorOf big")
  let some bigOff := bigCur.offset? | throw (IO.userError "big must have a file offset cursor")
  chk (bigOff ≥ PuddingDB.Log.dataStart) "big cursor offset is in log data region"
  let h2ro ← graph (dir / "g" / "graph") (writable := false)
  let some locCur ← h2ro.locate bigCur.hash | throw (IO.userError "read-only locate via .index failed")
  chk (locCur.offset? == some bigOff) "read-only locate returns exact same file cursor"
  let some (.atom .str 70000 none) ← h2ro.readAt locCur | throw (IO.userError "readAt big should return header only")
  let tSlice0 ← IO.monoMsNow
  let some (.str, 70000, sliceTxt) ← h2ro.readSlice locCur 35000 64 | throw (IO.userError "readSlice failed")
  let tSlice1 ← IO.monoMsNow
  chk (sliceTxt == String.ofList (List.replicate 64 'q')) "readSlice exact 64-byte slice"
  let tEv0 ← IO.monoMsNow
  let evRes ← ht.evalCursor vt2 "bigscope" [(["tok"], "k500")] .structural
    [Data.name ["tok"]] [] (Read.obj [("val", Data.name ["tok"]), ("tag", Read.ofStr "ok")]) 4
  let tEv1 ← IO.monoMsNow
  chk (match evRes with
    | .terminated [out] => Read.get out "val" == some (Read.ofNat 9999) && Read.get out "tag" == some (Read.ofStr "ok")
    | _ => false) "evalCursor over 1,000-key trie scope"
  IO.println s!"cursor streaming: slice 64B of 70KB in {tSlice1 - tSlice0} ms, disk-cursor linear eval on 1,000-key trie in {tEv1 - tEv0} ms"
  -- Native NodeQuery tests (type, SQL, Datalog) directly over disk cursors without Value conversion
  let hq ← graph (dir / "nq" / "graph")
  let blobPayload := String.ofList (List.replicate 4000 'z')
  let blobWrites := (List.range 100).map fun i =>
    add "qscope" (Read.obj [("Blob.mk", Read.obj [("id", Read.ofNat i), ("body", Read.ofStr blobPayload)])])
  let itemWrites := [
    add "qscope" (Read.obj [("Item.mk", Read.obj [("name", Read.ofStr "alpha"), ("score", Read.ofNat 30)])]),
    add "qscope" (Read.obj [("Item.mk", Read.obj [("name", Read.ofStr "beta"), ("score", Read.ofNat 10)])]),
    add "qscope" (Read.obj [("Item.mk", Read.obj [("name", Read.ofStr "gamma"), ("score", Read.ofNat 20)])])
  ]
  let .ok vq ← hq.commit "ada" { base := emptyId, message := "nq", writes := blobWrites ++ itemWrites } none [] false
    | throw (IO.userError "nq commit")
  let itemSchema : PuddingDB.Schema := {
    shapes := #[.sum #[("Item.mk", #[("name", 1), ("score", 2)])], .str, .nat]
    refined := false }
  -- Cancel between roots even if no row has been emitted.
  let checks ← IO.mkRef 0
  let cancel := do
    checks.modify (· + 1)
    return (← checks.get) >= 10
  let missing : PuddingDB.Schema := { shapes := #[.sum #[("Missing.mk", #[])]], refined := false }
  let fallback := { hq with postings := fun _ _ _ => pure none }
  Graphlang.NodeQuery.streamType fallback vq (· == "qscope") #[] missing
    (fun _ => throw (IO.userError "unexpected match")) cancel
  chk ((← checks.get) == 10) "sparse stream stops walking on cancellation"
  let tNq0 ← IO.monoMsNow
  let nv ← Graphlang.NodeQuery.loadView hq vq (· == "qscope")
  let matched ← Graphlang.NodeQuery.selectJson nv itemSchema
  let .ok sqlPlan := PuddingDB.Query.plan "SELECT .name, .score FROM Item WHERE .score >= 20 ORDER BY .score DESC" .null [("Item", itemSchema)]
    | throw (IO.userError "nq sql plan")
  let .ok sqlOut ← Graphlang.NodeQuery.runSql sqlPlan nv .execute
    | throw (IO.userError "nq sql run")
  let dlProg : PuddingDB.Datalog.Program := {
    sources := #[{ relation := "item", type := "Item", fields := #[".name", ".score"] }]
    rules := #[{ head := { relation := "out", terms := #[.str "$n", .str "$s"] }
                 body := #[{ relation := "item", terms := #[.str "$n", .str "$s"] }] }]
    output := "out" }
  let .ok dlOut ← Graphlang.NodeQuery.runDatalog dlProg [("Item", itemSchema)] nv .execute
    | throw (IO.userError "nq datalog run")
  let noScan := { hq with scopeRoot := fun _ _ => throw (IO.userError "unexpected full scan") }
  let byType ← Graphlang.NodeQuery.loadView noScan vq (· == "qscope")
    (terms := Graphlang.NodeQuery.typeTerms itemSchema)
  chk (byType.objects.size < 20 && (← Graphlang.NodeQuery.selectJson byType itemSchema).size == 3)
    "constructor postings omit unrelated records"
  let .ok eqPlan := PuddingDB.Query.plan "SELECT .name FROM Item WHERE .score = 20" .null [("Item", itemSchema)]
    | throw (IO.userError "equality plan")
  let terms := Graphlang.NodeQuery.sqlTerms eqPlan
  let byField ← Graphlang.NodeQuery.loadView noScan vq (· == "qscope") (terms := terms)
  chk ((← Graphlang.NodeQuery.selectJson byField itemSchema).size == 1) "field posting"
  let some gamma := itemWrites[2]?.bind (·.node) | throw (IO.userError "gamma")
  let container := Read.obj [("Outer.mk", Read.obj [("child", gamma)])]
  let .ok changed ← hq.commit "ada" { base := vq.id, message := "nested", writes :=
    [remove "qscope" gamma, put "qscope" "nested" (Read.obj [("value", container)])] } none [] false
    | throw (IO.userError "nested commit")
  let .ok replaced ← hq.commit "ada" { base := changed.id, message := "replace", writes :=
    [put "qscope" "nested" (Read.obj [("value", Read.ofStr "gone")])] } none [] false
    | throw (IO.userError "replace commit")
  for (version, size) in [(vq, 1), (changed, 1), (replaced, 0)] do
    let view ← Graphlang.NodeQuery.loadView noScan version (· == "qscope") (terms := terms)
    chk ((← Graphlang.NodeQuery.selectJson view itemSchema).size == size) "snapshot posting update"
  let tNq1 ← IO.monoMsNow
  chk (matched.size == 3) s!"nq type match count: {matched.size}"
  chk ((sqlOut.getObjValAs? (Array Lean.Json) "rows").toOption.map (·.size) == some 2) s!"nq sql rows: {sqlOut.compress}"
  chk ((dlOut.getObjValAs? (Array Lean.Json) "rows").toOption.map (·.size) == some 3) s!"nq datalog rows: {dlOut.compress}"
  IO.println s!"native node queries (type + SQL + Datalog over 100 4KB blobs + 3 items): {tNq1 - tNq0} ms"
  IO.println s!"trie scope (1,000 keys): 1-key read in {tLookup1 - tLookup0} ms, 1-key update in {tUpd1 - tUpd0} ms"
  IO.println s!"graph tests passed (70,000 characters: kept in {t2-t1} ms, read in {t3-t2} ms, {bytes} bytes)"
