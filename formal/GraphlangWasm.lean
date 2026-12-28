import Graphlang.Mesh.Canon

namespace Graphlang.Wasm
open Fos.Core.Finite Mesh.Canon

variable {m : Type → Type} [Monad m] {N σ : Type} [DecidableEq N] [Ord N]

/-- Record positions are ordinary structural indices. A sequence retains
    distinct occurrences even when values coincide. -/
def record (s : Stdlib.Access m N σ) (put : FNode → m N) (xs : List N) : m N := do
  let zero ← put fZero
  let mut index := zero
  let mut rows := []
  for x in xs do
    unless rows.isEmpty do index ← s.make [(zero,index)]
    rows := (x,index) :: rows
  s.make rows.reverse

structure PageLayout (N : Type) where
  pages : N
  height : N
  width : Nat

def pageLayout? (s : Stdlib.Access m N σ) (key : Nat → m N) (spec : N) :
    m (Option (PageLayout N)) := do
  let [pages] ← s.fibre spec (← key 0) | return none
  let [height] ← s.fibre spec (← key 1) | return none
  let [size] ← s.fibre spec (← key 2) | return none
  let bits ← s.rows size
  if pages == height then return none
  let zero ← key 0
  let one ← key 1
  let mut width := 0
  for i in [:bits.length] do
    let [b] := s.hit bits (← key i) | return none
    if b == one then width := width + 2^i
    else unless b == zero do return none
  if width < 2 then return none
  return some ⟨pages,height,width⟩

def PageLayout.packFrom (t : PageLayout N) (make : List (N × N) → m N)
    (index : Nat → m N) (encode : Array N → m N) (size : Nat)
    (leaf : Nat → Nat → m N) : m N := do
  if size ≤ t.width then return ← leaf 0 size
  let mut level := #[]
  let mut count := size
  let mut depth := 0
  while count > t.width do
    let mut next := #[]
    for i in [:(count - 1) / t.width + 1] do
      let start := i*t.width
      let stop := min count (start+t.width)
      if depth == 0 then next := next.push (← leaf start stop)
      else
        let r ← encode (level.extract start stop)
        next := next.push (← make [(r,t.pages),(← index depth,t.height)])
    level := next
    count := level.size
    depth := depth + 1
  make [(← encode level,t.pages),(← index depth,t.height)]

def PageLayout.pack (t : PageLayout N) (make : List (N × N) → m N)
    (index : Nat → m N) (encode : Array N → m N) (xs : Array N) : m N :=
  t.packFrom make index encode xs.size fun start stop => encode (xs.extract start stop)

/-- A pending child carries the height its parent requires. Only open the
    next spine when the consumer requests another leaf. -/
abbrev PendingPages (N : Type) := List (N × Option N)

def PageLayout.next? (t : PageLayout N) (s : Stdlib.Access m N σ)
    (index : Nat → m N) (pending : PendingPages N) :
    m (Option (N × PendingPages N)) := do
  let zero ← index 0
  let mut stack := pending
  while let (h,expected) :: rest := stack do
    if expected == some zero then return some (h,rest)
    let links ← s.fibre h t.pages
    if links.isEmpty && expected.isNone then return some (h,rest)
    let [pages] := links | return none
    let fields ← s.rows h
    let [height] := s.hit fields t.height | return none
    unless fields.length == 2 && expected.getD height == height do return none
    let some (v,childHeight) ← s.singleton? height | return none
    unless v == zero do return none
    let children ← s.rows pages
    let n := children.length
    unless n ≥ (if expected.isNone then 2 else 1) && n ≤ t.width &&
        (rest.isEmpty || n == t.width) do return none
    stack := rest
    for i in [:n] do
      let [child] := s.hit children (← index (n-1-i)) | return none
      stack := (child,some childHeight) :: stack
  return none

def PageLayout.foldPages (t : PageLayout N) (s : Stdlib.Access m N σ)
    (index : Nat → m N) (ordered : List (N × N) → m (Array β)) (fail : String → m α)
    (h : N) (init : α) (step : α → Array β → m α) : m α := do
  let mut pending := [(h,none)]
  let mut out := init
  repeat
    let some (leaf,rest) ← t.next? s index pending | return ← fail "invalid page structure"
    let rows ← s.rows leaf
    if rows.length > t.width || (leaf != h && rows.isEmpty) then return ← fail "invalid leaf size"
    unless rest.isEmpty || rows.length == t.width do return ← fail "short interior page"
    out ← step out (← ordered rows)
    if rest.isEmpty then return out
    pending := rest
  return out

def integer? (items : N → m (Array N)) (z u v : N) (signed : Bool) : m (Option Int) := do
  let (bits,sign) ← if signed then do
    let #[bits,sign] ← items v | return none
    pure (bits,sign)
  else pure (v,z)
  let xs ← items bits
  if (sign != z && sign != u) || xs.back? == some sign then return none
  let mut n : Int := if sign == u then -1 else 0
  for b in xs.reverse do
    unless b == z || b == u do return none
    n := 2*n + if b == u then 1 else 0
  return some n

/-! ### Zero-Float Haar / Walsh-Hadamard Structural DAG Embeddings -/

/-- Dimension of structural DAG embeddings (power of 2 with exact integer √64 = 8). -/
def embedDim : Nat := 64

private def zeroEmbedVec : Array Int := Array.replicate embedDim 0

/-- Exact zero-float 64-point Walsh-Hadamard transform scaled by √64 = 8. -/
def wht64 (v : Array Int) : Array Int := Id.run do
  let mut a := if v.size == embedDim then v else zeroEmbedVec
  let mut step := 1
  while step < embedDim do
    let stride := step * 2
    let mut i := 0
    while i < embedDim do
      for j in [:step] do
        let x := a[i + j]!
        let y := a[i + j + step]!
        a := a.set! (i + j) (x + y)
        a := a.set! (i + j + step) (x - y)
      i := i + stride
    step := stride
  return a.map (· / 8)

/-- Discrete Clifford/Haar rotor for the right side of a row `(L, R)`:
    cyclic permutation by 7 (coprime to 64) with alternating sign flip. -/
private def rotRight (v : Array Int) : Array Int := Id.run do
  let mut out := zeroEmbedVec
  for i in [:embedDim] do
    let x := v[i]!
    let signed := if i % 2 == 1 then -x else x
    out := out.set! ((i + 7) % embedDim) signed
  return out

private def unitImpulse (idx : Nat) : Array Int :=
  zeroEmbedVec.set! (idx % embedDim) 128

/-- Asymmetric zero-float binding of row `(L, R)`: preserves linear subtree
    similarity while distinguishing `(L, R)` from `(R, L)` and swapped bindings. -/
def bindRowEmbed (vL vR : Array Int) : Array Int := Id.run do
  let r := rotRight vR
  let mut mixed := zeroEmbedVec
  for i in [:embedDim] do
    let a := vL[i]!
    let b := r[i]!
    let sB : Int := if r[(i + 13) % embedDim]! ≥ 0 then 1 else -1
    let sA : Int := if vL[(i + 29) % embedDim]! ≥ 0 then 1 else -1
    mixed := mixed.set! i (a + b + (sB * a) / 2 + (sA * b) / 2)
  return wht64 mixed

/-- Power-of-two integer scaling keeps coordinates within `[-1024, 1024]` without floats. -/
def normalizeEmbed (v : Array Int) : Array Int := Id.run do
  let mut maxAbs : Nat := 0
  for x in v do
    let a := x.natAbs
    if a > maxAbs then maxAbs := a
  let mut shift : Nat := 0
  while (maxAbs >>> shift) > 1024 do shift := shift + 1
  if shift == 0 then return v
  let div : Int := Int.ofNat (1 <<< shift)
  return v.map (· / div)

/-- 64-bit Matryoshka Haar sign signature (MSB = coordinate 0). -/
def sig64 (v : Array Int) : UInt64 := Id.run do
  let h := wht64 v
  let mut bits : UInt64 := 0
  for i in [:embedDim] do
    bits := (bits <<< 1) ||| (if h[i]! ≥ 0 then 1 else 0)
  return bits

def hamming64 (a b : UInt64) : Nat := Id.run do
  let mut x := a ^^^ b
  let mut count := 0
  for _ in [:64] do
    if (x &&& 1) == 1 then count := count + 1
    x := x >>> 1
  return count

/-- Ultrametric longest common prefix length (`0..64`, matching `TrieExp.lcp`). -/
def lcp64 (a b : UInt64) : Nat := Id.run do
  let x := a ^^^ b
  let mut count := 0
  for i in [:64] do
    if ((x >>> (63 - i).toUInt64) &&& 1) != 0 then break
    count := count + 1
  return count

/-- Exact integer cosine similarity scaled to `[-10000, +10000]` (zero floats). -/
def cosinePermille (a b : Array Int) : Int := Id.run do
  let mut dot : Int := 0
  let mut na : Nat := 0
  let mut nb : Nat := 0
  for i in [:embedDim] do
    let x := a[i]!
    let y := b[i]!
    dot := dot + x * y
    na := na + x.natAbs * x.natAbs
    nb := nb + y.natAbs * y.natAbs
  if na == 0 && nb == 0 then return 10000
  if na == 0 || nb == 0 then return 0
  let denom := Nat.sqrt (na * nb)
  if denom == 0 then return 0
  return (dot * 10000) / Int.ofNat denom

/-- Pack `(sig64, vec[0..63])` into 136 canonical big-endian bytes (8B sig + 64×Int16). -/
def packEmbed (sig : UInt64) (v : Array Int) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity 136
  for i in [:8] do
    out := out.push ((sig >>> ((7 - i) * 8).toUInt64) &&& 0xff).toUInt8
  for i in [:embedDim] do
    let raw := v[i]!
    let clamped := max (-32768) (min 32767 raw)
    let u : Nat := if clamped < 0 then (clamped + 65536).toNat else clamped.toNat
    out := out.push ((u >>> 8) &&& 0xff).toUInt8
    out := out.push (u &&& 0xff).toUInt8
  return out

def unpackEmbed? (bytes : ByteArray) : Option (UInt64 × Array Int) := Id.run do
  if bytes.size != 136 then return none
  let mut sig : UInt64 := 0
  for i in [:8] do
    sig := (sig <<< 8) ||| bytes[i]!.toNat.toUInt64
  let mut v := Array.emptyWithCapacity embedDim
  for i in [:embedDim] do
    let hi := bytes[8 + 2 * i]!.toNat
    let lo := bytes[9 + 2 * i]!.toNat
    let u := (hi <<< 8) ||| lo
    let n : Int := if u >= 32768 then Int.ofNat u - 65536 else Int.ofNat u
    v := v.push n
  return some (sig, v)

def sigHex (sig : UInt64) : String := Id.run do
  let mut bytes := ByteArray.emptyWithCapacity 8
  for i in [:8] do
    bytes := bytes.push ((sig >>> ((7 - i) * 8).toUInt64) &&& 0xff).toUInt8
  return Store.hex bytes

/-- Bottom-up zero-float structural embedding over a content-addressed DAG.
    Lazily reuses cached CIDs from both the in-memory memo and an external
    graph scope (`lookupCache`), never re-traversing shared subgraphs. -/
partial def embedNode [BEq N] [Hashable N]
    (s : Stdlib.Access m N σ) (empty : N)
    (lookupCache : N → m (Option (UInt64 × Array Int)))
    (onComputed : N → UInt64 → Array Int → m Unit)
    (maxDepth : Nat) (h : N) :
    StateT (Std.HashMap N (UInt64 × Array Int)) m (UInt64 × Array Int) := do
  if let some hit := (← get)[h]? then return hit
  if h == empty then
    let res := (sig64 zeroEmbedVec, zeroEmbedVec)
    modify (·.insert h res)
    return res
  if let some hit ← liftM (lookupCache h) then
    modify (·.insert h hit)
    return hit
  let mut acc := zeroEmbedVec
  let mut cur ← liftM (s.openRows h none)
  let mut count := 0
  while let some ((_,l,r),tail) ← liftM (s.next cur) do
    count := count + 1
    let vL ← if l == empty then pure (unitImpulse 0)
      else if maxDepth == 0 then pure (unitImpulse (2 + count % 30))
      else Prod.snd <$> embedNode s empty lookupCache onComputed (maxDepth - 1) l
    let vR ← if r == empty then pure (unitImpulse 1)
      else if maxDepth == 0 then pure (unitImpulse (32 + count % 30))
      else Prod.snd <$> embedNode s empty lookupCache onComputed (maxDepth - 1) r
    let contrib := bindRowEmbed vL vR
    for i in [:embedDim] do
      acc := acc.set! i (acc[i]! + contrib[i]!)
    cur := tail
  let vec := normalizeEmbed acc
  let sig := sig64 vec
  let res := (sig, vec)
  modify (·.insert h res)
  liftM (onComputed h sig vec)
  return res

/-- Rank candidate embeddings by exact integer cosine similarity, with
    optional Matryoshka Haar `minLcp` and `maxHamming` pre-filtering. -/
def rankNear (query : UInt64 × Array Int) (candidates : List (N × UInt64 × Array Int))
    (k : Nat) (minLcp : Nat := 0) (maxHamming : Nat := 64) :
    List (N × Int × Nat × Nat) :=
  let scored := candidates.filterMap fun (h, cSig, cVec) =>
    let lcp := lcp64 query.1 cSig
    let ham := hamming64 query.1 cSig
    if lcp < minLcp || ham > maxHamming then none
    else some (h, cosinePermille query.2 cVec, ham, lcp)
  let sorted := scored.toArray.qsort fun a b =>
    if a.2.1 != b.2.1 then a.2.1 > b.2.1
    else if a.2.2.1 != b.2.2.1 then a.2.2.1 < b.2.2.1
    else a.2.2.2 > b.2.2.2
  (sorted.toList).take k

private def witness (s : Stdlib.Access m N σ) (put : FNode → m N) (w : Trace N)
    (position : Nat → m N := fun i => put (fIndex i)) : m N := do
  let hits ← w.2.mapM fun h => do
    let path ← h.actPath.mapM fun step => do
      let (side,i) := match step with
        | .rowL i => (0,i)
        | .rowR i => (1,i)
        | .chainProj i => (2,i)
        | .chainHead i => (3,i)
      s.make [(← put (fIndex i), ← put (fIndex side))]
    record s put [← record s put path,h.env,h.slot,← position h.rowIdx]
  record s put [w.1,← record s put hits]

/-- Each byte is an eight-slot record, least significant bit first. -/
def byteRecord (s : Stdlib.Access m N σ) (put : FNode → m N) (raw : ByteArray) : m N := do
  let zero ← put fZero
  let one ← put fOne
  let positions ← (List.range 8).mapM fun i => put (fIndex i)
  let bytes ← raw.data.toList.mapM fun byte =>
    s.make (Store.byteRows positions zero one byte)
  record s put bytes

def symbol (s : Stdlib.Access m N σ) (put : FNode → m N) (name : String) : m N :=
  byteRecord s put name.toUTF8

/-- A grouped projection can delegate an unresolved key to another
    projection in its scope. Only functional columns can be opened this way.
    The scope maps names to modes, so recursive policies need no cyclic nodes. -/
private partial def grouped (s : Stdlib.Access m N σ)
    (family : List (N × N)) (plan output : N) (byPair : Bool)
    (send : Option (N → List (N × N) → Option (List N) → m Bool))
    (only : Option N) (policy : Option (N × N × N × N × N)) :
    m (Stdlib.Access.GroupResult N) := do
  let mut current := plan
  let mut fields := none
  let mut fallback := none
  if let some (env,mode,keys,otherwiseKey,rule) := policy then
    let opt := fun spec k => do
      match ← s.fibre spec k with
      | [] => return some none
      | [v] => return some (some v)
      | _ => return none
    let [spec] ← s.fibre env mode | return .missing [mode]
    let some f ← opt spec keys | return .missing [mode]
    let some fb ← opt spec otherwiseKey | return .missing [mode]
    let some p ← opt spec rule | return .missing [mode]
    fields := f
    fallback := fb
    if let some p := p then current := p
  let resolve := fun k (input : List (N × N)) => do
    let some (env,_,keys,otherwiseKey,rule) := policy | return none
    let targets ← match fields with
      | none => pure []
      | some fs => s.fibre fs k
    let [next] := if targets.isEmpty then fallback.toList else targets | return none
    let cols := family.map Prod.snd
    unless cols.length == cols.eraseDups.length && cols.all (fun c => (s.hit input c).length == 1) do
      return none
    let .built result ← grouped s input plan output byPair none none
      (some (env,next,keys,otherwiseKey,rule)) | return none
    return some [result]
  s.each (← s.projection current) family output byPair send resolve only

private abbrev Stack (N : Type) := List (Except (Nat × N) (List (N × N)))

private abbrev Run (m : Type → Type) (N : Type) := N → (N → m Bool) → m Bool

private def openFrame (N : Type) [MonadStateOf (Stack N) m] : m Unit :=
  modifyThe (Stack N) (.ok [] :: ·)

private def pushFrameRow [MonadStateOf (Stack N) m] (row : N × N) : m Unit :=
  modifyThe (Stack N) fun
    | .ok rows :: rest => .ok (row :: rows) :: rest
    | stack => stack

private def failFrame [MonadStateOf (Stack N) m] (tag : Nat) (v : N) : m Unit :=
  modifyThe (Stack N) fun stack => .error (tag,v) :: stack.drop 1

private def closeFrame (N : Type) [MonadStateOf (Stack N) m] : m (Option (Except (Nat × N) (List (N × N)))) := do
  let top :: rest ← getThe (Stack N) | return none
  set rest
  return some top

private def optFibre (s : Stdlib.Access m N σ) (fail : String → m Bool)
    (node key : N) (amb : String) : m (Option (Option N)) := do
  match ← s.fibre node key with
  | [] => return some none
  | [v] => return some (some v)
  | _ => discard (fail amb); return none

private def reqFibre (s : Stdlib.Access m N σ) (fail : String → m Bool)
    (node key : N) (err : String) : m (Option N) := do
  let [v] ← s.fibre node key | discard (fail err); return none
  return some v

private def emitEach (emit : N → m Bool) (vs : List N) : m Bool := do
  for v in vs do
    unless ← emit v do return false
  return true

/-- Follow a structural sequence of keys. The graph supplies the edge and
    payload fields and the projection that constructs a replacement payload.
    Reads seek down one spine. A write rebuilds just that spine. -/
private def focus (s : Stdlib.Access m N σ) (put : FNode → m N) (input config plan args : N)
    (output : Option N) (emit : Nat → N → m Bool) (fail : String → m Bool) : m Bool := do
  let key := fun i => put (fIndex i)
  let z ← key 0
  let some root ← reqFibre s fail args z "missing or ambiguous root" | return false
  let some path ← reqFibre s fail args (← key 1) "missing or ambiguous path" | return false
  let some edge ← reqFibre s fail config (← key 4) "missing edge field" | return false
  let some payloadOpt ← optFibre s fail config (← key 5) "ambiguous payload field" | return false
  let mut here := root
  let mut frames := []
  let mut index := z
  let mut cur ← s.openRows path none
  while let some (_,tail) ← s.next cur do
    let some step ← reqFibre s fail path index "expected a dense path" | return false
    let some linksOpt ← optFibre s fail here edge "ambiguous edges" | return false
    let children := linksOpt.getD z
    let some childOpt ← optFibre s fail children step "ambiguous child" | return false
    if childOpt.isNone then
      if output.isSome then return true
      if payloadOpt.isNone then return ← emit 1 input
    if output.isNone then frames := (children,step) :: (here,edge) :: frames
    here := childOpt.getD z
    index ← s.make [(z,index)]
    cur := tail
  if let some field := output then
    let some payload := payloadOpt | return ← emit 0 here
    if field != edge then
      return ← emitEach (emit 0) (← s.fibre here field)
    let mut stack := []
    repeat
      unless ← emitEach (emit 0) (← s.fibre here payload) do return false
      for children in ← s.fibre here edge do
        stack := (← s.openRows children none) :: stack
      repeat
        let cursor :: rest := stack | return true
        stack := rest
        if let some ((_,child,_),next) ← s.next cursor then
          stack := next :: rest
          here := child
          break
  let replace := fun h k (vs : List N) => do
    let kept := (← s.rows h).filter (fun p => p.2 != k)
    s.make (kept ++ vs.map (·,k))
  let (some rs,_) ← (← s.projection plan) (s.fibre input) [] | return ← emit 1 input
  if let some field := payloadOpt then
    let replacement ← if rs.isEmpty then pure [] else do pure [← s.make rs]
    here ← replace here field replacement
  else
    -- Whole-node edits are conditional, including edits of the root.
    unless s.hit rs z == [here] do return ← emit 1 input
    let [next] := s.hit rs (← key 1) | return ← emit 1 input
    here := next
  for (parent,k) in frames do
    here ← replace parent k (if payloadOpt.isSome && here == z then [] else [here])
  emit 0 here

-- A suspended row pairs a continuation with an application. The routing
-- program produces new suspended rows; it may suppress, fan out or redirect.
private partial def forward (s : Stdlib.Access m N σ) (run : Run m N)
    (fail : String → m Bool) (route zero port scope term payload : N)
    (next value origin : N) (send : N → N → m Bool) : m Bool := do
  if next == zero then return ← send value origin
  let input ← s.make [(next,scope),(port,term),(value,payload)]
  run (← s.make [(input,route)]) fun wait => do
    let some (tail,request) ← s.singleton? wait | return ← fail "invalid suspended application"
    run request fun result => do
      let proof ← s.make [(result,← s.make [(origin,wait)])]
      forward s run fail route zero port scope term payload tail result proof send

-- Stream a dependent bind. A second input supplies the preceding relation.
-- The plan defines routing, which proofs to reuse and how to report withdrawals.
private def bindStream [MonadStateOf (Stack N) m] (s : Stdlib.Access m N σ) (put : FNode → m N)
    (run : Run m N) (emit : Nat → N → m Bool) (fail : String → m Bool) (plan args : N) : m Bool := do
  let z ← put fZero
  let u ← put fOne
  let some route ← reqFibre s fail plan z "missing continuation program" | return false
  let some wait ← reqFibre s fail args z "missing suspended application" | return false
  let some (next,request) ← s.singleton? wait | return ← fail "invalid suspended application"
  let sym := symbol s put
  let scope ← sym "scope"
  let term ← sym "term"
  let push := forward s run fail route z (← sym "answer") scope term (← sym "payload") next
  let some priorOpt ← optFibre s fail args u "ambiguous prior relation" | return false
  let some prior := priorOpt | do
    if (← s.fibre args (← put (fIndex 2))).isEmpty then
      return ← run request fun proof => push proof proof fun v _ => emit 0 v
    let after ← sym "after"
    let witness ← sym "witness"
    return ← run request fun proof => push proof proof fun v w => do
      emit 0 (← s.make [(v,after),(w,witness)])
  let some reuse ← reqFibre s fail plan u "missing reuse program" | return false
  let some withdraw ← reqFibre s fail plan (← put (fIndex 2)) "missing withdrawal program" | return false
  let after ← sym "after"
  let witness ← sym "witness"
  let finish : m (List (N × N)) := do
    match ← closeFrame N with
    | some (.ok rs) => return rs
    | _ => return []
  openFrame N
  let more ← run request fun proof => do
    let .ok seen :: _ ← getThe (Stack N) | return ← fail "missing proof frame"
    if seen.any (·.2 == proof) then return true
    let lookup ← s.make [(prior,scope),(proof,term)]
    openFrame N
    let keep ← run (← s.make [(lookup,reuse)]) fun saved => do pushFrameRow (saved,proof); return true
    let saved ← finish
    unless keep do return false
    match saved with
    | [row] => pushFrameRow row
    | [] =>
      openFrame N
      let ok ← push proof proof fun v w => do
        pushFrameRow (v,w)
        emit 0 (← s.make [(v,after),(w,witness)])
      let outputs ← finish
      unless ok do return false
      pushFrameRow (← s.make outputs,proof)
    | _ => return ← fail "ambiguous proof reuse"
    return true
  let rows ← finish
  unless more do return false
  let current ← s.make rows
  if current != prior then
    let changes ← s.make [(prior,← sym "before"),(current,after)]
    unless ← run (← s.make [(changes,withdraw)]) (emit 0) do return false
  emit 0 (← s.make [(current,← sym "answers")])

private inductive RowMode where
  | direct
  | swap
  | witnessed


/-- An application pairs the argument with a callable graph. The graph
    binds a plan, an optional input projection and an optional output key. -/
private partial def dispatchCore [MonadStateOf (Stack N) m] (s : Stdlib.Access m N σ) (put : FNode → m N) (request : N)
    (emit : Nat → N → m Bool) (fail : String → m Bool)
    (external : Option (N → N → N → m (Option N)) := none)
    (valueOnly : Bool := false)
    (first : Option (N → N → m (Option (Option N))) := none) : m Bool := do
  let some (input,program) ← s.singleton? request | return ← fail "expected one application"
  let some (config,cap) ← s.singleton? program | return ← fail "expected a callable node"
  let key := fun i => put (fIndex i)
  let fieldOf := fun node (i : Nat) => do s.fibre node (← key i)
  let oneOf? := fun node (i : Nat) (amb : String) => do optFibre s fail node (← key i) amb
  let reqOf? := fun node (i : Nat) (err : String) => do reqFibre s fail node (← key i) err
  -- Compose ordinary callables, forwarding unanswered requests unchanged.
  for required in ← fieldOf config 7 do
    for (field,guard) in ← s.rows required do
      match ← s.fibre input field with
      | [] =>
        -- A guard refutes this alternative. A hole requests a witness.
        if guard == (← key 1) then return true
        return ← emit 3 field
      | [_] => pure ()
      | _ => return ← emit 1 input
  let some nextOpt ← oneOf? config 3 "ambiguous continuation" | return false
  let next := nextOpt.toList
  -- Only a tail application inherits first-answer demand. A continuation
  -- may reject an answer, and a collection may need every witness.
  let tail := fun arg fn => do
    if let some observe := first then
      match ← observe arg fn with
      | some (some v) => return ← emit 0 v
      | some none => return true
      | none => pure ()
    dispatchCore s put (← s.make [(arg,fn)]) emit fail external valueOnly first
  let answer := emit 0
  let emit := fun tag value => do
    if let [callee] := next then
      if tag == 0 then
        -- A continuation can capture a projection of its caller's input.
        let mut argument := value
        for layout in ← fieldOf config 8 do
          let (some captured,_) ← (← s.projection layout) (s.fibre input) [] | return true
          argument ← s.make (captured ++ (← s.rows argument))
        return ← tail argument callee
    if valueOnly && tag == 0 then
      let [v] ← fieldOf value 0 | return ← fail "expected a witness"
      return ← answer v
    emit tag value
  -- Core primitive 1: 5-rule kernel search (with optional grant-scope fallback)
  -- and contextual unique binding resolution.
  let evaluate := fun (plan args : N) (_ : Option N) => do
    let some env ← reqOf? args 0 "missing or ambiguous scope" | return false
    let some term ← reqOf? args 1 "missing or ambiguous term" | return false
    let some customOpt ← oneOf? args 2 "ambiguous evaluator" | return false
    let evaluator := customOpt.getD plan
    let mut scope := env
    for extra in ← fieldOf args 4 do scope ← s.make ((← s.rows scope) ++ (← s.rows extra))
    -- Only an empty local search may ask for grants. A stopped consumer
    -- must also stop the enclosing scan, even after earlier answers.
    let run := fun e (output : Trace N → m Bool) => s.search (β := Option Bool) put evaluator e term
      (fun w more => do
        unless ← output w do return some false
        return some ((← more ()).getD true))
      (fun _ => pure none) (fun msg => some <$> fail msg)
    if let some keepGoing ← run scope (fun w => do
      -- Only omit encoding an unobserved proof at the terminal consumer.
      if valueOnly && next.isEmpty then return ← answer w.1
      emit 0 (← witness s put w)) then return keepGoing
    let [grants] ← fieldOf args 3 | return true
    unless ← emit 1 request do return false
    return ← s.scan (← s.openRows grants none) (fun (_,graph,slot) next => do
      let result ← run graph fun w => do emit 2 (← record s put [slot,← witness s put w])
      if result == some false then return false
      next ()) (fun _ => pure true)
  let bindFrame := fun (_ args : N) (output : Option N) => do
    let some env ← reqOf? args 0 "missing context" | return false
    let some refs ← reqOf? args 1 "missing references" | return false
    let some bound ← s.bindings (← key 0) env refs | return true
    match output with
    | none => emit 0 bound
    | some k => emit 0 (← s.make [(bound,k)])
  -- Core primitive 2: single-relation row/fibre projection (direct image,
  -- converse swap/lookup, and lazy witnessed row observation).
  let projectRows := fun (mode : RowMode) (plan args : N) (output : Option N) => do
    match mode with
    | .direct =>
      -- A requested fibre can override the projection, which then supplies
      -- the default only when that key has no explicit entries.
      for lens in ← fieldOf config 4 do
        let some (source,selector) ← s.singleton? lens | return ← fail "expected a lookup"
        let [scope] ← s.fibre args source | return ← emit 1 input
        let fixed ← fieldOf config 5
        let [term] ← (if fixed.isEmpty then s.fibre args selector else pure fixed) | return ← emit 1 input
        let mut found := false
        let mut cur ← s.openRows scope (some term)
        while let some ((_,v,_),tail) ← s.next cur do
          found := true
          unless ← emit 0 v do return false
          cur := tail
        if found then return true
      let (some rs,_) ← (← s.projection plan) (s.fibre args) [] | return ← emit 1 args
      let some k := output | return ← emit 0 (← s.make rs)
      emitEach (emit 0) (s.hit rs k).eraseDups
    | .swap =>
      -- A converse lookup can stop at the first demanded answer, without
      -- constructing the inverse relation or opening either child.
      match output with
      | none => emit 0 (← s.make ((← s.rows args).map Prod.swap))
      | some k =>
        s.scan (← s.openRows args none) (fun (_,v,r) next => do
          if v == k then
            unless ← emit 0 r do return false
          next ()) (fun _ => pure true)
    | .witnessed =>
      let mut source := args
      if let some field := output then
        let some childOpt ← optFibre s fail args field "ambiguous relation" | return false
        let some child := childOpt | return true
        source := child
      let project ← s.projection plan
      let z ← key 0
      let u ← key 1
      let two ← key 2
      let boundary ← put scopeKey
      let single := !(← fieldOf config 11).isEmpty
      let mut cur ← s.openRows source none
      let mut pos := z
      let mut cache := []
      while let some ((i,v,k),tail) ← s.next cur do
        if single then
          if (← s.next tail).isSome then return true
        -- Construct the proof only when a guard or projection observes it.
        let column := fun col => do
          if col == two then
            let hit := rowHit [] source k i (← s.slot? z boundary k)
            return [← witness s put (v,[hit]) (fun _ => pure pos)]
          return s.hit [(k,z),(v,u)] col
        let (rows,loaded) ← project column cache
        cache := loaded
        if let some rs := rows then
          unless ← emit 0 (← s.make rs) do return false
        if single then return true
        pos ← s.make [(z,pos)]
        cur := tail
      return true
  let layout := fun spec => pageLayout? s key spec
  -- Core primitive 3: positional/paged sequence fold, chain walk, and spine focus.
  let scan := fun (plan args : N) (source : Option N) => do
    let z ← key 0
    let last ← key 1
    let out ← key 2
    let some constants ← reqOf? config 4 "missing scan constants" | return false
    let some finish ← reqOf? config 5 "missing final projection" | return false
    let fixed ← s.rows constants
    let step ← s.projection plan
    let mut seq := args
    let mut state := []
    if let some k := source then
      let [items] ← s.fibre args k | return ← emit 1 input
      seq := items
      state := (← s.rows args).filter (·.2 != k)
    let some specOpt ← oneOf? config 9 "ambiguous scan layout" | return false
    let mut pages := none
    if let some spec := specOpt then
      let some t ← layout spec | return ← fail "invalid scan layout"
      pages := some t
    -- An input relation can supply a column by looking up the current item.
    let mut joins := []
    for fields in ← fieldOf config 10 do
      for (field,column) in ← s.rows fields do
        let [table] := s.hit state field | return ← emit 1 input
        joins := (table,column) :: joins
    let positions ← fieldOf config 11
    let mut position := z
    let streaming := pages.isSome
    let mut values := (s.hit state out).reverse
    if streaming then
      unless ← emitEach (emit 0) values.reverse do return false
    let mut cache := []
    let mut pending := [(seq,none)]
    repeat
      let mut leaf := seq
      if let some t := pages then
        let some (h,rest) ← t.next? s key pending | return ← emit 1 input
        leaf := h
        pending := rest
      else pending := []
      let mut pos := z
      let mut count := 0
      let mut cur ← s.next (← s.openRows leaf none)
      while let some (_,tail) := cur do
        let [x] ← s.fibre leaf pos | return ← emit 1 input
        cur ← s.next tail
        let mut cols := (x,z) :: ((if cur.isNone && pending.isEmpty then last else z),last) :: state ++ fixed
        for column in positions do cols := (position,column) :: cols
        for (table,column) in joins do
          for value in ← s.fibre table x do cols := (value,column) :: cols
        let (some next,loaded) ← step (pure ∘ s.hit cols) cache | return ← emit 1 input
        cache := loaded
        state := next
        match (s.hit state out).eraseDups with
        | [] => pure ()
        | [v] =>
          if streaming then
            unless ← emit 0 v do return false
          else values := v :: values
        | _ => return ← emit 1 input
        count := count + 1
        let colsPosition := pos
        pos ← s.make [(z,pos)]
        unless positions.isEmpty do
          position ← if position == colsPosition then pure pos else s.make [(z,position)]
      if let some t := pages then
        if leaf != seq && (count == 0 || count > t.width || (!pending.isEmpty && count != t.width)) then
          return ← emit 1 input
      if pending.isEmpty then break
    let (some final,_) ← (← s.projection finish) (pure ∘ s.hit (state ++ fixed)) cache | return true
    match (s.hit final out).eraseDups with
    | [] => pure ()
    | [v] =>
      if streaming then return ← emit 0 v
      values := v :: values
    | _ => return ← emit 1 input
    if streaming then return true
    let result ← record s put values.reverse
    let some resKeyOpt ← oneOf? config 6 "ambiguous result field" | return false
    match resKeyOpt with
    | none => emit 0 result
    | some k => emit 0 (← s.make ((result,k) :: final.filter (·.2 != out)))
  let walk := fun (plan args : N) (output : Option N) => do
    let some tip ← reqOf? args 0 "missing or ambiguous origin" | return false
    let some base ← reqOf? args 1 "missing or ambiguous target" | return false
    let result ← s.walk (← s.projection plan) tip base (output.map (·,emit 0))
    if output.isSome then
      let some more := result | return ← fail "Disconnected context history"
      return more
    emit 0 (← put (if result.isSome then fOne else fZero))
  -- Core primitive 4: grouped relational algebra (streaming, materialized, pair-grouped).
  let each := fun (collect byPair : Bool) (plan args : N) (output : Option N) => do
    let some k := output | return ← fail "missing output key"
    let mut family ← s.rows args
    let mut only := none
    let mut policy := none
    -- A streaming program may project the groups for which its guards
    -- found no match. It can also select a relation and restrict its keys.
    let mut unmatched := none
    if !collect then
      if let [projection] ← fieldOf config 6 then
        unmatched := some (← s.projection projection)
      if let [field] ← fieldOf config 5 then
        let mut sources := []
        for (source,col) in family do
          let some childOpt ← optFibre s fail source field "ambiguous relation" | return false
          if let some child := childOpt then sources := (child,col) :: sources
        family := sources
      if let [selector] ← fieldOf config 4 then
        let some keysOpt ← optFibre s fail input selector "ambiguous selection" | return false
        only := keysOpt
    else if let [spec] ← fieldOf config 4 then
      let some selector ← reqOf? spec 0 "missing scope selector" | return false
      let some mode ← reqOf? spec 1 "missing initial mode" | return false
      let some fields ← reqOf? spec 2 "missing field selector" | return false
      let some fallback ← reqOf? spec 3 "missing default selector" | return false
      let some rule ← reqOf? spec 4 "missing rule selector" | return false
      let env ← fieldOf spec 5
      let [scope] ← (if env.isEmpty then s.fibre input selector else pure env)
        | return ← fail "missing or ambiguous policy"
      policy := some (scope,mode,fields,fallback,rule)
    let push := fun keyFound group (vs : Option (List N)) => do
      if let some project := unmatched then
        if vs.isSome then return true
        let cols := (keyFound,k) :: group
        let (some rs,_) ← project (pure ∘ s.hit cols) [] | return true
        return ← emit 0 (← s.make rs)
      match vs with
      | none => emit 1 keyFound
      | some values => emit 0 (← record s put [keyFound,← record s put values])
    match ← grouped s family plan k byPair (if collect then none else some push) only policy with
    | .streamed more => return more
    | .built result => emit 0 result
    | .missing keys => do emit 1 (← record s put keys)
  -- Core primitive 5: higher-order application, collection, and dependent bind streaming.
  let subRun : Run m N := fun req send =>
    dispatchCore s put req (fun tag v => do
      if tag == 0 then return ← send v
      discard <| emit tag v
      return false) fail external
  let collect := fun (plan args : N) (literal : Option N) => do
    if let some h := literal then return ← emit 0 h
    let eachAnswer := fun fn (yield : N → m Bool) => do
      dispatchCore s put (← s.make [(args,fn)]) (fun tag v => do
        if tag == 0 then return ← yield v
        failFrame tag v
        return false) fail external
    openFrame N
    -- Indexed collection preserves order and repeated answers.
    let specs ← fieldOf config 9
    if !specs.isEmpty then
      discard <| eachAnswer plan fun v => do pushFrameRow (v,plan); return true
    else
      let mut cur ← s.openRows plan none
      while let some ((_,left,right),tail) ← s.next cur do
        let more ← eachAnswer right fun k =>
          eachAnswer left fun v => do
            pushFrameRow (v,k)
            return true
        unless more do break
        cur := tail
    let some result ← closeFrame N | return ← fail "missing collection"
    match result with
    | .error (tag,v) => emit tag v
    | .ok rows =>
      if specs.isEmpty then return ← emit 0 (← s.make rows)
      let [spec] := specs | return ← fail "ambiguous collection layout"
      let some t ← layout spec | return ← fail "invalid collection layout"
      emit 0 (← t.pack s.make key (fun xs => record s put xs.toList) (rows.reverse.map Prod.fst).toArray)
  -- Capability ABI table (kept address-compatible with stdlib.rows),
  -- dispatching onto the five orthogonal primitives above.
  let handlers : Bindings (N → N → Option N → m Bool) := [
    -- 1. Kernel 5-rule search & unique contextual binding
    (scopeKey,evaluate),
    (scopeNode (scopeNode (scopeNode fOne)),bindFrame),
    -- 2. Single-relation row/fibre projection (direct image, converse, witnessed observe)
    (fZero,projectRows .direct),
    (scopeNode fZero,projectRows .swap),
    (scopeNode (scopeNode fZero),projectRows .witnessed),
    -- 3. Positional/paged sequence fold, chain walk, and spine focus
    (scopeNode (scopeNode scopeKey),scan),
    (scopeNode scopeKey,walk),
    (scopeNode (scopeNode (scopeNode fZero)),fun p a o => focus s put input config p a o emit fail),
    -- 4. Grouped relational algebra
    (fOne,each false false),
    (scopeNode fOne,each true false),
    (scopeNode (scopeNode fOne),each true true),
    -- 5. Higher-order application, collection, and dependent continuation streaming
    (scopeNode (scopeNode (scopeNode (scopeNode fZero))),fun _ args _ => do
      if next.isEmpty && first.isSome then
        let some (arg,fn) ← s.singleton? args | return ← fail "expected one application"
        return ← tail arg fn
      dispatchCore s put args emit fail external),
    (scopeNode (scopeNode (scopeNode scopeKey)),collect),
    (scopeNode (scopeNode (scopeNode (scopeNode fOne))),fun p a _ =>
      bindStream s put subRun emit fail p a)]
  let [plan] ← fieldOf config 0 | return ← fail "missing or ambiguous plan"
  let mut args := input
  let some layoutOpt ← oneOf? config 1 "ambiguous input layout" | return false
  if let some layout := layoutOpt then
    let (some rows,_) ← (← s.projection layout) (s.fibre input) [] | return ← emit 1 input
    args ← s.make rows
  let some output ← oneOf? config 2 "ambiguous output key" | return false
  for (node,handler) in handlers do
    if cap == (← put node) then return ← handler plan args output
  if let some invoke := external then
    let some result ← invoke cap config args | return true
    return ← emit 0 result
  fail "no handler in scope for capability"

private def dispatch (s : Stdlib.Access m N σ) (put : FNode → m N) (request : N)
    (emit : Nat → N → m Bool) (fail : String → m Bool)
    (external : Option (N → N → N → m (Option N)))
    (valueOnly : Bool := false)
    (first : Option (N → N → m (Option (Option N))) := none) : m Bool := do
  -- Structural keys and capability nodes are constant within this invocation.
  -- Reuse their handles across continuations, never across store boundaries.
  let access : Stdlib.Access (StateT (Stack N) (StateT (List (FNode × N)) m)) N σ :=
    { openRows := fun h k => liftM (s.openRows h k), next := fun c => liftM (s.next c),
      make := fun rows => liftM (s.make rows), hit := s.hit }
  let constant := fun (n : FNode) => do
    if let some h := (← getThe (List (FNode × N))).lookup n then return h
    let h ← liftM (put n)
    modifyThe (List (FNode × N)) ((n,h) :: ·)
    return h
  let run := dispatchCore access constant request
    (fun i v => liftM (emit i v)) (fun msg => liftM (fail msg))
    (external.map fun f a b c => liftM (f a b c)) valueOnly
    (first.map fun f a b => liftM (f a b))
  return (← run [] []).1.1

/-- Encode events only for consumers of the raw transport protocol. -/
def serve (s : Stdlib.Access m N σ) (put : FNode → m N) (request : N)
    (send : N → m Bool) (fail : String → m Bool)
    (external : Option (N → N → N → m (Option N)) := none) (valueOnly : Bool := false) : m Bool :=
  dispatch s put request (fun i v => do send (← s.make [(v,← put (fIndex i))])) fail external valueOnly

/-- A group command is a graph of two programs with separate capability scopes.
    Only the returned edit is eligible for conditional publication. -/
def groupStep (s : Stdlib.Access m N σ) (put : FNode → m N)
    (command term scope author input : N) (send : N → m Bool) (fail : String → m Bool)
    (handler : N → N → N → m (Option N)) : m Bool := do
  let key := symbol s put
  let field := fun name => do s.fibre command (← key name)
  let run := fun fn grants arg emit => do
    let frame ← s.make [(term,← key "term"),(scope,← key "scope"),(author,← key "author"),(arg,← key "input")]
    dispatch s put (← s.make [(frame,fn)]) emit fail (some fun cap cfg args => do
      if (← s.fibre grants cap).isEmpty then
        discard (fail "missing group capability grant")
        return none
      handler cap cfg args)
  let [apply] ← field "apply" | return ← fail "invalid group command"
  let [allowed] ← field "applying" | return ← fail "missing application grants"
  let result := fun tag value => if tag == 0 then send value else fail "unresolved group application"
  let finish := fun value => run apply allowed value result
  match ← field "prepare" with
  | [] => finish input
  | [plan] =>
    let [grants] ← field "preparing" | return ← fail "missing preparation grants"
    run plan grants input fun tag value =>
      if tag == 0 then finish value else fail "unresolved group preparation"
  | _ => fail "ambiguous group preparation"

def resolve (s : Stdlib.Access IO N σ) (put : FNode → IO N) (scope : N) (name : String) : IO N := do
  let [program] ← s.fibre scope (← symbol s put name)
    | throw (IO.userError s!"missing or ambiguous alias {name}")
  return program

def invoke (s : Stdlib.Access IO N σ) (put : FNode → IO N) (request : N)
    (onResult : N → IO Bool)
    (external : Option (N → N → N → IO (Option N)) := none)
    (onMissing : Option (N → IO Unit) := none) : IO Bool := do
  dispatch s put request (fun tag answer =>
    if tag == 0 then onResult answer
    else if tag == 3 then do
      let some report := onMissing | throw (IO.userError "unresolved graph request")
      report answer
      return false
    else throw (IO.userError "unresolved graph request"))
    (fun msg => throw (IO.userError msg)) external

/-- Deliver one answer at a time. False means the consumer stopped early. -/
def query (s : Stdlib.Access IO N σ) (put : FNode → IO N) (scope : N) (name : String)
    (input : N) (onResult : N → IO Bool)
    (external : Option (N → N → N → IO (Option N)) := none)
    (onMissing : Option (N → IO Unit) := none) : IO Bool := do
  let program ← resolve s put scope name
  let request ← s.make [(input,program)]
  invoke s put request onResult external onMissing

/-- Supply a compare-exchange on a single head to the library's publication
    program. A stale predecessor produces no version. -/
def publishVersion (s : Stdlib.Access IO N σ) (put : FNode → IO N) (lib input : N)
    (publish : Option N → N → IO Bool) : IO (Option N) := do
  let scope ← resolve s put lib "reference"
  let cas ← resolve s put scope "compareExchange"
  let handler := fun (cap _ version : N) => do
    unless cap == cas do throw (IO.userError "no handler in scope for capability")
    let previous ← IO.mkRef none
    discard <| query s put scope "previous" version fun v => do
      if (← previous.get).isSome then throw (IO.userError "ambiguous previous version")
      previous.set (some v)
      return true
    if ← publish (← previous.get) version then return some version
    return none
  let result ← IO.mkRef none
  discard <| query s put scope "publish" input (fun v => do result.set (some v); return false) (some handler)
  result.get

/-- Suspension protocol carries only opaque handles and shallow row pairs.
    No graph is recursively serialized across the reactor boundary. -/
private inductive Reply where
  | finish (status : String)
  | memo (step : BaseIO Store.Alphabet) (resume : Store.Alphabet → Reply)
  | later (resume : Unit → Reply)
  | ask (request : String) (resume : String → Reply) (constant : Bool := false)

private def Host (α : Type) := (α → Reply) → Reply

private instance : Monad Host where
  pure x k := .later (fun _ => k x)
  bind x f k := .later (fun _ => x (fun v => f v k))

private def failed {α : Type} (msg : String) : Host α :=
  fun _ => .finish ("error " ++ msg)

private def ask (msg : String) : Host String := fun k => .ask msg k

private def makeRows (rows : List (String × String)) (constant := false) : Host String :=
  fun k => .ask (String.intercalate " " ((if constant then "constant" else "make") :: rows.flatMap (fun (a,b) => [a,b]))) k constant

private def remote : Stdlib.Access Host String String where
  -- Opening is lazy. The first demand returns a row and its continuation.
  openRows h key := pure ("open " ++ h ++ (key.map (" " ++ ·)).getD "")
  next cur := do
    if cur.isEmpty then return none
    let row ← ask cur
    if row == "-" then return none
    let [tail,i,l,r] := row.splitOn " " | return ← failed "expected a row"
    let some idx := i.toNat? | return ← failed "expected a row position"
    return some ((idx,l,r),if tail == "-" then "" else "next " ++ tail)
  make rows := makeRows rows
  hit := Stdlib.Access.lookup

private partial def intern (n : FNode) : Host String := do
  makeRows (← (fRows n).mapM fun (l,r) => do return (← intern l, ← intern r)) true

open Store (hex)
private def bytesOf (text : String) : Host ByteArray := do
  let some b := Store.bytesOf? text | return ← failed "invalid byte frame"
  return b

private def digest (bytes : ByteArray) : Host ByteArray := do
  let result ← bytesOf (← ask ("sha256 " ++ hex bytes))
  unless result.size == 32 do return ← failed "invalid digest"
  return result

private def letters := Store.dictionary digest (fun action k => .memo action k)

private def storage (request : String) (send : String → Host Bool) : Host Unit := do
  let address := fun arg => Store.resolveCid arg (fun v _ => failed (Store.missingVersion v)) failed
  let sizeOfField := fun (arg : String) => do
    let some n := arg.toNat? | return ← failed "invalid size"
    return n
  let sql := fun q => do discard (send (← ask ("sql " ++ q)))
  let (owner,parts) ← match request.splitOn " " with
    | "account" :: account :: rest => do pure ((← address account) + 1, rest)
    | rest => pure (0,rest)
  let index := fun i => intern (fIndex i)
  let ordered := fun (rows : List (String × String)) => do
    let mut items := #[]
    let zero ← index 0
    let mut pos := zero
    for _ in rows do
      let [v] := remote.hit rows pos | return ← failed "missing or duplicate position"
      items := items.push v
      pos ← remote.make [(zero,pos)]
    return items
  let decodePaged := fun {β} (h : String) (spec : List String)
      (orderedFn : List (String × String) → Host (Array β))
      (decode : ByteArray → Array β → Host ByteArray) => do
    let bytes ← match spec with
      | [] => do decode ByteArray.empty (← orderedFn (← remote.rows h))
      | [layout] => do
        let some t ← pageLayout? remote index layout | return ← failed "invalid page layout"
        t.foldPages remote index orderedFn failed h ByteArray.empty decode
      | _ => failed "invalid byte request"
    discard (send (hex bytes))
  match parts with
  | ["number",kind,h,rhs] =>
    unless kind == "nat" || kind == "int" do failed "invalid numeric type"
    let some n ← integer? (fun v => do ordered (← remote.rows v)) (← index 0) (← index 1) h (kind == "int")
      | failed "invalid bit record"
    if rhs == "value" then discard (send (toString n))
    else
      let some k := rhs.toInt? | failed "expected an integer"
      discard (send (if n < k then "-1" else if n == k then "0" else "1"))
  | ["bytes",data] => discard (send (← byteRecord remote intern (← bytesOf data)))
  | "structuralBytes" :: h :: spec =>
    let zero ← index 0
    let one ← index 1
    decodePaged h spec ordered fun out items => do
      let mut bytes := out
      for item in items do
        let bits ← ordered (← remote.rows item)
        unless bits.size == 8 do failed "expected eight bits"
        let mut byte := 0
        for bit in bits.reverse do
          unless bit == zero || bit == one do failed "expected a bit"
          byte := 2*byte + if bit == one then 1 else 0
        bytes := bytes.push byte
      return bytes
  | "octets" :: h :: spec =>
    let positions := fun (rows : List (String × String)) => do
      let pairs ← rows.mapM fun (v,k) => do return (← address v,← address k)
      let some items := (← letters (max 8 pairs.length)).ordered? pairs | return ← failed "invalid byte positions"
      return items
    decodePaged h spec positions fun out items => do
      let dict ← letters 8
      let some bytes := dict.octets? items | return ← failed "expected a byte record"
      return out ++ bytes
  | ["pgInit"] => sql Store.Postgres.init
  | ["pgSize",h] => sql (Store.Postgres.size (← address h) owner)
  | ["pgRead",h,i] => sql (Store.Postgres.read (← address h) (← sizeOfField i) owner)
  | ["pgHead",k] => sql (Store.Postgres.head (← address k) owner)
  | ["pgPublish",k,prior,h] =>
    let key ← address k
    let next ← address h
    let old ← if prior == "-" then pure none else some <$> Store.encodeHead digest key (← address prior)
    sql (Store.Postgres.publish key old next (← Store.encodeHead digest key next) owner)
  | "block" :: words | "pgPut" :: words =>
    let mut rows := []
    let mut rest := words
    while let v :: k :: tail := rest do
      rows := (← address v,← address k) :: rows
      rest := tail
    unless rest.isEmpty do return ← failed "invalid pair"
    let pairs := Store.canonicalPairs rows
    let (h,bytes) ← Store.treeOfPairs digest pairs letters
    if parts.head? == some "pgPut" then
      let query := Store.Postgres.put h bytes rows owner
      let mut result ← ask ("sql " ++ query)
      if result == "check" then result ← ask ("sql " ++ query)
      if result != "ok" then return ← failed "unknown child or damaged node"
      discard (send (Store.cid h))
    else
      -- The caller still holds the input handles. Return their canonical
      -- positions from the very array that was hashed, including deduplication.
      let mut positions : Std.HashMap (Nat × Nat) Nat := ∅
      for pair in rows.reverse, i in [:rows.length] do positions := positions.insert pair.swap i
      let order ← pairs.toList.mapM fun p => do
        let some i := positions[p]? | return ← failed "missing canonical row"
        return toString i
      discard (send (String.intercalate " " (Store.cid h :: hex bytes :: order)))
  | ["locate",h,size] =>
    let read := fun (i : Nat) => do bytesOf (← ask s!"read {i}")
    let some (start,count) ← Store.locate digest read ((← sizeOfField size)/128) (← address h)
        (failed "damaged pack") | return ← failed "unknown node"
    discard (send s!"{start} {count}")
  | ["range",h,size,lo,hi] =>
    let root ← address h
    let some n := size.toNat? | return ← failed "invalid size"
    let some lower := lo.toNat? | return ← failed "invalid bound"
    let some upper := hi.toNat? | return ← failed "invalid bound"
    unless n % 128 == 0 do return ← failed "damaged node"
    let read := fun (i : Nat) => do bytesOf (← ask s!"read {i}")
    let empty ← Store.emptyHash digest
    let mut todo := [Store.Task.subtree 0 (n/128) root]
    while let some ((i,v,k),tail) ← Store.advance digest read (failed "damaged node") empty lower upper todo letters do
      unless ← send s!"{i} {Store.cid v} {Store.cid k}" do break
      todo := tail
  | ["encodeHead",k,h] =>
    discard (send (hex (← Store.encodeHead digest (← address k) (← address h))))
  | ["decodeHead",k,data] =>
    let some h ← Store.decodeHead digest (← address k) (← bytesOf data) | return ← failed "damaged root or wrong reference namespace"
    discard (send (Store.cid h))
  | "embed" :: h :: rest =>
    let maxDepth ← match rest.head? with
      | none => pure 32
      | some d => sizeOfField d
    let cacheScope := rest.drop 1 |>.head?
    let empty ← intern fZero
    let decodeCached := fun (node : String) => do
      let some scope := cacheScope | return none
      let vals ← remote.fibre scope node
      let [packed] := vals | return none
      let rows ← remote.rows packed
      let pairs ← rows.mapM fun (v,k) => do return (← address v,← address k)
      let some items := (← letters (max 8 pairs.length)).ordered? pairs | return none
      let some bytes := (← letters 8).octets? items | return none
      return unpackEmbed? bytes
    let computed := fun (node : String) (sig : UInt64) (vec : Array Int) => do
      discard (send s!"cache {node} {hex (packEmbed sig vec)}")
    let ((sig, vec), _) ← (embedNode remote empty decodeCached computed maxDepth h).run ∅
    discard (send s!"embed {sigHex sig} {hex (packEmbed sig vec)}")
  | ["embedScore",hexA,hexB] =>
    let some a := unpackEmbed? (← bytesOf hexA) | return ← failed "invalid embedding A"
    let some b := unpackEmbed? (← bytesOf hexB) | return ← failed "invalid embedding B"
    discard (send s!"{cosinePermille a.2 b.2} {hamming64 a.1 b.1} {lcp64 a.1 b.1}")
  | _ => failed "invalid storage request"

private def start (request : String) : Host Unit := do
  let send := fun h => do return (← ask ("result " ++ h)) == "+"
  if request.startsWith "store " then
    storage (request.drop 6).toString send
  else if request == "dataVersion" then discard (send Store.dataVersion)
  else if request == "stdlib" then
    let some root ← installStdlib remote.make | return ← failed "invalid stdlib"
    discard (send root)
  else if request.startsWith "symbol " then
    discard (send (← symbol remote intern (request.drop 7).toString))
  else
    let invoke := fun cap config args => do
      let result ← ask s!"invoke {cap} {config} {args}"
      return if result == "-" then none else some result
    if request.startsWith "group " then
      let [_,command,term,scope,author,input] := request.splitOn " "
        | return ← failed "expected group command, term, scope, author and input"
      discard (groupStep remote intern command term scope author input send failed invoke)
      return
    if request.startsWith "first " then
      let observe := fun arg fn => do
        match ← ask s!"derive {arg} {fn}" with
        | "?" => return none
        | "-" => return some none
        | v => return some (some v)
      discard <| dispatch remote intern (request.drop 6).toString (fun i v => do
        discard (send (← remote.make [(v,← intern (fIndex i))]))
        return false) failed (some invoke) false (some observe)
      return
    let valueOnly := request.startsWith "value "
    let id := if valueOnly then (request.drop 6).toString else request
    discard (serve remote intern id send failed (some invoke) valueOnly)

private abbrev Constants := Std.HashMap String String
private initialize pending : IO.Ref (Std.TreeMap String (String → Reply × Constants)) ← IO.mkRef ∅

@[export graphlang_eval]
def eval (input : String) : IO String := do
  let token := (input.takeWhile (· != ' ')).toString
  let data := (input.drop (token.length+1)).toString
  let saved := (← pending.get).get? token
  pending.modify (·.erase token)
  if data.isEmpty then return "done"
  let (initial, constants) := match saved with
    | some resume => resume data
    | none => (start data (fun _ => .finish "done"), ∅)
  let mut current := initial
  repeat
    match current with
    | .memo action resume => current := resume (← action)
    | .later resume => current := resume ()
    | .finish status => return status
    | .ask request resume constant =>
      -- Repeated subterms of structural constants never cross the bridge twice.
      -- Data rows and capability replies are streamed without retaining them.
      if constant then
        if let some h := constants[request]? then
          current := resume h
          continue
      pending.modify (·.insert token fun h =>
        (resume h, if constant then constants.insert request h else constants))
      return request

end Graphlang.Wasm
