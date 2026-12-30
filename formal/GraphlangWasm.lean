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

/-- One typed value, with children left as store handles. -/
inductive ValueView (N : Type) where
  | str (text : String)
  | int (number : Int)
  | seq (items : Array N)
  | ctor (name : String) (fields : Array (String × N))

  deriving Inhabited

def encodeValue (put : List (N × N) → m N) (index : Nat → m N)
    (items paged : Array N → m N) (symbol text : String → m N)
    (list int named : N) (invalid : String → m N) (value : ValueView N) : m N := do
  match value with
  | .str s => text s
  | .seq xs => put [(list, ← paged xs)]
  | .int n =>
    let neg := n < 0
    let mag := if neg then n.natAbs - 1 else n.natAbs
    let z ← index 0
    let u ← index 1
    let bits := (Array.range (if mag == 0 then 0 else mag.log2+1)).map fun i =>
      if mag.testBit i != decide neg then u else z
    put [(int, ← items #[← items bits, if neg then u else z])]
  | .ctor name fields =>
    let mut rows := []
    let mut seen : Std.HashSet String := ∅
    for (key,v) in fields do
      if seen.contains key then return ← invalid "duplicate argument"
      seen := seen.insert key
      rows := (v, ← symbol key) :: rows
    put [(← put [(named, ← symbol name)], ← put rows)]

def decodeValue [Inhabited N] (s : Stdlib.Access m N σ) (index : Nat → m N)
    (str list int named : N) (layout : PageLayout N)
    (ordered : List (N × N) → m (Array N)) (text : N → Bool → m String)
    (fail : {α : Type} → String → m α) (h : N) : m (ValueView N) := do
  let some (kind,v) ← s.singleton? h | fail "expected one typed row"
  if kind == str then return .str (← text v true)
  if kind == list then
    return .seq (← layout.foldPages s index ordered fail v #[] fun out items => pure (out ++ items))
  if kind == int then
    let some n ← integer? (fun h => do ordered (← s.rows h)) (← index 0) (← index 1) v true
      | fail "invalid integer"
    return .int n
  let some (family,name) ← s.singleton? kind | fail "unknown constructor"
  unless family == named do fail "unknown constructor"
  let mut args := #[]
  for (arg,key) in ← s.rows v do args := args.push (← text key false,arg)
  args := args.qsort fun a b => a.1 < b.1
  for i in [1:args.size] do
    if args[i-1]!.1 == args[i]!.1 then fail "duplicate argument"
  return .ctor (← text name false) args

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

/-- Share the position chain and repeated values of the eight-bit records. -/
def byteRecord (s : Stdlib.Access m N σ) (put : FNode → m N) (raw : ByteArray) : m N := do
  let z ← put fZero
  if raw.isEmpty then return z
  let _ : Inhabited N := ⟨z⟩
  let mut keys := #[z]
  for _ in [1:max 8 raw.size] do keys := keys.push (← s.make [(z,keys.back!)])
  let positions := (keys.extract 0 8).toList
  let mut codes := Array.replicate 256 z
  let mut rows := []
  for b in raw.data, i in [:raw.size] do
    if codes[b.toNat]! == z then
      let v ← s.make (Store.byteRows positions z keys[1]! b)
      codes := codes.set! b.toNat v
    rows := (codes[b.toNat]!,keys[i]!) :: rows
  s.make rows.reverse

def symbol (s : Stdlib.Access m N σ) (put : FNode → m N) (name : String) : m N :=
  byteRecord s put name.toUTF8

/-- Compute the transitive forbidden-node closure for a list of confinement
    scopes. Results depend only on the immutable scope CIDs and can be cached. -/
def forbiddenSet [BEq N] [Hashable N] (s : Stdlib.Access m N σ)
    (key operation one : N) (atom : N → Bool) (scopes : List N) : m (Option (Std.HashSet N)) := do
  let permits := fun mode => do
    let counts ← s.fibre mode operation
    return counts.isEmpty || counts.contains one
  let mut forbidden : Std.HashSet N := ∅
  let mut pending := []
  for scope in scopes do
    for (left,original) in ← s.rows scope do
      let modes ← s.fibre left key
      if modes.isEmpty then return none
      for mode in modes do
        unless ← permits mode do
          pending := left :: original :: pending
          break
  while let h :: rest := pending do
    pending := rest
    if forbidden.contains h then continue
    forbidden := forbidden.insert h
    for (v,k) in ← s.rows h do
      if k != key && !atom v then pending := v :: pending
  return some forbidden

/-- Verify a candidate root against a precomputed `forbidden` closure and any
    inline modality rows reachable from `root`. -/
def transferableWithForbidden [BEq N] [Hashable N] (s : Stdlib.Access m N σ)
    (key operation one : N) (forbidden : Std.HashSet N) (root : N) : m Bool := do
  let permits := fun mode => do
    let counts ← s.fibre mode operation
    return counts.isEmpty || counts.contains one
  -- A public envelope cannot carry a confined node on either side.
  let mut seen : Std.HashSet N := ∅
  let mut todo := [root]
  while let h :: rest := todo do
    todo := rest
    if forbidden.contains h then return false
    if seen.contains h then continue
    seen := seen.insert h
    for (v,k) in ← s.rows h do
      if k == key then
        unless ← permits v do return false
      todo := v :: k :: todo
  return true

/-- A declaration is an ordinary row on the left node. A scope retains
    (annotated node, original identity) pairs so detached projections and
    aliases still see their parents. Inherit along value edges only.
    The shared byte alphabet and its two bits are representation, not data
    children. Explicit restrictions on these nodes still apply. -/
def transferable [BEq N] [Hashable N] (s : Stdlib.Access m N σ)
    (key operation one : N) (atom : N → Bool) (scopes : List N) (root : N) : m Bool := do
  let some forbidden ← forbiddenSet s key operation one atom scopes | return false
  transferableWithForbidden s key operation one forbidden root

def encodingAtom (dict : Store.Alphabet) (h : Nat) : Bool :=
  h == dict.keys[0]!.1 || h == dict.keys[1]!.1 || dict.codes.contains h

-- URL form components are UTF-8 octets. Split delimiters before unescaping,
-- and retain each occurrence under its own structural position.
private def formComponent (text : String) : Option String := do
  let data := text.toUTF8
  let mut out := ByteArray.empty
  let mut i := 0
  while i < data.size do
    let b := data[i]!
    i := i+1
    if b == 37 then
      if i+2 > data.size then return ← none
      let some digits := String.fromUTF8? (data.extract i (i+2)) | return ← none
      let some byte := Store.bytesOf? digits.toLower | return ← none
      unless byte.size == 1 do return ← none
      out := out.push byte[0]!
      i := i+2
    else out := out.push (if b == 43 then 32 else b)
  String.fromUTF8? out

def formFields (s : Stdlib.Access m N σ) (put : FNode → m N) (raw : ByteArray) :
    m (Option N) := do
  let some source := String.fromUTF8? raw | return none
  let mut groups : Std.TreeMap String (Array String) := ∅
  for part in source.splitOn "&" do
    if part.isEmpty then continue
    let name :: rest := part.splitOn "=" | return none
    let some key := formComponent name | return none
    let some value := formComponent (String.intercalate "=" rest) | return none
    groups := groups.insert key ((groups.getD key #[]).push value)
  let mut rows := []
  for (name,values) in groups do
    let items ← values.toList.mapM (symbol s put)
    rows := (← record s put items,← symbol s put name) :: rows
  return some (← s.make rows)

/-- Check whether any policy mode reachable from `start` specifies a merge rule
    distinct from `current`. When true, parent short-circuiting must not bypass
    the child policy (e.g. `serverOnly: {rule: local}` must still protect an
    unchanged server scope against an incoming client overwrite or deletion). -/
private partial def hasCustomRule (s : Stdlib.Access m N σ)
    (env keys otherwiseKey rule current start : N) : m Bool := do
  let mut todo := [start]
  let mut seen : List N := []
  while let mode :: rest := todo do
    todo := rest
    if seen.contains mode then continue
    seen := mode :: seen
    let [spec] ← s.fibre env mode | return true
    match ← s.fibre spec rule with
    | [] => pure ()
    | [r] => if r != current then return true
    | _ => return true
    match ← s.fibre spec keys with
    | [] => pure ()
    | [fs] =>
      for (next, _) in ← s.rows fs do
        if !seen.contains next then todo := next :: todo
    | _ => return true
    match ← s.fibre spec otherwiseKey with
    | [] => pure ()
    | [fb] => if !seen.contains fb then todo := fb :: todo
    | _ => return true
  return false

/-- A grouped projection can delegate a key to another projection in its scope.
    Nested conflict paths are preserved in full rather than truncated to the
    enclosing key. Modes reachable with a distinct rule bypass parent
    short-circuiting so server-only scopes cannot be overwritten. -/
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
    let [spec] ← s.fibre env mode | return .missing [[mode]]
    let some f ← opt spec keys | return .missing [[mode]]
    let some fb ← opt spec otherwiseKey | return .missing [[mode]]
    let some p ← opt spec rule | return .missing [[mode]]
    fields := f
    fallback := fb
    if let some p := p then current := p
  let resolve := fun k (input : List (N × N)) (values : Option (List N)) => do
    let fallbackVal := match values with | some vs => Except.ok vs | none => Except.error []
    let some (env,_,keys,otherwiseKey,rule) := policy | return fallbackVal
    let targets ← match fields with
      | none => pure []
      | some fs => s.fibre fs k
    let [next] := if targets.isEmpty then fallback.toList else targets | return fallbackVal
    let force ← match values with
      | none => pure true
      | some _ => hasCustomRule s env keys otherwiseKey rule current next
    unless force do return fallbackVal
    let cols := family.map Prod.snd
    let allSingle := cols.length == cols.eraseDups.length &&
      cols.all (fun c => (s.hit input c).length == 1)
    if allSingle then
      match ← grouped s input plan output byPair none none
          (some (env,next,keys,otherwiseKey,rule)) with
      | .built result => return .ok [result]
      | .missing subpaths => return .error subpaths
      | .streamed _ => return .error []
    else
      -- A delegated key was added or removed on at least one side. If the
      -- target mode defines an explicit rule (e.g. `local` for server-only
      -- scopes), evaluate that rule directly on the column values at `k`.
      if let [nextSpec] ← s.fibre env next then
        if let [childRule] ← s.fibre nextSpec rule then
          if childRule != current then
            let (ans, _) ← (← s.projection childRule) (pure ∘ s.hit input) ∅
            return match ans with
              | some rs => .ok ((s.hit rs output).eraseDups)
              | none => .error []
      return fallbackVal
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
  let (some rs,_) ← (← s.projection plan) (s.fibre input) ∅ | return ← emit 1 input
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


/-! Source formats. Adapted from Pudding’s lossless file formats. Constructor names are
wire data so existing documents keep their identities.

MIT License

Copyright (c) 2026 syc-tech

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
namespace Source

inductive Value where
  | str (value : String)
  | int (value : Int)
  | seq (items : Array Value)
  | ctor (name : String) (args : Array (String × Value))
  deriving Inhabited

/- `deriving BEq` gives an opaque function here, so nothing could be proved about it. -/
mutual
def Value.beq : Value → Value → Bool
  | .str a, .str b => a == b
  | .int a, .int b => a == b
  | .seq ⟨xs⟩, .seq ⟨ys⟩ => Value.beqItems xs ys
  | .ctor a ⟨xs⟩, .ctor b ⟨ys⟩ => a == b && Value.beqArgs xs ys
  | _, _ => false

def Value.beqItems : List Value → List Value → Bool
  | [], [] => true
  | x :: xs, y :: ys => x.beq y && Value.beqItems xs ys
  | _, _ => false

def Value.beqArgs : List (String × Value) → List (String × Value) → Bool
  | [], [] => true
  | (a, x) :: xs, (b, y) :: ys => a == b && x.beq y && Value.beqArgs xs ys
  | _, _ => false
end

instance : BEq Value := ⟨Value.beq⟩

mutual
theorem Value.eq_of_beq : ∀ (a b : Value), a.beq b = true → a = b
  | .str a, b, h => by cases b <;> simp_all [Value.beq]
  | .int a, b, h => by cases b <;> simp_all [Value.beq]
  | .seq ⟨xs⟩, b, h => by
    cases b with
    | seq ys =>
      obtain ⟨ys⟩ := ys
      rw [Value.beq] at h
      rw [Value.eq_of_beqItems xs ys h]
    | str | int | ctor => simp [Value.beq] at h
  | .ctor a ⟨xs⟩, b, h => by
    cases b with
    | ctor b ys =>
      obtain ⟨ys⟩ := ys
      simp only [Value.beq, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1, Value.eq_of_beqArgs xs ys h.2]
    | str | int | seq => simp [Value.beq] at h

theorem Value.eq_of_beqItems : ∀ (xs ys : List Value), Value.beqItems xs ys = true → xs = ys
  | [], ys, h => by cases ys <;> simp_all [Value.beqItems]
  | x :: xs, ys, h => by
    cases ys with
    | nil => simp [Value.beqItems] at h
    | cons y ys =>
      simp only [Value.beqItems, Bool.and_eq_true] at h
      rw [Value.eq_of_beq x y h.1, Value.eq_of_beqItems xs ys h.2]

theorem Value.eq_of_beqArgs : ∀ (xs ys : List (String × Value)), Value.beqArgs xs ys = true → xs = ys
  | [], ys, h => by cases ys <;> simp_all [Value.beqArgs]
  | (a, x) :: xs, ys, h => by
    cases ys with
    | nil => simp [Value.beqArgs] at h
    | cons y ys =>
      obtain ⟨b, y⟩ := y
      simp only [Value.beqArgs, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1.1, Value.eq_of_beq x y h.1.2, Value.eq_of_beqArgs xs ys h.2]
end

mutual
theorem Value.beq_self : ∀ (a : Value), a.beq a = true
  | .str _ | .int _ => by simp [Value.beq]
  | .seq ⟨xs⟩ => by rw [Value.beq]; exact Value.beqItems_self xs
  | .ctor _ ⟨xs⟩ => by simp only [Value.beq, beq_self_eq_true, Bool.true_and]; exact Value.beqArgs_self xs

theorem Value.beqItems_self : ∀ (xs : List Value), Value.beqItems xs xs = true
  | [] => by rw [Value.beqItems]
  | x :: xs => by rw [Value.beqItems, Value.beq_self x, Value.beqItems_self xs]; rfl

theorem Value.beqArgs_self : ∀ (xs : List (String × Value)), Value.beqArgs xs xs = true
  | [] => by rw [Value.beqArgs]
  | (a, x) :: xs => by simp [Value.beqArgs, Value.beq_self x, Value.beqArgs_self xs]
end

/-- `==` is true exactly when two values are equal. -/
instance : LawfulBEq Value where
  eq_of_beq h := Value.eq_of_beq _ _ h
  rfl := Value.beq_self _

instance : DecidableEq Value := instDecidableEqOfLawfulBEq

structure Format (V L : Type) where
  parse : String → V × L
  print : V → L → Option String
  /-- A layout for a tree that has none yet. -/
  fresh : V → L
  print_parse : ∀ s, print (parse s).1 (parse s).2 = some s
  parse_print : ∀ v l s, print v l = some s → (parse s).1 = v

/-- Make a lawful format from any parser and printer, by checking both directions. A text that the
parser cannot reproduce exactly is kept whole as `raw`, and a tree that would not print back exactly is
refused. So the laws hold whatever the parser does, and tests show how rarely the checks are needed. -/
def Format.checked [DecidableEq V] (parse : String → V × L) (print : V → L → Option String)
    (fresh : V → L) (raw : String → V) (unraw : V → Option String) (unraw_raw : ∀ s, unraw (raw s) = some s) :
    Format V (Option L) :=
  let parse' : String → V × Option L := fun s =>
    if print (parse s).1 (parse s).2 = some s then ((parse s).1, some (parse s).2) else (raw s, none)
  let candidate : V → Option L → Option String := fun v l =>
    match l with | some l => print v l | none => unraw v
  { parse := parse'
    print := fun v l => (candidate v l).bind fun t => if (parse' t).1 = v then some t else none
    fresh := fun v => some (fresh v)
    print_parse := by
      intro s
      by_cases ok : print (parse s).1 (parse s).2 = some s
      · simp [parse', candidate, ok]
      · simp [parse', candidate, ok, unraw_raw]
    parse_print := by
      intro v l s h
      cases hc : candidate v l with
      | none => simp [hc] at h
      | some t =>
        simp only [hc, Option.bind_some] at h
        split at h
        · simp only [Option.some.injEq] at h; subst h; assumption
        · simp at h }


class Wire (α : Type) where
  encode : α → Value
  decode : Value → Option α
export Wire (encode decode)

instance : Wire String := ⟨.str, fun | .str s => some s | _ => none⟩
instance : Wire Nat := ⟨fun n => .int n, fun | .int (.ofNat n) => some n | _ => none⟩
instance : Wire Bool := ⟨fun b => .ctor (if b then "Bool.true" else "Bool.false") #[],
  fun | .ctor "Bool.true" #[] => some true | .ctor "Bool.false" #[] => some false | _ => none⟩
instance [Wire α] : Wire (Array α) :=
  ⟨fun xs => .seq (xs.map encode), fun | .seq xs => xs.mapM decode | _ => none⟩
instance [Wire α] : Wire (Option α) :=
  ⟨fun | some x => .ctor "Option.some" #[("val", encode x)] | none => .ctor "Option.none" #[],
   fun | .ctor "Option.some" #[("val", v)] => some <$> decode v | .ctor "Option.none" #[] => some none | _ => none⟩

inductive Inline where
  | text (value : String)
  | entity (value : String)
  /-- A literal tag. Renderers must check it even when it came from a stored value. -/
  | htmlTag (tag : String)
  | softBreak | hardBreak
  | code (value : String)
  | emphasis (children : Array Inline)
  | strong (children : Array Inline)
  | strike (children : Array Inline)
  | link (url title : String) (children : Array Inline)
  | image (url title : String) (alt : Array Inline)
  /-- LaTeX. `macros` holds the definitions in force here; it is empty until the outline fills it. -/
  | math (display : Bool) (macros tex : String)
  /-- Written `[[name]]`. Composing an outline puts the child row with this name here. -/
  | hole (name : String)
  deriving Inhabited, BEq

structure Item (α : Type) where
  checked : Option Bool
  blocks : Array α
  deriving Inhabited, BEq

/-- Definitions that apply to the row that contains them and to every row below it. -/
inductive Def where
  | macros (tex : String)
  | domain (penrose : String)
  | style (penrose : String)
  deriving Inhabited, BEq

inductive Block where
  | paragraph (body : Array Inline)
  | heading (level : Nat) (body : Array Inline)
  | code (info value : String)
  | rule
  | quote (blocks : Array Block)
  | list (start : Option Nat) (tight : Bool) (items : Array (Item Block))
  | table (header : Array (Array Inline)) (rows : Array (Array (Array Inline)))
  /-- A Penrose diagram. Domain and style are empty until the outline fills them from its definitions. -/
  | diagram (domain style substance variation : String)
  | define (definition : Def)
  /-- A paragraph that holds only `[[name]]`. Composing an outline puts the child's blocks here. -/
  | hole (name : String)
  /-- Markdown that the parser keeps exactly as written, because it does not understand it. -/
  | raw (source : String)
  /-- A named table of data, written as CSV in a ```` ```dataset name=NAME ```` block. Charts use it by name. -/
  | dataset (name : String) (columns : Array String) (rows : Array (Array String))
  /-- A chart of a dataset in the same notebook: `bar`, `line` or `scatter`, from column `x` to column `y`. -/
  | chart (kind dataset x y title : String)
  /-- Markdown from another site, such as a post on GitHub, written as a URL in an ```` ```include ```` block.
  The notebook keeps a copy, fetched by the server, and composing puts that copy here. -/
  | include (url : String)
  deriving Inhabited, BEq

partial def Inline.plain : Inline → String
  | .text s | .entity s | .code s | .math _ _ s => s
  | .htmlTag _ => ""
  | .hole name => "[[" ++ name ++ "]]"
  | .hardBreak | .softBreak => " "
  | .strong xs | .emphasis xs | .strike xs | .link _ _ xs | .image _ _ xs =>
    String.join (xs.toList.map Inline.plain)


mutual
partial def toInline : Inline → Value
  | .text a0 =>
    let _ : Wire Inline := ⟨toInline, fromInline⟩
    .ctor "Pudding.Inline.text" #[("value", encode a0)]
  | .entity a0 =>
    let _ : Wire Inline := ⟨toInline, fromInline⟩
    .ctor "Pudding.Inline.entity" #[("value", encode a0)]
  | .htmlTag a0 =>
    let _ : Wire Inline := ⟨toInline, fromInline⟩
    .ctor "Pudding.Inline.htmlTag" #[("tag", encode a0)]
  | .softBreak => .ctor "Pudding.Inline.softBreak" #[]
  | .hardBreak => .ctor "Pudding.Inline.hardBreak" #[]
  | .code a0 =>
    let _ : Wire Inline := ⟨toInline, fromInline⟩
    .ctor "Pudding.Inline.code" #[("value", encode a0)]
  | .emphasis a0 =>
    let _ : Wire Inline := ⟨toInline, fromInline⟩
    .ctor "Pudding.Inline.emphasis" #[("children", encode a0)]
  | .strong a0 =>
    let _ : Wire Inline := ⟨toInline, fromInline⟩
    .ctor "Pudding.Inline.strong" #[("children", encode a0)]
  | .strike a0 =>
    let _ : Wire Inline := ⟨toInline, fromInline⟩
    .ctor "Pudding.Inline.strike" #[("children", encode a0)]
  | .link a0 a1 a2 =>
    let _ : Wire Inline := ⟨toInline, fromInline⟩
    .ctor "Pudding.Inline.link" #[("children", encode a2), ("title", encode a1), ("url", encode a0)]
  | .image a0 a1 a2 =>
    let _ : Wire Inline := ⟨toInline, fromInline⟩
    .ctor "Pudding.Inline.image" #[("alt", encode a2), ("title", encode a1), ("url", encode a0)]
  | .math a0 a1 a2 =>
    let _ : Wire Inline := ⟨toInline, fromInline⟩
    .ctor "Pudding.Inline.math" #[("display", encode a0), ("macros", encode a1), ("tex", encode a2)]
  | .hole a0 =>
    let _ : Wire Inline := ⟨toInline, fromInline⟩
    .ctor "Pudding.Inline.hole" #[("name", encode a0)]
partial def fromInline : Value → Option (Inline)
  | .ctor "Pudding.Inline.text" #[("value", a0)] => do
    let _ : Wire Inline := ⟨toInline, fromInline⟩
    return .text (← decode a0)
  | .ctor "Pudding.Inline.entity" #[("value", a0)] => do
    let _ : Wire Inline := ⟨toInline, fromInline⟩
    return .entity (← decode a0)
  | .ctor "Pudding.Inline.htmlTag" #[("tag", a0)] => do
    let _ : Wire Inline := ⟨toInline, fromInline⟩
    return .htmlTag (← decode a0)
  | .ctor "Pudding.Inline.softBreak" #[] => do return .softBreak
  | .ctor "Pudding.Inline.hardBreak" #[] => do return .hardBreak
  | .ctor "Pudding.Inline.code" #[("value", a0)] => do
    let _ : Wire Inline := ⟨toInline, fromInline⟩
    return .code (← decode a0)
  | .ctor "Pudding.Inline.emphasis" #[("children", a0)] => do
    let _ : Wire Inline := ⟨toInline, fromInline⟩
    return .emphasis (← decode a0)
  | .ctor "Pudding.Inline.strong" #[("children", a0)] => do
    let _ : Wire Inline := ⟨toInline, fromInline⟩
    return .strong (← decode a0)
  | .ctor "Pudding.Inline.strike" #[("children", a0)] => do
    let _ : Wire Inline := ⟨toInline, fromInline⟩
    return .strike (← decode a0)
  | .ctor "Pudding.Inline.link" #[("children", a2), ("title", a1), ("url", a0)] => do
    let _ : Wire Inline := ⟨toInline, fromInline⟩
    return .link (← decode a0) (← decode a1) (← decode a2)
  | .ctor "Pudding.Inline.image" #[("alt", a2), ("title", a1), ("url", a0)] => do
    let _ : Wire Inline := ⟨toInline, fromInline⟩
    return .image (← decode a0) (← decode a1) (← decode a2)
  | .ctor "Pudding.Inline.math" #[("display", a0), ("macros", a1), ("tex", a2)] => do
    let _ : Wire Inline := ⟨toInline, fromInline⟩
    return .math (← decode a0) (← decode a1) (← decode a2)
  | .ctor "Pudding.Inline.hole" #[("name", a0)] => do
    let _ : Wire Inline := ⟨toInline, fromInline⟩
    return .hole (← decode a0)
  | _ => none
end
instance : Wire (Inline) := ⟨toInline, fromInline⟩


mutual
def toItem {α : Type} [Wire α] : Item α → Value
  | .mk a0 a1 => .ctor "Pudding.Item.mk" #[("blocks", encode a1), ("checked", encode a0)]
def fromItem {α : Type} [Wire α] : Value → Option (Item α)
  | .ctor "Pudding.Item.mk" #[("blocks", a1), ("checked", a0)] => do return .mk (← decode a0) (← decode a1)
  | _ => none
end
instance {α : Type} [Wire α] : Wire (Item α) := ⟨toItem, fromItem⟩


mutual
def toDef : Def → Value
  | .macros a0 => .ctor "Pudding.Def.macros" #[("tex", encode a0)]
  | .domain a0 => .ctor "Pudding.Def.domain" #[("penrose", encode a0)]
  | .style a0 => .ctor "Pudding.Def.style" #[("penrose", encode a0)]
def fromDef : Value → Option (Def)
  | .ctor "Pudding.Def.macros" #[("tex", a0)] => do return .macros (← decode a0)
  | .ctor "Pudding.Def.domain" #[("penrose", a0)] => do return .domain (← decode a0)
  | .ctor "Pudding.Def.style" #[("penrose", a0)] => do return .style (← decode a0)
  | _ => none
end
instance : Wire (Def) := ⟨toDef, fromDef⟩


mutual
partial def toBlock : Block → Value
  | .paragraph a0 =>
    let _ : Wire Block := ⟨toBlock, fromBlock⟩
    .ctor "Pudding.Block.paragraph" #[("body", encode a0)]
  | .heading a0 a1 =>
    let _ : Wire Block := ⟨toBlock, fromBlock⟩
    .ctor "Pudding.Block.heading" #[("body", encode a1), ("level", encode a0)]
  | .code a0 a1 =>
    let _ : Wire Block := ⟨toBlock, fromBlock⟩
    .ctor "Pudding.Block.code" #[("info", encode a0), ("value", encode a1)]
  | .rule => .ctor "Pudding.Block.rule" #[]
  | .quote a0 =>
    let _ : Wire Block := ⟨toBlock, fromBlock⟩
    .ctor "Pudding.Block.quote" #[("blocks", encode a0)]
  | .list a0 a1 a2 =>
    let _ : Wire Block := ⟨toBlock, fromBlock⟩
    .ctor "Pudding.Block.list" #[("items", encode a2), ("start", encode a0), ("tight", encode a1)]
  | .table a0 a1 =>
    let _ : Wire Block := ⟨toBlock, fromBlock⟩
    .ctor "Pudding.Block.table" #[("header", encode a0), ("rows", encode a1)]
  | .diagram a0 a1 a2 a3 =>
    let _ : Wire Block := ⟨toBlock, fromBlock⟩
    .ctor "Pudding.Block.diagram" #[("domain", encode a0), ("style", encode a1), ("substance", encode a2), ("variation", encode a3)]
  | .define a0 =>
    let _ : Wire Block := ⟨toBlock, fromBlock⟩
    .ctor "Pudding.Block.define" #[("definition", encode a0)]
  | .hole a0 =>
    let _ : Wire Block := ⟨toBlock, fromBlock⟩
    .ctor "Pudding.Block.hole" #[("name", encode a0)]
  | .raw a0 =>
    let _ : Wire Block := ⟨toBlock, fromBlock⟩
    .ctor "Pudding.Block.raw" #[("source", encode a0)]
  | .dataset a0 a1 a2 =>
    let _ : Wire Block := ⟨toBlock, fromBlock⟩
    .ctor "Pudding.Block.dataset" #[("columns", encode a1), ("name", encode a0), ("rows", encode a2)]
  | .chart a0 a1 a2 a3 a4 =>
    let _ : Wire Block := ⟨toBlock, fromBlock⟩
    .ctor "Pudding.Block.chart" #[("dataset", encode a1), ("kind", encode a0), ("title", encode a4), ("x", encode a2), ("y", encode a3)]
  | .include a0 =>
    let _ : Wire Block := ⟨toBlock, fromBlock⟩
    .ctor "Pudding.Block.include" #[("url", encode a0)]
partial def fromBlock : Value → Option (Block)
  | .ctor "Pudding.Block.paragraph" #[("body", a0)] => do
    let _ : Wire Block := ⟨toBlock, fromBlock⟩
    return .paragraph (← decode a0)
  | .ctor "Pudding.Block.heading" #[("body", a1), ("level", a0)] => do
    let _ : Wire Block := ⟨toBlock, fromBlock⟩
    return .heading (← decode a0) (← decode a1)
  | .ctor "Pudding.Block.code" #[("info", a0), ("value", a1)] => do
    let _ : Wire Block := ⟨toBlock, fromBlock⟩
    return .code (← decode a0) (← decode a1)
  | .ctor "Pudding.Block.rule" #[] => do return .rule
  | .ctor "Pudding.Block.quote" #[("blocks", a0)] => do
    let _ : Wire Block := ⟨toBlock, fromBlock⟩
    return .quote (← decode a0)
  | .ctor "Pudding.Block.list" #[("items", a2), ("start", a0), ("tight", a1)] => do
    let _ : Wire Block := ⟨toBlock, fromBlock⟩
    return .list (← decode a0) (← decode a1) (← decode a2)
  | .ctor "Pudding.Block.table" #[("header", a0), ("rows", a1)] => do
    let _ : Wire Block := ⟨toBlock, fromBlock⟩
    return .table (← decode a0) (← decode a1)
  | .ctor "Pudding.Block.diagram" #[("domain", a0), ("style", a1), ("substance", a2), ("variation", a3)] => do
    let _ : Wire Block := ⟨toBlock, fromBlock⟩
    return .diagram (← decode a0) (← decode a1) (← decode a2) (← decode a3)
  | .ctor "Pudding.Block.define" #[("definition", a0)] => do
    let _ : Wire Block := ⟨toBlock, fromBlock⟩
    return .define (← decode a0)
  | .ctor "Pudding.Block.hole" #[("name", a0)] => do
    let _ : Wire Block := ⟨toBlock, fromBlock⟩
    return .hole (← decode a0)
  | .ctor "Pudding.Block.raw" #[("source", a0)] => do
    let _ : Wire Block := ⟨toBlock, fromBlock⟩
    return .raw (← decode a0)
  | .ctor "Pudding.Block.dataset" #[("columns", a1), ("name", a0), ("rows", a2)] => do
    let _ : Wire Block := ⟨toBlock, fromBlock⟩
    return .dataset (← decode a0) (← decode a1) (← decode a2)
  | .ctor "Pudding.Block.chart" #[("dataset", a1), ("kind", a0), ("title", a4), ("x", a2), ("y", a3)] => do
    let _ : Wire Block := ⟨toBlock, fromBlock⟩
    return .chart (← decode a0) (← decode a1) (← decode a2) (← decode a3) (← decode a4)
  | .ctor "Pudding.Block.include" #[("url", a0)] => do
    let _ : Wire Block := ⟨toBlock, fromBlock⟩
    return .include (← decode a0)
  | _ => none
end
instance : Wire (Block) := ⟨toBlock, fromBlock⟩

/-! Comma-separated values, as in RFC 4180: fields separated by commas, rows by line breaks, and a field
in double quotes may hold commas, quotes (doubled) and line breaks. -/

namespace Csv

/-- Read rows of fields. Returns `none` for text that is not valid CSV, such as an unclosed quote. -/
def parse (s : String) : Option (Array (Array String)) := Id.run do
  let cs := s.toList.toArray
  let mut rows : Array (Array String) := #[]
  let mut row : Array String := #[]
  let mut field := ""
  let mut i := 0
  let mut quoted := false
  let mut started := false
  while i < cs.size do
    let c := cs[i]!
    if quoted then
      if c == '"' then
        if cs[i + 1]? == some '"' then field := field.push '"'; i := i + 2; continue
        quoted := false
        -- A closing quote must end the field.
        if !(cs[i + 1]? == none || cs[i + 1]? == some ',' || cs[i + 1]? == some '\n') then return none
      else field := field.push c
      i := i + 1
    else if c == '"' && field.isEmpty then
      quoted := true
      started := true
      i := i + 1
    else if c == ',' then
      row := row.push field; field := ""; started := true; i := i + 1
    else if c == '\n' then
      rows := rows.push (row.push field); row := #[]; field := ""; started := false; i := i + 1
    else if c == '"' then return none
    else
      field := field.push c; started := true; i := i + 1
  if quoted then return none
  if started || !field.isEmpty || !row.isEmpty then rows := rows.push (row.push field)
  return some rows

/-- A field, quoted only if it must be. -/
def field (f : String) : String :=
  if f.any (fun c => c == ',' || c == '"' || c == '\n' || c == '\r') || f.isEmpty && false then
    "\"" ++ f.replace "\"" "\"\"" ++ "\""
  else f

/-- Write rows of fields, each row ending with a line break. -/
def print (rows : Array (Array String)) : String :=
  String.join (rows.toList.map fun r => ",".intercalate (r.toList.map field) ++ "\n")

end Csv

namespace Data

def validName (s : String) : Bool :=
  !s.isEmpty && s.all fun c => c.isAlphanum || c == '-' || c == '_'

def datasetName (info : String) : Option String :=
  match info.splitOn " " with
  | ["dataset", setting] =>
    match setting.splitOn "=" with
    | ["name", n] => if validName n then some n else none
    | _ => none
  | _ => none

def dataset? (info body : String) : Option Block := do
  let name ← datasetName info
  let rows ← Csv.parse body
  let columns ← rows[0]?
  let rest := rows.extract 1 rows.size
  if columns.isEmpty || rest.any (·.size != columns.size) then none
  return .dataset name columns rest

def datasetBody (columns : Array String) (rows : Array (Array String)) : String := Csv.print (#[columns] ++ rows)

def chartKinds : List String := ["bar", "line", "scatter"]

def chart? (body : String) : Option Block := do
  let lines := (body.splitOn "\n").filter (!·.trimAscii.isEmpty)
  let mut fields : List (String × String) := []
  for line in lines do
    let [k, _] := (line.splitOn ": ").take 2 |> fun xs => if xs.length == 2 then xs else [] | none
    let v := (line.drop (k.length + 2)).toString
    unless ["type", "data", "x", "y", "title"].contains k do none
    fields := fields ++ [(k, v)]
  let kind := (fields.lookup "type").getD "bar"
  unless chartKinds.contains kind do none
  return .chart kind (← fields.lookup "data") (← fields.lookup "x") (← fields.lookup "y") ((fields.lookup "title").getD "")

def chartBody (kind dataset x y title : String) : String :=
  s!"type: {kind}\ndata: {dataset}\nx: {x}\ny: {y}\n" ++ (if title.isEmpty then "" else s!"title: {title}\n")

/-- An include is one `https://` URL on a line of its own. -/
def include? (body : String) : Option Block :=
  match (body.splitOn "\n").filter (!·.trimAscii.isEmpty) with
  | [line] =>
    let url := line.trimAscii.toString
    if url.startsWith "https://" && !url.any (fun c => c == ' ' || c.toNat < 32) then some (.include url) else none
  | _ => none

def includeBody (url : String) : String := url ++ "\n"

/-- A fence's block, if it is a dataset, a chart or an include. -/
def fenced (info body : String) : Option Block :=
  if info.startsWith "dataset" then dataset? info body
  else if info == "chart" then chart? body
  else if info == "include" then include? body
  else none

end Data

namespace Markdown
private def hexValue (s : String) : Nat :=
  s.foldl (init := 0) fun n c => n * 16 +
    (if c.isDigit then c.toNat - '0'.toNat else c.toLower.toNat - 'a'.toNat + 10)


def decodeEntity (s : String) : String :=
  let body := ((s.drop 1).dropEnd 1).toString
  if body.startsWith "#" then
    let digits := (body.drop 1).toString
    let code := if digits.startsWith "x" || digits.startsWith "X" then hexValue (digits.drop 1).toString
      else digits.toNat?.getD 0
    let c := Char.ofNat code
    if c == '\x00' then "\uFFFD" else String.singleton c
  else match body with
    | "amp" | "AMP" => "&"
    | "lt" | "LT" => "<"
    | "gt" | "GT" => ">"
    | "quot" | "QUOT" => "\""
    | "apos" => "'"
    | "nbsp" => "\u00a0"
    | "copy" => "©"
    | "reg" => "®"
    | "hellip" => "…"
    | "mdash" => "—"
    | "ndash" => "–"
    | _ => s

def validName (name : String) : Bool :=
  !name.isEmpty && name.toList.all fun c => c.isAlphanum || c == '-' || c == '_'

end Markdown
namespace MarkdownFormat

/-- Text spelled differently from the default way, starting at a character of the text's value. -/
structure Spelling where
  start : Nat
  length : Nat
  source : String
  deriving Inhabited, BEq, Repr

/-- The spelling a tree does not record: literal pieces of syntax, and the layouts of the children. -/
inductive Layout where
  | dflt
  | node (tokens : Array String) (children : Array Layout)
  /-- A text run: only the characters not spelled the default way. -/
  | spell (spellings : Array Spelling)
  deriving Inhabited, BEq, Repr


mutual
def toSpelling : Spelling → Value
  | .mk a0 a1 a2 => .ctor "Pudding.MarkdownFormat.Spelling.mk" #[("length", encode a1), ("source", encode a2), ("start", encode a0)]
def fromSpelling : Value → Option (Spelling)
  | .ctor "Pudding.MarkdownFormat.Spelling.mk" #[("length", a1), ("source", a2), ("start", a0)] => do return .mk (← decode a0) (← decode a1) (← decode a2)
  | _ => none
end
instance : Wire (Spelling) := ⟨toSpelling, fromSpelling⟩


mutual
partial def toLayout : Layout → Value
  | .dflt => .ctor "Pudding.MarkdownFormat.Layout.dflt" #[]
  | .node a0 a1 =>
    let _ : Wire Layout := ⟨toLayout, fromLayout⟩
    .ctor "Pudding.MarkdownFormat.Layout.node" #[("children", encode a1), ("tokens", encode a0)]
  | .spell a0 =>
    let _ : Wire Layout := ⟨toLayout, fromLayout⟩
    .ctor "Pudding.MarkdownFormat.Layout.spell" #[("spellings", encode a0)]
partial def fromLayout : Value → Option (Layout)
  | .ctor "Pudding.MarkdownFormat.Layout.dflt" #[] => do return .dflt
  | .ctor "Pudding.MarkdownFormat.Layout.node" #[("children", a1), ("tokens", a0)] => do
    let _ : Wire Layout := ⟨toLayout, fromLayout⟩
    return .node (← decode a0) (← decode a1)
  | .ctor "Pudding.MarkdownFormat.Layout.spell" #[("spellings", a0)] => do
    let _ : Wire Layout := ⟨toLayout, fromLayout⟩
    return .spell (← decode a0)
  | _ => none
end
instance : Wire (Layout) := ⟨toLayout, fromLayout⟩

namespace Layout
def tok (l : Layout) (i : Nat) (d : String) : String :=
  match l with
  | .node ts _ => ts.getD i d
  | _ => d
def child (l : Layout) (i : Nat) : Layout :=
  match l with
  | .node _ cs => cs.getD i .dflt
  | _ => .dflt
/-- A layout that spells everything the default way is stored as `dflt`. -/
def mk (tokens defaults : Array String) (children : Array Layout) : Layout :=
  if tokens == defaults && children.all (· == .dflt) then .dflt else .node tokens children
end Layout

/-! ### Characters -/

def isPunct (c : Char) : Bool := "!\"#$%&'()*+,-./:;<=>?@[\\]^_`{|}~".contains c
def isWs (c : Char) : Bool := c == ' ' || c == '\t' || c == '\n' || c == '\r' || c == '\x0c'
def slice (cs : Array Char) (a b : Nat) : String := String.ofList (cs.extract a b).toList
def spaces (n : Nat) : String := String.ofList (List.replicate n ' ')
def rep (c : Char) (n : Nat) : String := String.ofList (List.replicate n c)
def isBlank (line : String) : Bool := line.all fun c => c == ' ' || c == '\t'
def leadingSpaces (line : String) : Nat := (line.toList.takeWhile (· == ' ')).length
def runAt (cs : Array Char) (i : Nat) (c : Char) : Nat := Id.run do
  let mut n := 0
  while cs[i + n]? == some c do n := n + 1
  return n

/-- A document's link reference definitions: each label, normalized, with its destination and title. -/
abbrev Refs := Array (String × String × String)

/-- Labels match ignoring case and how whitespace is spelled. -/
def normalizeLabel (s : String) : String :=
  " ".intercalate (((s.toLower.map fun c => if c == '\t' || c == '\n' then ' ' else c).splitOn " ").filter (!·.isEmpty))

def Refs.find (refs : Refs) (label : String) : Option (String × String) :=
  let k := normalizeLabel label
  if k.isEmpty then none else (refs.find? (·.1 == k)).map (·.2)

/-- Where a piece of inline text is printed. -/
structure Ctx where
  /-- Inside a table cell, where `|` must be escaped. -/
  table : Bool := false
  /-- The document's link reference definitions. -/
  refs : Refs := #[]
  /-- Inside a link's text, where bare addresses are not links. -/
  inLink : Bool := false
  deriving Inhabited

/-! ### Printing inline content the default way -/

private def entityLike (cs : Array Char) (i : Nat) : Bool := Id.run do
  -- `&` followed by letters, digits or `#`, then `;`
  let mut j := i + 1
  while (cs[j]?.map fun c => c.isAlphanum || c == '#') == some true do j := j + 1
  return j > i + 1 && cs[j]? == some ';'

/-- Escape text so that it reads back as the same text. `start` means the text begins a line, and `last`
means nothing follows it on its line. -/
def escapePieces (ctx : Ctx) (s : String) (start last : Bool) (beforeLink := false) : Array String := Id.run do
  let cs := s.toList.toArray
  let mut out : Array String := #[]
  let mut leading := start
  -- At the start of a line, digits followed by `.` or `)` and a space would start a list.
  let mut escapeAt : Option Nat := none
  if start then
    let digits := (cs.toList.takeWhile Char.isDigit).length
    if digits > 0 && digits < 10 && (cs[digits]? == some '.' || cs[digits]? == some ')') &&
        (cs[digits + 1]? == none || cs[digits + 1]? == some ' ') then
      escapeAt := some digits
  -- The last space or tab of a line would be dropped.
  let trailingFrom := if last then
      (cs.size - (cs.toList.reverse.takeWhile (fun c => c == ' ' || c == '\t')).length) else cs.size
  for i in [0:cs.size] do
    let c := cs[i]!
    let prev := if i == 0 then none else cs[i - 1]?
    let next := cs[i + 1]?
    let ws := c == ' ' || c == '\t'
    if ws && (leading || (i + 1 == cs.size && i ≥ trailingFrom)) then
      out := out.push s!"&#{c.toNat};"
      continue
    if !ws then leading := false
    let atStart := start && i == 0
    -- Text that would read as a bare web address.
    let boundary := fun (k : Nat) => k == 0 || (cs[k - 1]?.map fun p => isWs p || "*_~(".contains p) == some true
    let wordAt := fun (k : Nat) (w : String) => slice cs k (k + w.length) == w
    let bareUrl := !ctx.inLink && (c == ':' && ((i ≥ 4 && wordAt (i - 4) "http:" && boundary (i - 4)) ||
        (i ≥ 5 && wordAt (i - 5) "https:" && boundary (i - 5))) && wordAt (i + 1) "//") ||
      (c == '.' && i ≥ 3 && wordAt (i - 3) "www." && boundary (i - 3))
    let piece :=
      if bareUrl then "\\" ++ c.toString else
      if c == '\n' then "&#10;"
      else if c == '\r' then "&#13;"
      else if "\\`*[]$".contains c then "\\" ++ c.toString
      else if c == '_' then
        if (prev.map Char.isAlphanum) == some true && (next.map Char.isAlphanum) == some true then "_" else "\\_"
      else if c == '<' then
        if (next.map fun n => n.isAlpha || n == '/' || n == '!' || n == '?') == some true then "\\<" else "<"
      else if c == '&' then (if entityLike cs i then "\\&" else "&")
      else if c == '~' then (if next == some '~' || prev == some '~' then "\\~" else "~")
      else if c == '|' && ctx.table then "\\|"
      else if atStart && (c == '#' || c == '>' || c == '|') then "\\" ++ c.toString
      else if atStart && (c == '-' || c == '+' || c == '=') &&
          (next == none || next == some ' ' || next == some '\t' || next == some c) then "\\" ++ c.toString
      else if escapeAt == some i then "\\" ++ c.toString
      else if c == '!' && beforeLink && i + 1 == cs.size then "\\!"
      else c.toString
    out := out.push piece
  return out

def escapeText (ctx : Ctx) (s : String) (start last : Bool) (beforeLink := false) : String :=
  String.join (escapePieces ctx s start last beforeLink).toList

def codeSpan (s : String) : String :=
  let (longest, _) := s.foldl (init := (0, 0)) fun (longest, run) ch =>
    if ch == '`' then (max longest (run + 1), run + 1) else (longest, 0)
  let fence := rep '`' (longest + 1)
  let pad := s.startsWith "`" || s.endsWith "`" || (s.startsWith " " && s.endsWith " " && !s.all (· == ' '))
  fence ++ (if pad then " " ++ s ++ " " else s) ++ fence

def escapeIn (special s : String) : String :=
  String.join (s.toList.map fun c => if special.contains c then "\\" ++ c.toString else c.toString)

def destination (url title : String) : String :=
  let plain := !url.isEmpty && url.all fun c =>
    c.toNat > 32 && !"<>()\\&".contains c && !isWs c
  let dest := if plain then url else "<" ++ escapeIn "\\<>&" url ++ ">"
  "(" ++ dest ++ (if title.isEmpty then "" else " \"" ++ escapeIn "\\\"&" title ++ "\"") ++ ")"

mutual
partial def defaultInline (ctx : Ctx) (x : Inline) (start last : Bool) (beforeLink := false) : String :=
  match x, start, last with
  | .text s, start, last => escapeText ctx s start last beforeLink
  | .entity s, _, _ | .htmlTag s, _, _ => s
  | .softBreak, _, _ => "\n"
  | .hardBreak, _, _ => "\\\n"
  | .code s, _, _ => codeSpan s
  | .emphasis xs, _, _ => "*" ++ defaultInlines ctx xs false false ++ "*"
  | .strong xs, _, _ => "**" ++ defaultInlines ctx xs false false ++ "**"
  | .strike xs, _, _ => "~~" ++ defaultInlines ctx xs false false ++ "~~"
  | .link url title xs, _, _ => "[" ++ defaultInlines { ctx with inLink := true } xs false false ++ "]" ++ destination url title
  | .image url title xs, _, _ => "![" ++ defaultInlines ctx xs false false ++ "]" ++ destination url title
  | .math display _ tex, _, _ => if display then "$$" ++ tex ++ "$$" else "$" ++ tex ++ "$"
  | .hole name, _, _ => "[[" ++ name ++ "]]"
partial def defaultInlines (ctx : Ctx) (xs : Array Inline) (start last : Bool) : String := Id.run do
  let mut out := ""
  for i in [0:xs.size] do
    let atStart := if i == 0 then start else isBreak xs[i - 1]!
    let atEnd := if i + 1 == xs.size then last else isBreak xs[i + 1]!
    out := out ++ defaultInline ctx xs[i]! atStart atEnd (linkAt xs (i + 1))
  return out
partial def linkAt (xs : Array Inline) (i : Nat) : Bool :=
  match xs[i]? with
  | some (.link ..) => true
  | _ => false
partial def isBreak : Inline → Bool
  | .softBreak | .hardBreak => true
  | _ => false
end

def defaultDelims : Inline → Array String
  | .emphasis _ => #["*", "*"]
  | .strong _ => #["**", "**"]
  | .strike _ => #["~~", "~~"]
  | .link url title _ => #["[", "]" ++ destination url title]
  | .image url title _ => #["![", "]" ++ destination url title]
  | _ => #[]

/-! ### Parsing inline content -/

/-- A parsed inline node with the exact text it was read from. -/
inductive PNode where
  | leaf (value : Inline) (source : String)
  /-- Text, as pieces of its value with the source each was read from. -/
  | text (segments : Array (String × String))
  | wrap (value : Inline) (opener closer : String) (children : Array PNode)
  deriving Inhabited

inductive Piece where
  | node (n : PNode)
  | text (value source : String)
  | delim (c : Char) (count : Nat) (canOpen canClose : Bool)
  deriving Inhabited

/-- Resolve backslash escapes and entities, as in link destinations and titles. -/
def unescape (s : String) : String := Id.run do
  let cs := s.toList.toArray
  let mut out := ""
  let mut i := 0
  while i < cs.size do
    let c := cs[i]!
    if c == '\\' && (cs[i + 1]?.map isPunct) == some true then
      out := out.push cs[i + 1]!
      i := i + 2
    else if c == '&' && entityLike cs i then
      let j := (cs.extract i cs.size).findIdx? (· == ';') |>.getD 0
      out := out ++ Markdown.decodeEntity (slice cs i (i + j + 1))
      i := i + j + 1
    else
      out := out.push c
      i := i + 1
  return out

/-- The end of the code span or backtick run that starts at `i`. -/
private def codeEnd (cs : Array Char) (i hi : Nat) : Option Nat := Id.run do
  let n := runAt cs i '`'
  let mut j := i + n
  while j < hi do
    if cs[j]! == '`' then
      let m := runAt cs j '`'
      if m == n then return some (j + m)
      j := j + m
    else j := j + 1
  return none

/-- The `]` that closes the bracket at `i`. -/
private def closeBracket (cs : Array Char) (i hi : Nat) : Option Nat := Id.run do
  let mut depth := 0
  let mut j := i
  while j < hi do
    let c := cs[j]!
    if c == '\\' then j := j + 2
    else if c == '`' then
      match codeEnd cs j hi with
      | some e => j := e
      | none => j := j + runAt cs j '`'
    else if c == '[' then
      depth := depth + 1
      j := j + 1
    else if c == ']' then
      if depth == 1 then return some j
      depth := depth - 1
      j := j + 1
    else j := j + 1
  return none

/-- A link's `(destination "title")` starting at `p`: the destination, the title, and where it ends. -/
private def linkTail (cs : Array Char) (p hi : Nat) : Option (String × String × Nat) := Id.run do
  if cs[p]? != some '(' then return none
  let mut q := p + 1
  let skip := fun (q : Nat) => Id.run do
    let mut q := q
    while q < hi && (cs[q]! == ' ' || cs[q]! == '\t' || cs[q]! == '\n') do q := q + 1
    return q
  q := skip q
  let mut dest := ""
  if cs[q]? == some '<' then
    let mut r := q + 1
    while r < hi && cs[r]! != '>' && cs[r]! != '\n' && cs[r]! != '<' do
      r := if cs[r]! == '\\' then r + 2 else r + 1
    if cs[r]? != some '>' then return none
    dest := slice cs (q + 1) r
    q := r + 1
  else
    let mut r := q
    let mut depth := 0
    while r < hi && !isWs cs[r]! && cs[r]!.toNat > 31 && !(cs[r]! == ')' && depth == 0) do
      if cs[r]! == '\\' then r := r + 2
      else
        if cs[r]! == '(' then depth := depth + 1
        if cs[r]! == ')' then depth := depth - 1
        r := r + 1
    if depth != 0 then return none
    dest := slice cs q r
    q := r
  let afterDest := q
  q := skip q
  let mut title := ""
  if q > afterDest && q < hi && (cs[q]! == '"' || cs[q]! == '\'' || cs[q]! == '(') then
    let close := if cs[q]! == '(' then ')' else cs[q]!
    let mut r := q + 1
    while r < hi && cs[r]! != close do
      r := if cs[r]! == '\\' then r + 2 else r + 1
    if r ≥ hi then return none
    title := slice cs (q + 1) r
    q := skip (r + 1)
  if cs[q]? != some ')' then return none
  return some (unescape dest, unescape title, q + 1)

/-- An autolink `<scheme:…>` or `<name@domain>` at `i`: its address, its text and where it ends. -/
def autolink (cs : Array Char) (i hi : Nat) : Option (String × String × Nat) := Id.run do
  let mut j := i + 1
  while j < hi && cs[j]! != '>' && cs[j]! != '<' && !isWs cs[j]! do j := j + 1
  if cs[j]? != some '>' || j ≥ hi then return none
  let inner := slice cs (i + 1) j
  match inner.splitOn ":" with
  | scheme :: _ :: _ =>
    let ok := scheme.length ≥ 2 && scheme.length ≤ 32 && (scheme.front.isAlpha) &&
      scheme.all fun c => c.isAlphanum || c == '+' || c == '.' || c == '-'
    if ok then return some (inner, inner, j + 1) else return none
  | _ =>
    match inner.splitOn "@" with
    | [user, domain] =>
      if !user.isEmpty && domain.contains '.' && (user ++ domain).toList.all (fun c => c.isAlphanum || ".-_+".toList.contains c)
      then return some ("mailto:" ++ inner, inner, j + 1) else return none
    | _ => return none

/-- A bare web address at `i`, as GitHub links them: its address and where it ends. -/
def bareUrl (cs : Array Char) (i hi : Nat) : Option (String × Nat) := Id.run do
  if i > 0 && !(isWs cs[i - 1]! || "*_~(".contains cs[i - 1]!) then return none
  let word := fun (w : String) => slice cs i (i + w.length) == w
  let some (scheme, start) := if word "https://" then some ("", i + 8) else if word "http://" then some ("", i + 7)
    else if word "www." then some ("http://", i) else none
    | return none
  let mut e := start
  while e < hi && !isWs cs[e]! && cs[e]! != '<' do e := e + 1
  -- Trailing punctuation is not part of the address, nor is an unmatched `)`.
  repeat
    if e > start && "?!.,:*_~'\"".contains cs[e - 1]! then e := e - 1
    else if e > start && cs[e - 1]! == ')' &&
        ((slice cs i e).toList.filter (· == ')')).length > ((slice cs i e).toList.filter (· == '(')).length then
      e := e - 1
    else break
  let domain := String.ofList ((slice cs start e).toList.takeWhile (fun c => c != '/' && c != '?' && c != '#'))
  if !domain.contains '.' || !domain.all (fun c => c.isAlphanum || c == '.' || c == '-' || c == '_') then return none
  return some (scheme ++ slice cs i e, e)

/-- A link reference definition on one line, `[label]: destination "title"`: its label, destination and
title. -/
def refDef (line : String) : Option (String × String × String) := Id.run do
  if leadingSpaces line > 3 then return none
  let cs := (line.trimAsciiStart.toString).toList.toArray
  if cs[0]? != some '[' then return none
  let some j := closeBracket cs 0 cs.size | return none
  let label := slice cs 1 j
  if cs[j + 1]? != some ':' || label.contains '[' || label.length > 999 || normalizeLabel label == "" then return none
  -- The rest reads as a link's tail once it is put in parentheses.
  let rest := (slice cs (j + 2) cs.size).trimAscii.toString
  if rest.isEmpty || rest.startsWith "<>" then return none
  let tail := ("(" ++ rest ++ ")").toList.toArray
  match linkTail tail 0 tail.size with
  | some (url, title, e) => if e == tail.size then return some (normalizeLabel label, url, title) else return none
  | none => return none

/-- The definitions in some lines, the first of each label winning. -/
def refsIn (text : String) : Refs :=
  (text.splitOn "\n").foldl (init := #[]) fun acc line =>
    match refDef line with
    | some (k, u, t) => if acc.any (·.1 == k) then acc else acc.push (k, u, t)
    | none => acc

/-- Text between blocks that may be kept as it is: blank lines and definitions. -/
def keptBetween (t : String) : Bool :=
  t.startsWith "\n" && (t.splitOn "\n").all fun line => isBlank line || (refDef line).isSome

mutual
/-- Read inline content between `lo` and `hi` into pieces, before emphasis is matched. -/
partial def scan (refs : Refs) (cs : Array Char) (lo hi : Nat) (inLink := false) : Array Piece := Id.run do
  let mut out : Array Piece := #[]
  let mut i := lo
  while i < hi do
    let c := cs[i]!
    if c == '\\' then
      if i + 1 < hi && cs[i + 1]! == '\n' then
        let k := i + 2 + runAt cs (i + 2) ' '
        out := out.push (.node (.leaf .hardBreak (slice cs i (min k hi))))
        i := min k hi
      else if i + 1 < hi && isPunct cs[i + 1]! then
        out := out.push (.text cs[i + 1]!.toString (slice cs i (i + 2)))
        i := i + 2
      else
        out := out.push (.text "\\" "\\")
        i := i + 1
    else if c == '`' then
      match codeEnd cs i hi with
      | some e =>
        let n := runAt cs i '`'
        let raw := (slice cs (i + n) (e - n)).replace "\n" " "
        let body := if raw.startsWith " " && raw.endsWith " " && !raw.all (· == ' ') && raw.length ≥ 2 then
            ((raw.drop 1).dropEnd 1).toString else raw
        out := out.push (.node (.leaf (.code body) (slice cs i e)))
        i := e
      | none =>
        let n := runAt cs i '`'
        out := out.push (.text (rep '`' n) (rep '`' n))
        i := i + n
    else if c == '$' then
      let display := cs[i + 1]? == some '$'
      let start := if display then i + 2 else i + 1
      let mut j := start
      let mut found := none
      while j < hi && found.isNone do
        if cs[j]! == '\\' then j := j + 2
        else if cs[j]! == '$' then
          if !display then found := some j
          else if cs[j + 1]? == some '$' then found := some j
          else j := j + 1
        else j := j + 1
      match found with
      | some k =>
        let tex := slice cs start k
        let ok := !tex.isEmpty && (display || (!isWs cs[start]! && !isWs cs[k - 1]!))
        if ok then
          let e := if display then k + 2 else k + 1
          out := out.push (.node (.leaf (.math display "" tex) (slice cs i e)))
          i := e
        else
          out := out.push (.text "$" "$")
          i := i + 1
      | none =>
        out := out.push (.text "$" "$")
        i := i + 1
    else if c == '[' && cs[i + 1]? == some '[' then
      let mut j := i + 2
      while j < hi && cs[j]! != ']' && cs[j]! != '\n' do j := j + 1
      let name := slice cs (i + 2) j
      if cs[j]? == some ']' && cs[j + 1]? == some ']' && Markdown.validName name then
        out := out.push (.node (.leaf (.hole name) (slice cs i (j + 2))))
        i := j + 2
      else
        out := out.push (.text "[" "[")
        i := i + 1
    else if c == '[' || (c == '!' && cs[i + 1]? == some '[') then
      let opener := if c == '!' then 2 else 1
      let inline := (closeBracket cs (i + opener - 1) hi).bind fun j => (linkTail cs (j + 1) hi).map (j, ·)
      -- Otherwise a reference: `[text][label]`, `[text][]` or `[text]`, to a label the document defines.
      let reference := if inline.isSome then none else (closeBracket cs (i + opener - 1) hi).bind fun j =>
        let text := slice cs (i + opener) j
        let full := if cs[j + 1]? == some '[' then (closeBracket cs (j + 1) hi).map fun k => (slice cs (j + 2) k, k + 1) else none
        match full with
        | some (label, e) =>
          let label := if label.isEmpty then text else label
          (refs.find label).map fun (url, title) => (j, url, title, e)
        | none => if text.contains '[' then none else (refs.find text).map fun (url, title) => (j, url, title, j + 1)
      match inline <|> reference with
      | some (j, url, title, e) =>
        -- A link's text cannot hold another link, so bare addresses in it stay text.
        let children := finishPieces (process (scan refs cs (i + opener) j (inLink || c == '[')))
        let value := if c == '!' then Inline.image url title (children.map nodeValue)
          else .link url title (children.map nodeValue)
        out := out.push (.node (.wrap value (slice cs i (i + opener)) (slice cs j e) children))
        i := e
      | none =>
        out := out.push (.text (slice cs i (i + opener)) (slice cs i (i + opener)))
        i := i + opener
    else if c == '<' && (autolink cs i hi).isSome then
      let (url, shown, e) := (autolink cs i hi).get!
      out := out.push (.node (.wrap (.link url "" #[.text shown]) "<" ">" #[.text #[(shown, shown)]]))
      i := e
    else if !inLink && (c == 'h' || c == 'w') && (bareUrl cs i hi).isSome then
      let (url, e) := (bareUrl cs i hi).get!
      let shown := slice cs i e
      out := out.push (.node (.wrap (.link url "" #[.text shown]) "" "" #[.text #[(shown, shown)]]))
      i := e
    else if c == '&' && entityLike cs i then
      let j := (cs.extract i hi).findIdx? (· == ';') |>.getD 0
      let src := slice cs i (i + j + 1)
      out := out.push (.text (Markdown.decodeEntity src) src)
      i := i + j + 1
    else if c == '*' || c == '_' || c == '~' then
      let n := runAt cs i c
      let before := if i == 0 then ' ' else cs[i - 1]!
      let after := cs[i + n]?.getD ' '
      let left := !isWs after && (!isPunct after || isWs before || isPunct before)
      let right := !isWs before && (!isPunct before || isWs after || isPunct after)
      let (canOpen, canClose) :=
        if c == '_' then (left && (!right || isPunct before), right && (!left || isPunct after))
        else (left, right)
      if c == '~' && n > 2 then out := out.push (.text (rep c n) (rep c n))
      else out := out.push (.delim c n canOpen canClose)
      i := i + n
    else if c == ' ' || c == '\n' then
      let m := runAt cs i ' '
      if cs[i + m]? == some '\n' && i + m < hi then
        let k := i + m + 1 + runAt cs (i + m + 1) ' '
        let value := if m ≥ 2 then Inline.hardBreak else .softBreak
        out := out.push (.node (.leaf value (slice cs i (min k hi))))
        i := min k hi
      else if c == '\n' then
        let k := i + 1 + runAt cs (i + 1) ' '
        out := out.push (.node (.leaf .softBreak (slice cs i (min k hi))))
        i := min k hi
      else
        out := out.push (.text (spaces m) (spaces m))
        i := i + m
    else
      out := out.push (.text c.toString c.toString)
      i := i + 1
  return out

/-- Match emphasis delimiters, as CommonMark's "process emphasis" does. -/
partial def process (items : Array Piece) : Array Piece := Id.run do
  let mut xs := items
  let mut i := 0
  while i < xs.size do
    match xs[i]! with
    | .delim c n co true =>
      let mut found : Option Nat := none
      let mut j := i
      while j > 0 && found.isNone do
        j := j - 1
        match xs[j]! with
        | .delim c' n' true cl' =>
          let three := (cl' || co) && (n + n') % 3 == 0 && !(n % 3 == 0 && n' % 3 == 0)
          let tilde := c != '~' || n == n'
          if c' == c && !three && tilde then found := some j
        | _ => pure ()
      match found with
      | some o =>
        let .delim _ n' o' cl' := xs[o]! | i := i + 1
        let use := if c == '~' then n else if n ≥ 2 && n' ≥ 2 then 2 else 1
        let inner := finishPieces (xs.extract (o + 1) i)
        let values := inner.map nodeValue
        let value := if c == '~' then Inline.strike values else if use == 2 then .strong values else .emphasis values
        let mark := rep c use
        let left := if n' > use then #[Piece.delim c (n' - use) o' cl'] else #[]
        let right := if n > use then #[Piece.delim c (n - use) co true] else #[]
        let node := Piece.node (.wrap value mark mark inner)
        xs := xs.extract 0 o ++ left ++ #[node] ++ right ++ xs.extract (i + 1) xs.size
        i := o + left.size + 1
      | none => i := i + 1
    | _ => i := i + 1
  return xs

/-- Turn pieces into nodes. Unmatched delimiters become text, and neighbouring text is joined. -/
partial def finishPieces (pieces : Array Piece) : Array PNode := Id.run do
  let mut out : Array PNode := #[]
  let mut text : Array (String × String) := #[]
  for p in pieces do
    let piece : Option (String × String) := match p with
      | .text v s => some (v, s)
      | .delim c n _ _ => some (rep c n, rep c n)
      | .node _ => none
    match piece, p with
    | some (v, s), _ => text := text.push (v, s)
    | none, .node n =>
      if !text.isEmpty then out := out.push (.text text)
      text := #[]
      out := out.push n
    | none, _ => pure ()
  if !text.isEmpty then out := out.push (.text text)
  return out

partial def nodeValue : PNode → Inline
  | .leaf v _ => v
  | .text segs => .text (String.join (segs.toList.map (·.1)))
  | .wrap v _ _ _ => v
end

/-- Layouts for parsed nodes. A node spelled the default way in its place gets `dflt`. -/
partial def layoutsOf (ctx : Ctx) (nodes : Array PNode) (start last : Bool) : Array Layout := Id.run do
  let values := nodes.map nodeValue
  let mut out := #[]
  for i in [0:nodes.size] do
    let atStart := if i == 0 then start else isBreak values[i - 1]!
    let atEnd := if i + 1 == nodes.size then last else isBreak values[i + 1]!
    out := out.push <| match nodes[i]! with
      | .leaf v src => if defaultInline ctx v atStart atEnd (linkAt values (i + 1)) == src then .dflt else .node #[src] #[]
      | .text segs => Id.run do
        let value := String.join (segs.toList.map (·.1))
        let pieces := escapePieces ctx value atStart atEnd (linkAt values (i + 1))
        let mut spellings : Array Spelling := #[]
        let mut pos := 0
        for (v, src) in segs do
          let n := v.length
          if String.join (pieces.extract pos (pos + n)).toList != src then
            spellings := match spellings.back? with
              | some sp => if sp.start + sp.length == pos then spellings.pop.push { sp with length := sp.length + n, source := sp.source ++ src }
                else spellings.push ⟨pos, n, src⟩
              | none => spellings.push ⟨pos, n, src⟩
          pos := pos + n
        return if spellings.isEmpty then .dflt else .spell spellings
      | .wrap v o c children =>
        -- An autolink's text is written as it is, so it needs no layout of its own.
        if o == "<" || o == "" then Layout.node #[o, c] #[]
        else Layout.mk #[o, c] (defaultDelims v) (layoutsOf ctx children false false)
  return out

def parseInlines (ctx : Ctx) (s : String) (start last : Bool) : Array Inline × Array Layout :=
  let cs := s.toList.toArray
  let nodes := finishPieces (process (scan ctx.refs cs 0 cs.size ctx.inLink))
  (nodes.map nodeValue, layoutsOf ctx nodes start last)

/-! ### Printing inline content with a layout -/

private def delimsFit (refs : Refs) : Inline → String → String → Bool
  | .emphasis _, o, c => o == c && (o == "*" || o == "_")
  | .strong _, o, c => o == c && (o == "**" || o == "__")
  | .strike _, o, c => o == c && (o == "~~" || o == "~")
  | .link url "" #[.text shown], "<", ">" =>
    !shown.any (fun c => isWs c || c == '<' || c == '>') && (url == shown || url == "mailto:" ++ shown)
  | .link url "" #[.text shown], "", "" =>
    let cs := shown.toList.toArray
    bareUrl cs 0 cs.size == some (url, cs.size)
  | .link url title xs, o, c => o == "[" && (fitsTail url title c || fitsRef url title xs c)
  | .image url title xs, o, c => o == "![" && (fitsTail url title c || fitsRef url title xs c)
  | _, _, _ => false
where
  fitsTail (url title c : String) : Bool :=
    let cs := c.toList.toArray
    cs[0]? == some ']' && (linkTail cs 1 cs.size == some (url, title, cs.size))
  /-- `]`, `][]` or `][label]`, for a label that still names this destination and title. -/
  fitsRef (url title : String) (xs : Array Inline) (c : String) : Bool :=
    let label := if c == "]" || c == "][]" then String.join (xs.toList.map Inline.plain)
      else if c.startsWith "][" && c.endsWith "]" then ((c.drop 2).dropEnd 1).toString else ""
    !label.contains ']' && refs.find label == some (url, title)

mutual
/-- Print inline content, using each part of the layout that still spells the same value. -/
partial def printInline (ctx : Ctx) (x : Inline) (l : Layout) (start last : Bool) (beforeLink := false) :
    String :=
  match x, l with
  | _, .dflt => defaultInline ctx x start last beforeLink
  | .emphasis xs, .node ts cs | .strong xs, .node ts cs | .strike xs, .node ts cs
  | .link _ _ xs, .node ts cs | .image _ _ xs, .node ts cs =>
    let o := ts.getD 0 ""
    let c := ts.getD 1 ""
    if delimsFit ctx.refs x o c && (o == "<" || o == "") then
      o ++ String.join (xs.toList.map Inline.plain) ++ c
    else
    let (o, c) := if delimsFit ctx.refs x o c then (o, c) else ((defaultDelims x)[0]!, (defaultDelims x)[1]!)
    let inner := match x with | .link .. => { ctx with inLink := true } | _ => ctx
    o ++ printInlines inner xs cs false false ++ c
  | .text v, .spell sps =>
    -- Spellings are used only if the text still reads as this value.
    let pieces := sps.foldl (init := escapePieces ctx v start last beforeLink) fun ps sp =>
      if sp.start + sp.length ≤ ps.size && sp.length > 0 then
        (ps.extract 0 sp.start).push sp.source ++ Array.replicate (sp.length - 1) "" ++ ps.extract (sp.start + sp.length) ps.size
      else ps
    let src := String.join pieces.toList
    if (parseInlines ctx src start last).1 == #[x] then src else defaultInline ctx x start last beforeLink
  | _, .spell _ => defaultInline ctx x start last beforeLink
  | _, .node ts _ =>
    -- A leaf's spelling is used only if it still reads as this value.
    let src := ts.getD 0 ""
    if (parseInlines ctx src start last).1 == #[x] then src else defaultInline ctx x start last beforeLink
/-- Print inline content with its layout. If the parts no longer fit together, print it the default way. -/
partial def printInlines (ctx : Ctx) (xs : Array Inline) (ls : Array Layout) (start last : Bool) : String :=
  let out := printEach ctx xs ls start last
  if ls.isEmpty || (parseInlines ctx out start last).1 == xs then out else defaultInlines ctx xs start last
partial def printEach (ctx : Ctx) (xs : Array Inline) (ls : Array Layout) (start last : Bool) : String :=
  Id.run do
    let mut out := ""
    for i in [0:xs.size] do
      let atStart := if i == 0 then start else isBreak xs[i - 1]!
      let atEnd := if i + 1 == xs.size then last else isBreak xs[i + 1]!
      out := out ++ printInline ctx xs[i]! (ls.getD i .dflt) atStart atEnd (linkAt xs (i + 1))
    return out
end

/-! ### Blocks -/

def fenceOf (body info : String) : String :=
  let c := if info.contains '`' then '~' else '`'
  let (longest, _) := body.foldl (init := (0, 0)) fun (longest, run) ch =>
    if ch == c then (max longest (run + 1), run + 1) else if ch == '\n' then (longest, 0) else (longest, run)
  rep c (max 3 (longest + 1))

def isThematic (line : String) : Bool :=
  let t := line.toList.filter (· != ' ')
  leadingSpaces line < 4 && t.length ≥ 3 &&
    (t.all (· == '-') || t.all (· == '*') || t.all (· == '_'))

/-- `#`s at the start of a heading line: the level, if this is a heading. -/
def atxLevel (line : String) : Option Nat :=
  let n := (line.toList.takeWhile (· == '#')).length
  if n ≥ 1 && n ≤ 6 && (line.length == n || line.toList[n]? == some ' ') then some n else none

/-- A fence that opens a code block: its character, its length and its info text. -/
def fenceOpen (line : String) : Option (Char × Nat × String) :=
  let cs := line.toList.toArray
  match cs[0]? with
  | some c =>
    if c != '`' && c != '~' then none else
    let n := runAt cs 0 c
    let info := slice cs n cs.size
    if n < 3 || (c == '`' && info.contains '`') then none else some (c, n, info)
  | none => none

def fenceCloses (c : Char) (n : Nat) (line : String) : Bool :=
  let m := (line.toList.takeWhile (· == c)).length
  m ≥ n && (line.toList.drop m).all (· == ' ')

/-- A list item marker: the marker with its spaces, whether it is ordered with its number and
delimiter, and the rest of the line. -/
def listMarker (line : String) : Option (String × Option (Nat × Char) × Char × String) :=
  let cs := line.toList.toArray
  -- A marker may be indented by up to three spaces; the indent is part of the marker.
  let ind := runAt cs 0 ' '
  if ind > 3 then none else
  let (len, ordered, ch) : Nat × Option (Nat × Char) × Char :=
    match cs[ind]? with
    | some '-' | some '+' | some '*' => (1, none, cs[ind]!)
    | _ =>
      let d := ((cs.toList.drop ind).takeWhile Char.isDigit).length
      if d ≥ 1 && d ≤ 9 && (cs[ind + d]? == some '.' || cs[ind + d]? == some ')') then
        (d + 1, some ((slice cs ind (ind + d)).toNat!, cs[ind + d]!), cs[ind + d]!)
      else (0, none, ' ')
  if len == 0 then none else
  let len := ind + len
  let sp := runAt cs len ' '
  if sp == 0 || sp > 4 || len + sp ≥ cs.size then none else
  some (slice cs 0 (len + sp), ordered, ch, slice cs (len + sp) cs.size)

def isTableSep (line : String) : Bool :=
  let cells := (line.trimAscii.toString.dropPrefix "|").toString.dropSuffix "|" |>.toString.splitOn "|"
  line.contains '-' && cells.all fun c =>
    let t := c.trimAscii.toString
    let core := (t.dropPrefix ":").toString.dropSuffix ":" |>.toString
    !core.isEmpty && core.all (· == '-')

/-- Lines that end a paragraph without a blank line. -/
def interrupts (line : String) : Bool :=
  (fenceOpen line).isSome || (atxLevel line).isSome || isThematic line || line.startsWith ">" ||
    match listMarker line with
    | some (_, none, _, _) => true
    | some (_, some (1, _), _, _) => true
    | _ => false

/-- Split a table row into its cells, with the text between them. -/
def splitRow (line : String) : Array String × Array String := Id.run do
  let cs := line.toList.toArray
  let mut cuts : Array Nat := #[]
  let mut i := 0
  while i < cs.size do
    if cs[i]! == '\\' then i := i + 2
    else
      if cs[i]! == '|' then cuts := cuts.push i
      i := i + 1
  let lead := cs[0]? == some '|'
  let trail := cs.size > 0 && cs[cs.size - 1]! == '|' && cuts.size > (if lead then 1 else 0)
  -- Cell `k` lies between boundary `k` and boundary `k + 1`; a missing outer pipe is a boundary too.
  let boundaries : Array Int := (if lead then #[] else #[-1]) ++ cuts.map (Int.ofNat ·) ++
    (if trail then #[] else #[Int.ofNat cs.size])
  let bounds := (boundaries.extract 0 (boundaries.size - 1)).map fun b => (b + 1).toNat
  let ends := (boundaries.extract 1 boundaries.size).map (·.toNat)
  -- Each cell's text without its outer spaces, and the pieces between cells.
  let mut cells : Array String := #[]
  let mut pieces : Array String := #[]
  let mut prevEnd := 0
  for k in [0:min bounds.size ends.size] do
    let a := bounds[k]!
    let b := ends[k]!
    if a > b then continue
    let raw := slice cs a b
    let l := (raw.toList.takeWhile (· == ' ')).length
    let r := if l == raw.length then 0 else (raw.toList.reverse.takeWhile (· == ' ')).length
    pieces := pieces.push (slice cs prevEnd (a + l))
    cells := cells.push (slice cs (a + l) (b - r))
    prevEnd := b - r
  pieces := pieces.push (slice cs prevEnd cs.size)
  return (cells, pieces)

def defaultRowPieces (n : Nat) : Array String :=
  if n == 0 then #["|"] else #["| "] ++ Array.replicate (n - 1) " | " ++ #[" |"]

/-- Put a prefix before each line, as list items and quotes do. -/
def prefixLines (text : String) (prefixes : Nat → String → String) : String :=
  String.intercalate "\n" ((text.splitOn "\n").zipIdx.map fun (line, i) => prefixes i line ++ line)

def diagramInfo (variation : String) : String :=
  if variation.isEmpty then "penrose" else "penrose variation=" ++ variation

/-- A fenced block's info text and body, if the block prints as a fence. -/
def fenced : Block → Option (String × String)
  | .code info body => some (info, body)
  | .diagram "" "" substance variation => some (diagramInfo variation, substance)
  | .define (.macros s) => some ("latex-macros", s)
  | .define (.domain s) => some ("penrose-domain", s)
  | .define (.style s) => some ("penrose-style", s)
  | .dataset name columns rows => some ("dataset name=" ++ name, Data.datasetBody columns rows)
  | .chart kind dataset x y title => some ("chart", Data.chartBody kind dataset x y title)
  | .include url => some ("include", Data.includeBody url)
  | _ => none

def defaultBullet := "- "

def itemMarker (ordered : Option Nat) (i : Nat) : String :=
  match ordered with
  | some start => toString (start + i) ++ ". "
  | none => defaultBullet

def taskBox : Option Bool → String
  | none => ""
  | some true => "[x] "
  | some false => "[ ] "

def taskFits (checked : Option Bool) (tok : String) : Bool :=
  match checked with
  | none => tok.isEmpty
  | some true => tok.startsWith "[x]" || tok.startsWith "[X]"
  | some false => tok.startsWith "[ ]"

mutual
/-- Print one block. `none` means this block cannot be written as Markdown. -/
partial def printBlock (refs : Refs) (b : Block) (l : Layout) : Option String :=
  match b with
  | .paragraph xs =>
    some (l.tok 0 "" ++ printInlines { refs } xs (childrenOf l) true true ++ l.tok 1 "")
  | .heading level xs =>
    if level == 0 || level > 6 then none else
    let under := l.tok 2 ""
    let underChar := if level == 1 then '=' else '-'
    if level ≤ 2 && !under.trimAscii.isEmpty && under.trimAsciiEnd.toString.all (· == underChar) then
      -- A heading underlined with `=` or `-`.
      some (printInlines { refs } xs (childrenOf l) true true ++ "\n" ++ under)
    else
    let opener := l.tok 0 (rep '#' level ++ " ")
    let opener := if atxLevel opener == some level then opener else rep '#' level ++ " "
    some (opener ++ printInlines { refs } xs (childrenOf l) false true ++ l.tok 1 "")
  | .rule => let t := l.tok 0 "---"; some (if isThematic t then t else "---")
  | .hole name => some ("[[" ++ name ++ "]]")
  | .raw s => some s
  | .quote xs => do
    let inner ← printDoc refs xs (l.child 0) "\n\n" false
    some (prefixLines inner fun i line =>
      let d := if isBlank line then ">" else "> "
      let t := l.tok i d
      if (t.startsWith ">" && t.all (fun c => c == '>' || c == ' ')) || (t.isEmpty && !isBlank line) then t else d)
  | .list start tight items => do
    let sep := if tight then "\n" else "\n\n"
    let mut out := ""
    for (item, i) in items.zipIdx do
      let il := l.child i
      let d := itemMarker start i
      let marker := il.tok 0 d
      let marker := match listMarker (marker ++ "x"), start with
        | some (_, none, _, _), none => if i == 0 || marker.take 1 == (out.take 1) then marker else d
        | some (_, some (n, _), _, _), some s => if i > 0 || n == s then marker else d
        | _, _ => d
      let task := il.tok 1 (taskBox item.checked)
      let task := if taskFits item.checked task then task else taskBox item.checked
      let inner ← printDoc refs item.blocks (il.child 0) sep false
      let width := marker.length
      let text := prefixLines inner fun k line =>
        if k == 0 then marker ++ task
        else il.tok (k + 1) (if isBlank line then "" else spaces width)
      out := out ++ (if i == 0 then "" else l.tok (items.size + i) sep) ++ text
    some out
  | .table head rows => do
    let n := head.size
    let row := fun (cells : Array (Array Inline)) (rl : Layout) => Id.run do
      let pieces := defaultRowPieces cells.size
      let mut out := rl.tok 0 pieces[0]!
      for (cell, k) in cells.zipIdx do
        out := out ++ printInlines { table := true, refs } cell (childrenOf (rl.child k)) false false ++
          rl.tok (k + 1) pieces[k + 1]!
      return out
    let sepDefault := String.join ((defaultRowPieces n).toList.zipIdx.map fun (p, k) =>
      p ++ (if k < n then "---" else ""))
    let sep := l.tok 0 sepDefault
    let sep := if isTableSep sep && (splitRow sep).1.size == n then sep else sepDefault
    let lines := #[row head (l.child 0), sep] ++ rows.zipIdx.map fun (r, k) => row r (l.child (k + 1))
    some (String.intercalate "\n" lines.toList)
  | .code "" body =>
    if l.tok 3 "" == "indented" && !body.isEmpty && body.endsWith "\n" then
      some (prefixLines (body.dropEnd 1).toString fun _ line => if line.isEmpty then "" else "    ")
    else printFence refs (.code "" body) l
  | b => printFence refs b l

partial def printFence (_refs : Refs) (b : Block) (l : Layout) : Option String := do
    let (info, body) ← fenced b
    -- A dataset's or chart's own spelling, if it still reads as this block.
    let spelled := l.tok 4 ""
    let body := if !spelled.isEmpty && Data.fenced info spelled == some b then spelled else body
    let d := fenceOf body info
    let o := l.tok 0 d
    let c := l.tok 2 d
    let ok := (fenceOpen (o ++ info)).isSome && o.all (· == o.front) && fenceCloses o.front o.length c
    let (o, c) := if ok then (o, c) else (d, d)
    let body := if body.isEmpty || body.endsWith "\n" then body else body ++ "\n"
    some (o ++ l.tok 1 "" ++ info ++ "\n" ++ body ++ c)

/-- Print blocks: the text before them, the separators between them and the text after them. -/
partial def printDoc (refs : Refs) (bs : Array Block) (l : Layout) (sep : String) (final : Bool) : Option String := do
  if bs.isEmpty then return l.tok 0 "" ++ l.tok 1 ""
  let mut out := l.tok 0 ""
  let mut before : Option (Block × String) := none
  for (b, i) in bs.zipIdx do
    if i > 0 then
      let t := l.tok (i + 1) sep
      out := out ++ (if keptBetween t then t else sep)
    let text ← printBlock refs b (l.child i)
    -- A list straight after a list of its kind would read back as one list with it, unless its marker
    -- differs. Lists put side by side by composing a document have no markers of their own to differ by.
    let text ← match before, b with
      | some (.list none _ _, was), .list none _ items =>
        if was.take 1 == text.take 1 then
          let other := if (text.take 1).toString == "*" then "- " else "* "
          printBlock refs b (.node #[] (items.map fun _ => .node #[other] #[]))
        else pure text
      | some (.list (some _) _ _, was), .list (some start) _ items =>
        let delimiter := fun (t : String) => (t.dropWhile Char.isDigit).take 1
        if delimiter was == delimiter text then
          let other := if (delimiter text).toString == ")" then ". " else ") "
          printBlock refs b (.node #[] (items.zipIdx.map fun (_, k) => .node #[toString (start + k) ++ other] #[]))
        else pure text
      | _, _ => pure text
    before := some (b, text)
    out := out ++ text
  return out ++ l.tok 1 (if final then "\n" else "")

partial def childrenOf : Layout → Array Layout
  | .node _ cs => cs
  | _ => #[]
end

/-! ### Parsing blocks -/

structure Parsed where
  block : Block
  layout : Layout
  /-- The lines it was read from: `lo` to `hi`, not including `hi`. -/
  lo : Nat
  hi : Nat
  deriving Inhabited

/-- The line after a paragraph that ends at `j`, if it would continue the paragraph lazily. -/
def lazyAfter (lines : Array String) (j : Nat) : Bool :=
  match lines[j]? with
  | some line => !isBlank line && !interrupts line && (listMarker line).isNone
  | none => false

/-- The first blank line from `j`, or the end. -/
def nextBlank (lines : Array String) (j : Nat) : Nat := Id.run do
  let mut k := j
  while k < lines.size && !isBlank lines[k]! do k := k + 1
  return k

mutual
partial def parseBlockAt (refs : Refs) (lines : Array String) (i : Nat) : Parsed := Id.run do
  let line := lines[i]!
  let raw := fun (hi : Nat) => Parsed.mk (.raw (String.intercalate "\n" (lines.extract i hi).toList)) .dflt i hi
  if let some (c, n, info) := fenceOpen line then
    let close := (List.range (lines.size - i - 1)).find? fun k => fenceCloses c n lines[i + 1 + k]!
    match close with
    | none => return raw lines.size
    | some k =>
      let e := i + 1 + k
      let body := String.join ((lines.extract (i + 1) e).toList.map (· ++ "\n"))
      let trimmed := info.trimAsciiStart.toString
      let gap := (info.take (info.length - trimmed.length)).toString
      let info := trimmed.trimAsciiEnd.toString
      let block := match (info.splitOn " ").head? with
        | some "penrose" =>
          let variation := (((info.splitOn " ").drop 1).filterMap fun w => match w.splitOn "=" with
            | ["variation", v] => some v
            | _ => none).head?.getD ""
          Block.diagram "" "" body variation
        | some "latex-macros" => .define (.macros body)
        | some "penrose-domain" => .define (.domain body)
        | some "penrose-style" => .define (.style body)
        | some "dataset" | some "chart" | some "include" => (Data.fenced info body).getD (.code info body)
        | _ => .code info body
      let d := fenceOf body info
      -- CSV and chart settings can be spelled several ways; keep the spelling if it is not the default.
      let spelled := match block with
        | .dataset .. | .chart .. | .include .. => if (fenced block).map (·.2) == some body then "" else body
        | _ => ""
      let layout := if spelled.isEmpty then Layout.mk #[rep c n, gap, lines[e]!] #[d, "", d] #[]
        else Layout.node #[rep c n, gap, lines[e]!, "", spelled] #[]
      return checked refs lines i (e + 1) ⟨block, layout, i, e + 1⟩
  else if let some level := atxLevel line then
    let rest := (line.drop level).toString
    let afterSpace := rest.trimAsciiStart.toString
    let openLen := level + (rest.length - afterSpace.length)
    -- An optional closing run of `#`s.
    let content := afterSpace.trimAsciiEnd.toString
    let withoutClose := String.ofList (content.toList.reverse.dropWhile (· == (Char.ofNat 35))).reverse
    let (content, closer) :=
      if withoutClose.length < content.length && (withoutClose.isEmpty || withoutClose.endsWith " ") then
        let c := withoutClose.trimAsciiEnd.toString
        (c, (line.drop (openLen + c.length)).toString)
      else (content, (line.drop (openLen + content.length)).toString)
    let (xs, ls) := parseInlines { refs } content false true
    let layout := Layout.mk #[(line.take openLen).toString, closer] #[rep '#' level ++ " ", ""] ls
    return checked refs lines i (i + 1) ⟨.heading level xs, layout, i, i + 1⟩
  else if isThematic line then
    return checked refs lines i (i + 1) ⟨.rule, Layout.mk #[line] #["---"] #[], i, i + 1⟩
  else if line.startsWith ">" then
    -- A line without `>` that continues a paragraph belongs to the quote too.
    let mut j := i
    while j < lines.size && (lines[j]!.startsWith ">" ||
        (lazyAfter lines j && !isBlank ((lines[j - 1]!.dropWhile (· == '>')).toString))) do
      j := j + 1
    let prefixes := (lines.extract i j).map fun l =>
      if l.startsWith "> " then "> " else if l.startsWith ">" then ">" else ""
    let inner := (lines.extract i j).zipIdx.map fun (l, k) => (l.drop prefixes[k]!.length).toString
    let (bs, dl) := parseDoc refs inner false
    let defaults := (inner.map fun l => if isBlank l then ">" else "> ")
    return checked refs lines i j ⟨.quote bs, Layout.mk prefixes defaults #[dl], i, j⟩
  else if let some (marker, ordered, ch, _) := listMarker line then
    return parseList refs lines i marker ordered ch
  else if line.contains '|' && i + 1 < lines.size && isTableSep lines[i + 1]! then
    let (head, headPieces) := splitRow line
    let sep := lines[i + 1]!
    if (splitRow sep).1.size != head.size then return raw (nextBlank lines i)
    let mut j := i + 2
    while j < lines.size && !isBlank lines[j]! && !interrupts lines[j]! do j := j + 1
    -- Every row has the header's number of cells: extra cells are dropped, with their text kept in the
    -- last piece of the layout, and missing cells are empty, printed as nothing.
    let n := head.size
    let rowOf := fun (cells : Array String) (pieces : Array String) => Id.run do
      let m := cells.size
      let (cells, pieces) : Array String × Array String :=
        if m > n then
          let rest := String.join ((List.range (m - n)).map fun k => pieces[n + k]! ++ cells[n + k]!) ++ pieces[m]!
          (cells.extract 0 n, pieces.extract 0 n ++ #[rest])
        else if m < n then
          (cells ++ Array.replicate (n - m) "", pieces.extract 0 m ++ Array.replicate (n - m) "" ++ #[pieces[m]!])
        else (cells, pieces)
      let parsed : Array (Array Inline × Array Layout) := cells.map fun c => parseInlines { table := true, refs } c false false
      return ((parsed.map (·.1) : Array (Array Inline)), Layout.mk pieces (defaultRowPieces n)
        (parsed.map fun (_, ls) => Layout.mk #[] #[] ls))
    let (hv, hl) := rowOf head headPieces
    let rows := (lines.extract (i + 2) j).map fun l => let (c, p) := splitRow l; rowOf c p
    let sepDefault := String.join ((defaultRowPieces head.size).toList.zipIdx.map fun (p, k) =>
      p ++ (if k < head.size then "---" else ""))
    let layout := Layout.mk #[sep] #[sepDefault] (#[hl] ++ rows.map (·.2))
    return checked refs lines i j ⟨.table hv (rows.map (·.1)), layout, i, j⟩
  else if leadingSpaces line ≥ 4 then
    let mut j := i
    while j < lines.size && (isBlank lines[j]! || leadingSpaces lines[j]! ≥ 4) do j := j + 1
    while j > i + 1 && isBlank lines[j - 1]! do j := j - 1
    let body := String.join ((lines.extract i j).toList.map fun l => (l.drop 4).toString ++ "\n")
    let d := fenceOf body ""
    return checked refs lines i j ⟨.code "" body, .node #[d, "", d, "indented"] #[], i, j⟩
  else if line.startsWith "[" && (line.splitOn "]:").length > 1 then
    return raw (nextBlank lines i)
  else
    -- A paragraph, up to a blank line or a line that starts another block.
    let mut j := i + 1
    let mut setext := false
    while j < lines.size && !isBlank lines[j]! && !setext do
      let t := lines[j]!.trimAscii.toString
      if leadingSpaces lines[j]! < 4 && (t.all (· == '=') || t.all (· == '-')) then setext := true
      else if interrupts lines[j]! then break
      else j := j + 1
    -- `---` under a paragraph is a heading, not a rule.
    if setext then
      let under := lines[j]!
      let level := if under.trimAscii.toString.front == '=' then 1 else 2
      let content := String.intercalate "\n" (lines.extract i j).toList
      let (xs, ls) := parseInlines { refs } content true true
      let layout := Layout.node #["", "", under] ls
      return checked refs lines i (j + 1) ⟨.heading level xs, layout, i, j + 1⟩
    else
      let text := String.intercalate "\n" (lines.extract i j).toList
      if text.trimAscii.toString == "" then return raw j
      let lead := (text.toList.takeWhile (· == ' ')).length
      let trail := (text.toList.reverse.takeWhile (fun c => c == ' ' || c == '\t')).length
      let body := ((text.drop lead).dropEnd trail).toString
      let (xs, ls) := parseInlines { refs } body true true
      let block := match xs with
        | #[.hole n] => Block.hole n
        | _ => .paragraph xs
      let layout := match block with
        | .hole _ => .dflt
        | _ => Layout.mk #[spaces lead, (text.drop (text.length - trail)).toString] #["", ""] ls
      return checked refs lines i j ⟨block, layout, i, j⟩

partial def parseList (refs : Refs) (lines : Array String) (i : Nat) (_marker0 : String)
    (ordered0 : Option (Nat × Char)) (ch : Char) : Parsed := Id.run do
  let mut items : Array (Item Block) := #[]
  let mut itemLayouts : Array Layout := #[]
  let mut seps : Array String := #[]
  let mut tight := true
  let mut j := i
  let mut last := i
  repeat
    let some (marker, ordered, c, first) := listMarker lines[j]! | break
    if c != ch || ordered.isSome != ordered0.isSome then break
    let width := marker.length
    -- The item's lines: indented continuation lines and blank lines.
    let mut k := j + 1
    while k < lines.size && (isBlank lines[k]! || leadingSpaces lines[k]! ≥ width ||
        (lazyAfter lines k && !isBlank lines[k - 1]!)) do k := k + 1
    let mut e := k
    while e > j + 1 && isBlank lines[e - 1]! do e := e - 1
    let (task, firstText) :=
      if first.startsWith "[ ] " || first.startsWith "[x] " || first.startsWith "[X] " then
        let afterBox := (first.drop 3).toString
        let sp := (afterBox.toList.takeWhile (· == ' ')).length
        ((first.take (3 + sp)).toString, (afterBox.drop sp).toString)
      else ("", first)
    let checked : Option Bool := if task.isEmpty then none else some (!task.startsWith "[ ]")
    let rest := (lines.extract (j + 1) e).map fun l =>
      if isBlank l then (l, "") else if leadingSpaces l ≥ width then ((l.take width).toString, (l.drop width).toString)
      else ("", l)
    let (bs, dl) := parseDoc refs (#[firstText] ++ rest.map (·.2)) false
    -- Blocks in an item with a blank line between them make the list loose. A default layout's
    -- separators are blank lines.
    let between := match dl with
      | .node ts _ => ts.extract 2 ts.size
      | _ => Array.replicate (bs.size - 1) "\n\n"
    for t in between do
      if t != "\n" then tight := false
    let contDefaults := rest.map fun (_, l) => if isBlank l then "" else spaces width
    itemLayouts := itemLayouts.push
      (Layout.mk (#[marker, task] ++ rest.map (·.1)) (#[itemMarker (ordered0.map (·.1)) items.size, taskBox checked] ++ contDefaults) #[dl])
    items := items.push ⟨checked, bs⟩
    last := e
    -- The next item, after any blank lines.
    let mut n := e
    while n < lines.size && isBlank lines[n]! do n := n + 1
    let continues := match lines[n]?.bind listMarker with
      | some (_, o, c, _) => c == ch && o.isSome == ordered0.isSome
      | none => false
    if continues then
      let gap := "\n" ++ String.join ((lines.extract e n).toList.map (· ++ "\n"))
      if n > e then tight := false
      seps := seps.push gap
      j := n
    else break
  -- Separators between items come after the items' own layouts.
  let sep := if tight then "\n" else "\n\n"
  let between := seps.extract 0 (items.size - 1)
  let layout := Layout.mk (Array.replicate items.size "" ++ #[""] ++ between)
    (Array.replicate items.size "" ++ #[""] ++ Array.replicate between.size sep) itemLayouts
  -- Tokens at index `items.size + i` hold the separator before item `i`.
  let layout := match layout with
    | .node ts cs => Layout.node (ts.extract 0 items.size ++ #[""] ++ between) cs
    | l => l
  return checked refs lines i last ⟨.list (ordered0.map (·.1)) tight items, layout, i, last⟩

/-- Keep a parsed block only if it prints back as exactly the lines it came from. -/
partial def checked (refs : Refs) (lines : Array String) (lo hi : Nat) (p : Parsed) : Parsed :=
  let source := String.intercalate "\n" (lines.extract lo hi).toList
  if printBlock refs p.block p.layout == some source then p else ⟨.raw source, .dflt, lo, hi⟩

/-- Parse lines into blocks, with the text before, between and after them as the layout's tokens. -/
partial def parseDoc (refs : Refs) (lines : Array String) (final : Bool) : Array Block × Layout := Id.run do
  let mut parsed : Array Parsed := #[]
  let mut i := 0
  while i < lines.size do
    if isBlank lines[i]! then i := i + 1
    -- At the top, definitions are skipped like blank lines, and kept in the layout, where they can start
    -- the document or follow a blank line or another definition, but not continue a paragraph.
    else if final && (refDef lines[i]!).isSome && (i == 0 || isBlank lines[i - 1]! || (refDef lines[i - 1]!).isSome) then
      i := i + 1
    else
      let p := parseBlockAt refs lines i
      parsed := parsed.push p
      i := max p.hi (i + 1)
  if parsed.isEmpty then
    return (#[], Layout.mk #[String.intercalate "\n" lines.toList, ""] #["", ""] #[])
  let lo := parsed[0]!.lo
  let before := String.join ((lines.extract 0 lo).toList.map (· ++ "\n"))
  let hi := parsed[parsed.size - 1]!.hi
  let after := if hi ≥ lines.size then "" else "\n" ++ String.intercalate "\n" (lines.extract hi lines.size).toList
  let seps := (List.range (parsed.size - 1)).toArray.map fun k =>
    "\n" ++ String.join ((lines.extract parsed[k]!.hi parsed[k + 1]!.lo).toList.map (· ++ "\n"))
  let tokens := #[before, after] ++ seps
  let defaults := #["", if final then "\n" else ""] ++ seps.map fun _ => "\n\n"
  return (parsed.map (·.block), Layout.mk tokens defaults (parsed.map (·.layout)))
end

/-! ### The format -/

/-- A Markdown file as one raw block. Stated directly, so that `unraw (raw s) = some s` holds by `rfl`. -/
def rawValue (s : String) : Value :=
  .seq #[.ctor "Pudding.Block.raw" #[("source", .str s)]]

def unrawValue : Value → Option String
  | .seq #[.ctor "Pudding.Block.raw" #[("source", .str s)]] => some s
  | _ => none

/-- The definitions a document's layout keeps, between and around its blocks. -/
def layoutRefs (l : Layout) : Refs :=
  match l with
  | .node ts _ => refsIn ("\n".intercalate ts.toList)
  | _ => #[]

/-- Parse a document. Which lines are definitions does not depend on them, so a first pass finds them and
a second reads the links that use them. -/
def parse (s : String) : Array Block × Layout :=
  let lines := (s.splitOn "\n").toArray
  let refs := layoutRefs (parseDoc #[] lines true).2
  parseDoc refs lines true

def print (bs : Array Block) (l : Layout) : Option String := printDoc (layoutRefs l) bs l "\n\n" true

/-- Markdown files. Both format laws hold, whatever the parser above does. -/
def format : Format Value (Option Layout) :=
  Format.checked
    (fun s => let (bs, l) := parse s; (encode bs, l))
    (fun v l => match (decode v : Option (Array Block)) with
      | some bs => print bs l
      | none => none)
    (fun _ => .dflt) rawValue unrawValue (fun _ => rfl)

end MarkdownFormat

namespace YamlFormat

open MarkdownFormat (Layout spaces slice)

def mapName := "Yaml.map"
def nullValue : Value := .ctor "Yaml.null" #[]
def floatValue (t : String) : Value := .ctor "Yaml.float" #[("text", .str t)]
def boolValue (b : Bool) : Value := .ctor (if b then "Bool.true" else "Bool.false") #[]

/-! ### Scalars -/

def isDigitStr (s : String) : Bool := !s.isEmpty && s.all Char.isDigit

/-- What a plain scalar means, by YAML 1.2's core schema. -/
def resolve (s : String) : Value :=
  if s.isEmpty || s == "~" || s == "null" || s == "Null" || s == "NULL" then nullValue
  else if s == "true" || s == "True" || s == "TRUE" then boolValue true
  else if s == "false" || s == "False" || s == "FALSE" then boolValue false
  else
    let unsigned := if s.startsWith "-" || s.startsWith "+" then (s.drop 1).toString else s
    let neg := s.startsWith "-"
    if isDigitStr unsigned then .int (if neg then -(unsigned.toNat! : Int) else unsigned.toNat!)
    else if s.startsWith "0x" && s.length > 2 && (s.drop 2).all Char.isHexDigit then
      .int ((s.drop 2).foldl (fun n c => n * 16 + (if c.isDigit then c.toNat - 48 else c.toLower.toNat - 87)) 0 : Nat)
    else if s.startsWith "0o" && s.length > 2 && (s.drop 2).all (fun c => c ≥ '0' && c ≤ '7') then
      .int ((s.drop 2).foldl (fun n c => n * 8 + (c.toNat - 48)) 0 : Nat)
    else
      let isFloat := Id.run do
        let t := unsigned
        if t == ".inf" || t == ".Inf" || t == ".INF" then return true
        if s == ".nan" || s == ".NaN" || s == ".NAN" then return true
        let (mant, ex) := match t.splitOn "e" with
          | [m, e] => (m, some e)
          | _ => match t.splitOn "E" with
            | [m, e] => (m, some e)
            | _ => (t, none)
        let mantOk := match mant.splitOn "." with
          | [a, b] => (a.all Char.isDigit) && (b.all Char.isDigit) && !(a.isEmpty && b.isEmpty)
          | [a] => isDigitStr a && ex.isSome
          | _ => false
        let exOk := match ex with
          | none => true
          | some e => isDigitStr ((e.dropWhile (fun c => c == '-' || c == '+')).toString) &&
              (e.takeWhile (fun c => c == '-' || c == '+')).positions.length ≤ 1
        return mantOk && exOk
      if isFloat then floatValue s else .str s

def indicators := "-?:,[]{}#&*!|>'\"%@`"

/-- Whether a string can be written plain and read back as the same string. -/
def plainOk (s : String) (inFlow : Bool) : Bool :=
  !s.isEmpty && resolve s == .str s && !indicators.toList.contains s.front && s.front != ' ' &&
    s.back != ' ' && s.back != ':' && (s.splitOn ": ").length == 1 && (s.splitOn " #").length == 1 &&
    s.toList.all (fun c => c.toNat ≥ 32 && c != '\x7f') &&
    (!inFlow || !s.toList.any (fun c => ",[]{}".toList.contains c))

def doubleQuote (s : String) : String :=
  "\"" ++ String.join (s.toList.map fun c =>
    if c == '"' then "\\\"" else if c == '\\' then "\\\\" else if c == '\n' then "\\n"
    else if c == '\t' then "\\t" else if c.toNat < 32 then s!"\\x{String.ofList (Nat.toDigits 16 c.toNat)}"
    else c.toString) ++ "\""

/-- A scalar the default way. -/
def defaultScalar (v : Value) (inFlow : Bool) : Option String :=
  match v with
  | .str s => some (if plainOk s inFlow then s else doubleQuote s)
  | .int n => some (toString n)
  | .ctor "Bool.true" #[] => some "true"
  | .ctor "Bool.false" #[] => some "false"
  | .ctor "Yaml.null" #[] => some "null"
  | .ctor "Yaml.float" #[("text", .str t)] => if resolve t == v then some t else none
  | _ => none

/-- Read a quoted scalar starting at `i`: its value and where it ends. -/
def quoted (cs : Array Char) (i : Nat) : Option (String × Nat) := Id.run do
  let q := cs[i]!
  let mut out := ""
  let mut j := i + 1
  while j < cs.size do
    let c := cs[j]!
    if q == '\'' then
      if c == '\'' then
        if cs[j + 1]? == some '\'' then
          out := out.push '\''
          j := j + 2
        else return some (out, j + 1)
      else
        out := out.push c
        j := j + 1
    else
      if c == '"' then return some (out, j + 1)
      if c == '\\' then
        match cs[j + 1]? with
        | some 'n' => out := out.push '\n'
        | some 't' => out := out.push '\t'
        | some '\\' => out := out.push '\\'
        | some '"' => out := out.push '"'
        | some '/' => out := out.push '/'
        | some '0' => out := out.push '\x00'
        | some ' ' => out := out.push ' '
        | _ => return none
        j := j + 2
      else
        out := out.push c
        j := j + 1
  return none

/-! ### Flow collections on one line -/

mutual
/-- A flow value at `i`: the value and where it ends. -/
partial def flowValue (cs : Array Char) (i : Nat) : Option (Value × Nat) := do
  let i := skipSpaces cs i
  match cs[i]? with
  | some '[' =>
    let mut items := #[]
    let mut j := skipSpaces cs (i + 1)
    if cs[j]? == some ']' then return (.seq #[], j + 1)
    repeat
      let (v, k) ← flowValue cs j
      items := items.push v
      let k := skipSpaces cs k
      match cs[k]? with
      | some ',' => j := skipSpaces cs (k + 1)
      | some ']' => return (.seq items, k + 1)
      | _ => none
    none
  | some '{' =>
    let mut entries : Array (String × Value) := #[]
    let mut j := skipSpaces cs (i + 1)
    if cs[j]? == some '}' then return (.ctor mapName #[], j + 1)
    repeat
      let (key, k) ← flowKey cs j
      let k := skipSpaces cs k
      if cs[k]? != some ':' then none
      let (v, k) ← flowValue cs (k + 1)
      entries := entries.push (key, v)
      let k := skipSpaces cs k
      match cs[k]? with
      | some ',' => j := skipSpaces cs (k + 1)
      | some '}' =>
        let sorted := entries.qsort (·.1 < ·.1)
        if (sorted.toList.map (·.1)).eraseDups.length != sorted.size then none
        return (.ctor mapName sorted, k + 1)
      | _ => none
    none
  | some '"' | some '\'' => do
    let (s, k) ← quoted cs i
    return (.str s, k)
  | _ =>
    let mut k := i
    while k < cs.size && !",[]{}".contains cs[k]! && !(cs[k]! == ':' && (cs[k + 1]?.all (· == ' '))) &&
        !(cs[k]! == '#' && k > 0 && cs[k - 1]! == ' ') do k := k + 1
    let text := (slice cs i k).trimAsciiEnd.toString
    if text.isEmpty || "&*!|>%@`?".contains text.front then none
    return (resolve text, k)
partial def flowKey (cs : Array Char) (i : Nat) : Option (String × Nat) := do
  match cs[i]? with
  | some '"' | some '\'' => quoted cs i
  | _ =>
    let mut k := i
    while k < cs.size && !",[]{}:".contains cs[k]! do k := k + 1
    let text := (slice cs i k).trimAsciiEnd.toString
    if text.isEmpty then none
    return (text, k)
partial def skipSpaces (cs : Array Char) (i : Nat) : Nat :=
  if cs[i]? == some ' ' then skipSpaces cs (i + 1) else i
end

/-- A flow value the default way. -/
partial def defaultFlow (v : Value) : Option String :=
  match v with
  | .seq xs => do return "[" ++ ", ".intercalate (← xs.toList.mapM defaultFlow) ++ "]"
  | .ctor "Yaml.map" args => do
    let parts ← args.toList.mapM fun (k, w) => do return keyText k ++ ": " ++ (← defaultFlow w)
    return "{" ++ ", ".intercalate parts ++ "}"
  | v => defaultScalar v true
where
  keyText (k : String) : String := if plainOk k true then k else doubleQuote k

/-! ### Block structure

A mapping's layout is `node keys entries`, with the keys in their written order. An entry's layout is
`node #[gap, key, colon, trailing] #[value]`: the comment and blank lines before it, the key as written,
everything from the colon to the value (including the line break and indentation before a nested block),
and the comment after an inline value. A sequence item's layout is `node #[gap, dash] #[value]`. -/

def indentOf (line : String) : Nat := (line.toList.takeWhile (· == ' ')).length
def isGap (line : String) : Bool :=
  let t := line.trimAscii.toString
  t.isEmpty || t.startsWith "#"
def gapText (lines : Array String) (a b : Nat) : String :=
  String.join ((lines.extract a b).toList.map (· ++ "\n"))
def trailingSpaces (s : String) : Nat := (s.toList.reverse.takeWhile (· == ' ')).length
def isDash (rest : String) : Bool := rest.startsWith "- " || rest == "-"

/-- A line's key, if it starts a mapping entry at column `c`: the key, its spelling, and the rest of
the line after the colon. -/
def entryKey (line : String) (c : Nat) : Option (String × String × String) := do
  let cs := line.toList.toArray
  if indentOf line != c then none
  match cs[c]? with
  | some '"' | some '\'' =>
    let (k, e) ← quoted cs c
    if cs[e]? != some ':' || !(cs[e + 1]?.all (· == ' ')) then none
    return (k, slice cs c e, slice cs (e + 1) cs.size)
  | some ch =>
    if "?[]{}#&*!|>%@`,'\"".contains ch then none
    if ch == '-' && (cs[c + 1]?.all (· == ' ')) then none
    let mut j := c
    while j < cs.size && !(cs[j]! == ':' && (cs[j + 1]?.all (· == ' '))) do
      if cs[j]! == '#' && j > c && cs[j - 1]! == ' ' then none
      j := j + 1
    if j ≥ cs.size then none
    let key := (slice cs c j).trimAsciiEnd.toString
    if key.isEmpty || key.length != j - c then none
    return (key, key, slice cs (j + 1) cs.size)
  | none => none

/-- An inline value with an optional comment: the value, its spelling, and the text after it. -/
def inlineValue (rest : String) : Option (Value × String × String) := do
  let cs := rest.toList.toArray
  let (v, e) ← match cs[0]? with
    | some '[' | some '{' => flowValue cs 0
    | some '"' | some '\'' => do let (s, e) ← quoted cs 0; pure (Value.str s, e)
    | some c =>
      if "&*!|>%@`?#".contains c || isDash rest then none else
      let mut k := 0
      while k < cs.size && !(cs[k]! == '#' && k > 0 && cs[k - 1]! == ' ') do k := k + 1
      let text := (slice cs 0 k).trimAsciiEnd.toString
      if (text.splitOn ": ").length > 1 || text.endsWith ":" || text.contains '\t' then none
      pure (resolve text, text.length)
    | none => none
  let after := slice cs e cs.size
  if !(after.trimAscii.isEmpty || (after.startsWith " " && after.trimAscii.toString.startsWith "#")) then none
  return (v, slice cs 0 e, after)

/-- Gap lines from `j`: blank lines and comments. -/
partial def gapFrom (lines : Array String) (j : Nat) : Nat :=
  if j < lines.size && isGap lines[j]! then gapFrom lines (j + 1) else j

/-- Fold the lines of a `>` block scalar, without its indentation: a line break between two lines of
text is a space, blank lines between them are line breaks, and lines indented further keep their
breaks. -/
def fold (body : Array String) : String := Id.run do
  let more := fun (l : String) => l.startsWith " " || l.startsWith "\t"
  let mut out := ""
  let mut prev : Option String := none
  let mut blanks := 0
  for l in body do
    if l.isEmpty then blanks := blanks + 1; continue
    match prev with
    | none => out := String.join (List.replicate blanks "\n") ++ l
    | some p =>
      let kept := more p || more l
      let breaks := if kept then blanks + 1 else blanks
      out := out ++ (if breaks == 0 then " " else String.join (List.replicate breaks "\n")) ++ l
    prev := some l
    blanks := 0
  return out

/-- The lines of a folded scalar after its text changes from `old` to `new`: lines wholly before or after
the change stay as they are, and the lines the change touches become one line. `none` if that does not
fold to `new`. -/
def refold (body : Array String) (old new : String) : Option (Array String) := do
  let o := old.toList.toArray
  let n := new.toList.toArray
  let mut p := 0
  while p < o.size && p < n.size && o[p]! == n[p]! do p := p + 1
  let mut q := 0
  while q < o.size - p && q < n.size - p && o[o.size - 1 - q]! == n[n.size - 1 - q]! do q := q + 1
  -- Each line of text, with where it starts and ends in the old text.
  let mut spans : Array (Nat × Nat × Nat) := #[]
  for k in [0:body.size] do
    if body[k]!.isEmpty then continue
    let upTo := (fold (body.extract 0 (k + 1))).length
    spans := spans.push (k, upTo - body[k]!.length, upTo)
  let touched := spans.filter fun (_, a, b) => b ≥ p && a ≤ o.size - q
  let (first, a, _) ← touched[0]?
  let (last, _, b) ← touched.back?
  let middle := String.ofList (n.extract a (n.size - (o.size - b))).toList
  if middle.contains '\n' || middle.isEmpty || middle.startsWith " " || middle.startsWith "\t" then none
  let lines := body.extract 0 first ++ #[middle] ++ body.extract (last + 1) body.size
  if fold lines == new then some lines else none


mutual
/-- Parse the block node whose first line is `i`, at column `c`: its value, its layout and the first
line after it. -/
partial def block (lines : Array String) (i c : Nat) : Option (Value × Layout × Nat) := do
  let line := lines[i]!
  let rest := (line.drop c).toString
  if isDash rest then seqAt lines i c
  else if (entryKey line c).isSome then mapAt lines i c
  else
    let (v, spelling, after) ← inlineValue rest
    return (v, Layout.node #["scalar", spelling, after] #[], i + 1)

partial def mapAt (lines : Array String) (i c : Nat) : Option (Value × Layout × Nat) := do
  let mut entries : Array (String × Value) := #[]
  let mut keys : Array String := #[]
  let mut layouts : Array Layout := #[]
  let mut j := i
  repeat
    let g := gapFrom lines j
    if g ≥ lines.size || indentOf lines[g]! < c then break
    if indentOf lines[g]! > c then none
    let some (key, spelling, rest) := entryKey lines[g]! c | break
    if keys.contains key then none
    let (value, vl, colon, trailing, next) ← entryValue lines g c rest
    entries := entries.push (key, value)
    keys := keys.push key
    layouts := layouts.push (.node #[gapText lines j g, spelling, colon, trailing] #[vl])
    j := next
  if entries.isEmpty then none
  return (.ctor mapName (entries.qsort (·.1 < ·.1)), .node keys layouts, j)

/-- The value after `key:`. -/
partial def entryValue (lines : Array String) (g c : Nat) (rest : String) :
    Option (Value × Layout × String × String × Nat) := do
  let trimmed := rest.trimAscii.toString
  let sp := (rest.toList.takeWhile (· == ' ')).length
  if trimmed.isEmpty || trimmed.startsWith "#" then
    let k := gapFrom lines (g + 1)
    let nested := k < lines.size && (indentOf lines[k]! > c ||
      (indentOf lines[k]! == c && isDash (lines[k]!.drop c).toString))
    if nested then
      let col := indentOf lines[k]!
      let (v, l, next) ← block lines k col
      return (v, l, ":" ++ rest ++ "\n" ++ gapText lines (g + 1) k ++ spaces col, "", next)
    else return (nullValue, .node #["empty"] #[], ":" ++ rest, "", g + 1)
  else if trimmed.startsWith "|" then
    let (v, l, next) ← literal lines g c rest
    return (v, l, ":", "", next)
  else if trimmed.startsWith ">" then
    let (v, l, next) ← folded lines g c rest
    return (v, l, ":", "", next)
  else
    let (v, spelling, after) ← inlineValue (rest.drop sp).toString
    return (v, .node #["scalar", spelling] #[], ":" ++ spaces sp, after, g + 1)

/-- A folded block scalar `>` or `>-`, indented more than `c`. The layout keeps its lines, since many
spellings fold to the same text. -/
partial def folded (lines : Array String) (g c : Nat) (rest : String) : Option (Value × Layout × Nat) := do
  let header := rest.trimAscii.toString
  if header != ">" && header != ">-" then none
  let mut k := g + 1
  while k < lines.size && (lines[k]!.trimAscii.isEmpty || indentOf lines[k]! > c) do k := k + 1
  let some first := (lines.extract (g + 1) k).find? (!·.trimAscii.isEmpty) | none
  let ind := indentOf first
  while k > g + 1 && lines[k - 1]!.trimAscii.isEmpty && lines[k - 1]!.length ≤ ind do k := k - 1
  let body := lines.extract (g + 1) k
  if body.isEmpty then none
  if ind ≤ c || body.any (fun l => !l.isEmpty && indentOf l < ind) then none
  -- Blank lines inside must be empty, so that the layout's lines say exactly what they hold.
  if body.any (fun l => l.trimAscii.isEmpty && !l.isEmpty) then none
  let inner := body.map fun l => (l.drop ind).toString
  let text := fold inner
  let source := String.intercalate "\n" inner.toList
  return (.str (if header == ">" then text ++ "\n" else text), .node #["folded", rest, spaces ind, source] #[], k)

/-- A literal block scalar `|` or `|-`, indented more than `c`. -/
partial def literal (lines : Array String) (g c : Nat) (rest : String) : Option (Value × Layout × Nat) := do
  let header := rest.trimAscii.toString
  if header != "|" && header != "|-" then none
  let mut k := g + 1
  while k < lines.size && (lines[k]!.trimAscii.isEmpty || indentOf lines[k]! > c) do k := k + 1
  let some first := (lines.extract (g + 1) k).find? (!·.trimAscii.isEmpty) | none
  let ind := indentOf first
  -- Trailing lines with nothing past the indentation are not part of the text.
  while k > g + 1 && lines[k - 1]!.trimAscii.isEmpty && lines[k - 1]!.length ≤ ind do k := k - 1
  let body := lines.extract (g + 1) k
  if body.isEmpty then none
  if ind ≤ c || body.any (fun l => !l.isEmpty && indentOf l < ind) then none
  let text := String.intercalate "\n" (body.toList.map fun l => (l.drop ind).toString)
  return (.str (if header == "|" then text ++ "\n" else text), .node #["literal", rest, spaces ind] #[], k)

partial def seqAt (lines : Array String) (i c : Nat) : Option (Value × Layout × Nat) := do
  let mut items : Array Value := #[]
  let mut layouts : Array Layout := #[]
  let mut j := i
  repeat
    let g := gapFrom lines j
    if g ≥ lines.size || indentOf lines[g]! != c || !isDash (lines[g]!.drop c).toString then break
    let after := (lines[g]!.drop (c + 1)).toString
    let sp := (after.toList.takeWhile (· == ' ')).length
    let content := (after.drop sp).toString
    if content.isEmpty || content.startsWith "#" then
      let k := gapFrom lines (g + 1)
      if k < lines.size && indentOf lines[k]! > c then
        let col := indentOf lines[k]!
        let (v, l, next) ← block lines k col
        items := items.push v
        layouts := layouts.push (.node #[gapText lines j g, "-" ++ after ++ "\n" ++ gapText lines (g + 1) k ++ spaces col] #[l])
        j := next
      else
        items := items.push nullValue
        layouts := layouts.push (.node #[gapText lines j g, "-" ++ after] #[.node #["empty"] #[]])
        j := g + 1
    else
      -- The item starts on the dash's line: read it as if the dash were a space.
      let col := c + 1 + sp
      let (v, l, next) ← block (lines.set! g (spaces col ++ content)) g col
      items := items.push v
      layouts := layouts.push (.node #[gapText lines j g, "-" ++ spaces sp] #[l])
      j := next
  if items.isEmpty then none
  return (.seq items, .node #[] layouts, j)
end

/-! ### Printing -/

def nonEmptyCollection : Value → Bool
  | .ctor "Yaml.map" args => !args.isEmpty
  | .seq items => !items.isEmpty
  | _ => false

/-- An inline scalar or flow collection, using its old spelling if that still reads as the value. -/
private def respell (v : Value) (spelling : String) (inFlow : Bool) : Option String := do
  if (inlineValue spelling).map (·.1) == some v then return spelling
  if let .str s := v then
    if spelling.startsWith "\"" then return doubleQuote s
    if spelling.startsWith "'" && s.all (fun (c : Char) => decide (c.toNat ≥ 32)) then
      return "'" ++ s.replace "'" "''" ++ "'"
  (defaultScalar v inFlow).orElse fun _ => defaultFlow v

def printInline (v : Value) (l : Layout) (inFlow : Bool := false) : Option String :=
  match l with
  | .node #["scalar", spelling, after] #[] =>
    -- A scalar on its own line, with the comment after it.
    let text := (respell v spelling inFlow).getD ""
    let after := if after.isEmpty || (after.startsWith " " && after.trimAscii.toString.startsWith "#") then after else ""
    if text.isEmpty then none else some (text ++ after)
  | .node #["scalar", spelling] #[] => respell v spelling inFlow
  | _ => (defaultScalar v inFlow).orElse fun _ => defaultFlow v

mutual
/-- Print a block node at column `c`, without the indentation of its first line. -/
partial def printNode (v : Value) (l : Layout) (c : Nat) : Option String :=
  match v with
  | .ctor "Yaml.map" args => if args.isEmpty then some "{}" else printMap args l c
  | .seq items => if items.isEmpty then some "[]" else printSeq items l c
  | v => printInline v l

partial def printMap (args : Array (String × Value)) (l : Layout) (c : Nat) : Option String := do
  let (keys, children) := match l with
    | .node ks cs => (ks, cs)
    | _ => (#[], #[])
  let order := keys.filter (fun k => args.any (·.1 == k)) ++
    (args.map (·.1)).filter (fun k => !keys.contains k)
  let mut out := ""
  for (key, n) in order.zipIdx do
    let some (_, value) := args.find? (·.1 == key) | none
    let el := match keys.findIdx? (· == key) with
      | some idx => children.getD idx .dflt
      | none => .dflt
    let (gap, spelling, colon, trailing, vl) := match el with
      | .node #[gap, sp, colon, trailing] #[vl] => (gap, sp, colon, trailing, vl)
      | _ => ("", "", "", "", Layout.dflt)
    let keyText := if (entryKey (spelling ++ ":") 0).map (·.1) == some key then spelling
      else if (entryKey (key ++ ":") 0).map (·.1) == some key then key else doubleQuote key
    out := out ++ (if n == 0 then gap else "\n" ++ gap ++ spaces c) ++ keyText ++ (← printValue value vl colon trailing c)
  return out

/-- Everything after a key: the colon, the value and any comment. -/
partial def printValue (value : Value) (vl : Layout) (colon trailing : String) (c : Nat) : Option String := do
  match vl, value with
  | .node #["empty"] #[], .ctor "Yaml.null" #[] =>
    return if colon.startsWith ":" && !colon.contains '\n' then colon else ":"
  | .node #["literal", header, ind] #[], .str s =>
    let h := header.trimAscii.toString
    if !s.isEmpty && ((h == "|" && s.endsWith "\n") || (h == "|-" && !s.endsWith "\n")) &&
        !s.startsWith " " && ind.length > c then
      let body := if h == "|" then (s.dropEnd 1).toString else s
      if body.endsWith "\n" then return (": " ++ doubleQuote s) else
      return ":" ++ header ++ "\n" ++ "\n".intercalate ((body.splitOn "\n").map fun line =>
        if line.isEmpty then "" else ind ++ line)
    else return ": " ++ (← printInline value .dflt)
  | .node #["folded", header, ind, source] #[], .str s =>
    -- The lines as written, if they still fold to this text; otherwise the text, quoted.
    -- After an edit, only the lines the change touches are rewritten.
    let h := header.trimAscii.toString
    let lines := (source.splitOn "\n").toArray
    let text := fold lines
    let wanted := if h == ">" then (if s.endsWith "\n" then some (s.dropEnd 1).toString else none) else some s
    let lines := match wanted with
      | some w => if w == text then some lines else refold lines text w
      | none => none
    match lines with
    | some (lines : Array String) =>
      if ind.length > c then
        return ":" ++ header ++ "\n" ++ "\n".intercalate (lines.toList.map fun (line : String) =>
          if line.isEmpty then "" else ind ++ line)
      else return ": " ++ (← printInline value .dflt)
    | none => return ": " ++ (← printInline value .dflt)
  | .node #["scalar", _] #[], _ =>
    let text ← printInline value vl
    let colon := if colon.startsWith ":" && colon.length ≥ 2 && colon.all (fun ch => ch == ':' || ch == ' ') then colon else ": "
    let trailing := if trailing.isEmpty || (trailing.startsWith " " && trailing.trimAscii.toString.startsWith "#") then trailing else ""
    return colon ++ text ++ trailing
  | _, _ =>
    if nonEmptyCollection value then
      let col := if colon.startsWith ":" && colon.contains '\n' then trailingSpaces colon else c + 2
      let colon := if colon.startsWith ":" && colon.contains '\n' then colon else ":\n" ++ spaces col
      return colon ++ (← printNode value vl col)
    else return ": " ++ (← printInline value .dflt)

partial def printSeq (items : Array Value) (l : Layout) (c : Nat) : Option String := do
  let children := match l with | .node _ cs => cs | _ => #[]
  let mut out := ""
  for (item, n) in items.zipIdx do
    let (gap, dash, vl) := match children.getD n .dflt with
      | .node #[gap, dash] #[vl] => (gap, dash, vl)
      | _ => ("", "- ", Layout.dflt)
    let text ← match vl, item with
      | .node #["empty"] #[], .ctor "Yaml.null" #[] => some dash
      | _, _ =>
        if dash.startsWith "-" && dash.contains '\n' && nonEmptyCollection item then do
          let col := trailingSpaces dash
          pure (dash ++ (← printNode item vl col))
        else
          let dash := if dash.startsWith "-" && dash.length ≥ 2 && (dash.drop 1).all (· == ' ') then dash else "- "
          do pure (dash ++ (← printNode item vl (c + dash.length)))
    out := out ++ (if n == 0 then gap else "\n" ++ gap ++ spaces c) ++ text
  return out
end

/-! ### Documents -/

def parseDoc (s : String) : Option (Value × Layout) := do
  let lines := (s.splitOn "\n").toArray
  -- Tabs cannot indent, and only one document is supported.
  if lines.any (fun l => (l.toList.takeWhile (fun c => c == ' ' || c == '\t')).contains '\t') then none
  let markers := lines.filter fun l => l.startsWith "---" || l.startsWith "..."
  if markers.size > 1 || markers.any (· != "---") then none
  let mut k := gapFrom lines 0
  if lines[k]? == some "---" then k := gapFrom lines (k + 1)
  if k ≥ lines.size then return (nullValue, .node #[s, "", "empty"] #[])
  if indentOf lines[k]! != 0 then none
  let (v, l, next) ← block lines k 0
  let rest := lines.extract next lines.size
  if rest.any (fun line => !isGap line) then none
  let suffix := if next ≥ lines.size then "" else "\n" ++ "\n".intercalate rest.toList
  return (v, .node #[gapText lines 0 k, suffix] #[l])

def printDoc (v : Value) (l : Layout) : Option String := do
  match l with
  | .node #[s, "", "empty"] #[] => if v == nullValue then some s else return (← printNode v .dflt 0) ++ "\n"
  | .node #[pre, suffix] #[rl] => return pre ++ (← printNode v rl 0) ++ suffix
  | _ => return (← printNode v .dflt 0) ++ "\n"

def rawValue (s : String) : Value := .ctor "Yaml.raw" #[("source", .str s)]
def unrawValue : Value → Option String
  | .ctor "Yaml.raw" #[("source", .str s)] => some s
  | _ => none

/-- YAML files. Both format laws hold, whatever the parser does. -/
def format : Format Value (Option Layout) :=
  Format.checked
    (fun s => (parseDoc s).getD (nullValue, .node #["unparsed"] #[]))
    printDoc (fun _ => .dflt) rawValue unrawValue (fun _ => rfl)

end YamlFormat

namespace HtmlFormat

open MarkdownFormat (Layout slice)

structure Attribute where
  name : String
  value : Option String
  deriving Inhabited, BEq

inductive Node where
  | element (name : String) (attributes : Array Attribute) (children : Array Node)
  | text (value : String)
  | comment (value : String)
  | doctype (value : String)
  deriving Inhabited, BEq

structure Document where
  children : Array Node
  deriving Inhabited, BEq


mutual
def toAttribute : Attribute → Value
  | .mk a0 a1 => .ctor "Pudding.HtmlFormat.Attribute.mk" #[("name", encode a0), ("value", encode a1)]
def fromAttribute : Value → Option (Attribute)
  | .ctor "Pudding.HtmlFormat.Attribute.mk" #[("name", a0), ("value", a1)] => do return .mk (← decode a0) (← decode a1)
  | _ => none
end
instance : Wire (Attribute) := ⟨toAttribute, fromAttribute⟩


mutual
partial def toNode : Node → Value
  | .element a0 a1 a2 =>
    let _ : Wire Node := ⟨toNode, fromNode⟩
    .ctor "Pudding.HtmlFormat.Node.element" #[("attributes", encode a1), ("children", encode a2), ("name", encode a0)]
  | .text a0 =>
    let _ : Wire Node := ⟨toNode, fromNode⟩
    .ctor "Pudding.HtmlFormat.Node.text" #[("value", encode a0)]
  | .comment a0 =>
    let _ : Wire Node := ⟨toNode, fromNode⟩
    .ctor "Pudding.HtmlFormat.Node.comment" #[("value", encode a0)]
  | .doctype a0 =>
    let _ : Wire Node := ⟨toNode, fromNode⟩
    .ctor "Pudding.HtmlFormat.Node.doctype" #[("value", encode a0)]
partial def fromNode : Value → Option (Node)
  | .ctor "Pudding.HtmlFormat.Node.element" #[("attributes", a1), ("children", a2), ("name", a0)] => do
    let _ : Wire Node := ⟨toNode, fromNode⟩
    return .element (← decode a0) (← decode a1) (← decode a2)
  | .ctor "Pudding.HtmlFormat.Node.text" #[("value", a0)] => do
    let _ : Wire Node := ⟨toNode, fromNode⟩
    return .text (← decode a0)
  | .ctor "Pudding.HtmlFormat.Node.comment" #[("value", a0)] => do
    let _ : Wire Node := ⟨toNode, fromNode⟩
    return .comment (← decode a0)
  | .ctor "Pudding.HtmlFormat.Node.doctype" #[("value", a0)] => do
    let _ : Wire Node := ⟨toNode, fromNode⟩
    return .doctype (← decode a0)
  | _ => none
end
instance : Wire (Node) := ⟨toNode, fromNode⟩


mutual
def toDocument : Document → Value
  | .mk a0 => .ctor "Pudding.HtmlFormat.Document.mk" #[("children", encode a0)]
def fromDocument : Value → Option (Document)
  | .ctor "Pudding.HtmlFormat.Document.mk" #[("children", a0)] => do return .mk (← decode a0)
  | _ => none
end
instance : Wire (Document) := ⟨toDocument, fromDocument⟩

private def voidTag (name : String) : Bool :=
  ["area", "base", "br", "col", "embed", "hr", "img", "input", "link", "meta",
   "param", "source", "track", "wbr"].contains name

private def rawText (name : String) : Bool :=
  ["script", "style", "iframe", "xmp", "noembed", "noframes"].contains name

private def scan (s : Array Char) (start : Nat) (accept : Char → Bool) : Nat := Id.run do
  let mut i := start
  while i < s.size && accept s[i]! do i := i + 1
  return i

private def spaces (s : Array Char) (i : Nat) := scan s i Char.isWhitespace

private def entities (s : String) : String :=
  if s.contains '&' then MarkdownFormat.unescape (s.replace "\\" "\\\\") else s

private def spelling (s : String) : Layout :=
  if s.contains '&' || s.contains '<' || s.contains '"' || s.contains '\'' then .node #[s] #[]
  else .dflt

private def readAttribute (s : Array Char) (i k : Nat) : Option (Attribute × Layout × Nat) := do
  let j := scan s k fun c => !c.isWhitespace && !"=/>".contains c
  guard (j > k)
  let name := slice s k j
  let eq := spaces s j
  let before := slice s i k
  if s[eq]? != some '=' then return (⟨name, none⟩, .node #[before] #[], j)
  let a := spaces s (eq + 1)
  let c ← s[a]?
  let quoted := c == '"' || c == '\''
  let start := if quoted then a+1 else a
  let stop := scan s start fun x => if quoted then x != c else !x.isWhitespace && x != '>'
  guard (stop < s.size)
  let next := if quoted then stop+1 else stop
  let v := slice s start stop
  return (⟨name, some (entities v)⟩,
    .node #[before, slice s j a, slice s a start] #[spelling v], next)

private structure Children where
  nodes : Array Node := #[]
  layouts : Array Layout := #[]
  closeTag : String := ""
  next : Nat := 0
  deriving Inhabited

private def Children.add (cs : Children) (n : Node) (l := Layout.dflt) : Children :=
  { cs with nodes := cs.nodes.push n, layouts := cs.layouts.push l }

private def nameEnd (s : Array Char) (i : Nat) : Nat :=
  scan s i fun c => !c.isWhitespace && !"/>".contains c

private def tagStart (s : Array Char) (i : Nat) (parent : String) : Bool := Id.run do
  if s[i]? != some '<' then return false
  let some c := s[i+1]? | return false
  if rawText parent || parent == "title" || parent == "textarea" then
    return c == '/' && (slice s (i+2) (nameEnd s (i+2))).toLower == parent
  return c.isAlpha || c == '!' || c == '/'

private partial def readNodes (s : Array Char) (start : Nat) (parent : String)
    (depth : Nat) : Option Children := do
  guard (depth < 256)
  let mut result : Children := {}
  let mut i := start
  while i < s.size do
    if !tagStart s i parent then
      let beginText := i
      i := i+1
      while i < s.size && !tagStart s i parent do i := i+1
      let t := slice s beginText i
      result := if rawText parent then result.add (.text t)
        else result.add (.text (entities t)) (spelling t)
    else if s[i+1]? == some '/' then
      let j := nameEnd s (i+2)
      let k := spaces s j
      guard (!parent.isEmpty && s[k]? == some '>')
      if (slice s (i+2) j).toLower != parent then
        return { result with next := i } -- omitted end tag
      return { result with next := k+1, closeTag := slice s i (k+1) }
    else if slice s i (i+4) == "<!--" then
      let mut j := i+4
      while j < s.size && !(s[j]! == '-' && slice s j (j+3) == "-->") do j := j+1
      guard (j < s.size)
      result := result.add (.comment (slice s (i+4) j))
      i := j+3
    else if s[i+1]? == some '!' then
      guard ((slice s i (i+9)).toLower == "<!doctype")
      let j := scan s (i+9) (· != '>')
      guard (j < s.size)
      result := result.add (.doctype (slice s (i+9) j)) (.node #[slice s i (i+9)] #[])
      i := j+1
    else
      let j := nameEnd s (i+1)
      let original := slice s (i+1) j
      let name := original.toLower
      if parent == name && ["li", "p", "tr", "td", "th", "option"].contains name then
        return { result with next := i }
      i := j
      let mut attrs := #[]
      let mut layouts := #[]
      let mut suffix := ""
      repeat
        let k := spaces s i
        let c ← s[k]?
        if c == '>' || (c == '/' && s[k+1]? == some '>') then
          let stop := if c == '/' then k+2 else k+1
          suffix := slice s i stop
          i := stop
          break
        let (a, l, next) ← readAttribute s i k
        attrs := attrs.push a
        layouts := layouts.push l
        i := next
      let children ← if voidTag name || suffix.endsWith "/>" then pure ({ next := i } : Children)
        else readNodes s i name (depth+1)
      result := result.add (.element name attrs children.nodes)
        (.node #[original, suffix, children.closeTag] #[.node #[] layouts, .node #[] children.layouts])
      i := children.next
  return { result with next := i }

private def escape (s : String) (layout : Layout) (quote := "") : String := Id.run do
  let old := layout.tok 0 ""
  if !old.isEmpty && entities old == s then return old
  let text := (s.replace "&" "&amp;").replace "<" "&lt;"
  if quote == "\"" then return text.replace "\"" "&quot;"
  if quote == "'" then return text.replace "'" "&#39;"
  return text

private def printAttr (a : Attribute) (l : Layout) : String := Id.run do
  let key := l.tok 0 " " ++ a.name
  let some v := a.value | return key
  let q := l.tok 2 "\""
  let q := if q.isEmpty && (v.isEmpty || v.toList.any (fun c => c.isWhitespace || "'\"=>".contains c))
    then "\"" else q
  return key ++ l.tok 1 "=" ++ q ++ escape v (l.child 0) q ++ q

private partial def printNodes (nodes : Array Node) (l : Layout) (raw := false) : String := Id.run do
  let mut out := ""
  for n in nodes, i in [:nodes.size] do
    let layout := l.child i
    match n with
    | .comment v => out := out ++ "<!--" ++ v ++ "-->"
    | .doctype v => out := out ++ layout.tok 0 "<!DOCTYPE" ++ v ++ ">"
    | .text v => out := out ++ if raw then v else escape v layout
    | .element name attrs children =>
      let same := (layout.tok 0 "").toLower == name
      let tag := if same then layout.tok 0 name else name
      let suffix := if same then layout.tok 1 ">" else ">"
      let close := if same then layout.tok 2 "" else if voidTag name then "" else "</" ++ name ++ ">"
      out := out ++ "<" ++ tag
      for a in attrs, k in [:attrs.size] do
        out := out ++ printAttr a ((layout.child 0).child k)
      out := out ++ suffix ++ printNodes children (layout.child 1) (rawText name) ++ close
  return out

/-- The text of a tree that was put together, not read from a file: every tag and text in its plain
spelling. Unlike the format's `print` it does not ask that the text reads back as the same tree, which
two texts side by side would not. -/
def render (nodes : Array Node) : String := printNodes nodes .dflt

private def parse (s : String) : Value × Layout :=
  match readNodes s.toList.toArray 0 "" 0 with
  | some cs => (encode (Document.mk cs.nodes), .node #[] cs.layouts)
  | none => (.str "", .dflt)

private def print (v : Value) (l : Layout) : Option String := do
  let doc ← (decode v : Option Document)
  return printNodes doc.children l

def format : Format Value (Option Layout) :=
  Format.checked parse print (fun _ => .dflt)
    (fun s => .ctor "Html.raw" #[("source", .str s)])
    (fun | .ctor "Html.raw" #[("source", .str s)] => some s | _ => none) (fun _ => rfl)

end HtmlFormat

private partial def save (write : ValueView N → OptionT m N) (v : Value) : OptionT m N := do
  match v with
  | .str t => write (.str t)
  | .int n => write (.int n)
  | .seq xs => write (.seq (← xs.mapM (save write)))
  | .ctor name args => write (.ctor name (← args.mapM fun (k,x) => do pure (k,← save write x)))

private partial def readTree (read : N → OptionT m (ValueView N)) (h : N) : OptionT m Value := do
  match ← read h with
  | .str t => return .str t
  | .int n => return .int n
  | .seq xs => return .seq (← xs.mapM (readTree read))
  | .ctor name args => return .ctor name (← args.mapM fun (k,x) => do pure (k,← readTree read x))

private structure Cache (N : Type) [Ord N] where
  symbols : Std.TreeMap String N := ∅
  bytes : Std.TreeMap N UInt8 := ∅

private def run [MonadStateOf (Cache N) m] (s : Stdlib.Access (OptionT m) N σ)
    (put : FNode → OptionT m N) (plan input : N) : OptionT m N := do
  let index := fun i => put (fIndex i)
  let z ← index 0
  let u ← index 1
  let _ : Inhabited N := ⟨z⟩
  let ordered := fun (rows : List (N × N)) => do
    let table := Std.TreeMap.ofList (rows.map Prod.swap)
    guard (table.size == rows.length)
    let mut pos := z
    let mut xs := #[]
    for i in [:table.size] do
      if i > 0 then pos ← s.make [(z,pos)]
      let some x := table.get? pos | failure
      xs := xs.push x
    pure xs
  let #[kind,op,str,list,int,named,spec] ← ordered (← s.rows plan) | failure
  let some layout ← pageLayout? s index spec | failure
  let octets := fun (out : ByteArray) (xs : Array N) => do
    let mut data := out
    for x in xs do
      if let some b := (← getThe (Cache N)).bytes.get? x then
        data := data.push b
      else
        let bits ← ordered (← s.rows x)
        guard (bits.size == 8)
        let mut b : UInt8 := 0
        for bit in bits.reverse do
          guard (bit == u || bit == z)
          b := b * 2 + if bit == u then 1 else 0
        modifyThe (Cache N) fun c => { c with bytes := c.bytes.insert x b }
        data := data.push b
    pure data
  let text := fun h paged => do
    let data ← if paged then layout.foldPages s index ordered (fun _ => failure) h .empty octets
      else octets .empty (← ordered (← s.rows h))
    let some t := String.fromUTF8? data | failure
    pure t
  let read := decodeValue s index str list int named layout ordered text (fun _ => failure)
  let items := fun (xs : Array N) => record s put xs.toList
  let sym := fun key => do
    if let some h := (← getThe (Cache N)).symbols.get? key then return h
    let h ← symbol s put key
    modifyThe (Cache N) fun c => { c with symbols := c.symbols.insert key h }
    return h
  let string := fun (t : String) => do
    let bytes := t.toUTF8
    let body ← layout.packFrom s.make index items bytes.size fun i j => byteRecord s put (bytes.extract i j)
    s.make [(str,body)]
  let write := encodeValue s.make index items (layout.pack s.make index items) sym string list int named (fun _ => failure)
  -- Text conversions share the checked byte and paged string codecs.
  if kind == (← index 3) then
    if op == z then
      let #[haystack,needle] ← ordered (← s.rows input) | failure
      let q := (← text needle false).toLower
      return if q.isEmpty || (← text haystack false).toLower.contains q then u else z
    if op == u then return ← string (← text input false)
    if op == (← index 2) then
      let .str t ← read input | failure
      return ← sym t
    if op == (← index 3) then
      let some n := (← text input false).trimAscii.toString.toInt? | return z
      return ← write (.int n)
    let .str t ← read input | failure
    if op == (← index 4) then return ← string t.toUpper
    if op == (← index 5) then return ← string t.toLower
    if op == (← index 6) then return ← string t.trimAscii.toString
    failure
  let fmt ← if kind == z then pure MarkdownFormat.format
    else if kind == u then pure YamlFormat.format
    else if kind == (← index 2) then pure HtmlFormat.format else failure
  if op == z then
    let .str source ← read input | failure
    let (tree,style) := fmt.parse source
    record s put [← save write tree, ← save write (encode style)]
  else
    guard (op == u)
    let #[v,l] ← ordered (← s.rows input) | failure
    let tree ← readTree read v
    let style ← if l == z then pure (fmt.fresh tree) else do
      let some style := decode (α := Option MarkdownFormat.Layout) (← readTree read l) | failure
      pure style
    let some result := fmt.print tree style | failure
    string result

def applyFormat (s : Stdlib.Access m N σ) (put : FNode → m N) (plan input : N) : m (Option N) := do
  let access : Stdlib.Access (OptionT (StateT (Cache N) m)) N σ :=
    { openRows := fun h k => liftM (s.openRows h k), next := fun c => liftM (s.next c),
      make := fun rows => liftM (s.make rows), hit := s.hit,
      loaded := s.loaded.map fun read h key => liftM (read h key) }
  (run access (fun n => liftM (put n)) plan input).run.run' {}

end Source

private inductive RowMode where
  | direct
  | swap
  | witnessed


/-- A scheduler only transports independent applications. A job yields
    one collected relation or the first unanswered request in that row. -/
structure Scheduler (m : Type → Type) (N : Type) where
  width : Nat
  run : N → List (N × N) → m (List (Nat × N))

-- Read the usual small config once. Bound the scan so a large config
-- still uses indexed seeks. Never carry this view into another application.
private def configView (s : Stdlib.Access m N σ) (config : N) : m (Stdlib.Access m N σ) := do
  let mut cur ← s.openRows config none
  let mut rows := []
  for _ in [:7] do
    let some ((_,l,r),tail) ← s.next cur | do
      let entries := rows.reverse
      return {s with loaded := some fun h key => do
        if h == config then
          return some (match key with
            | none => entries
            | some k => entries.filter (·.2 == k))
        if let some read := s.loaded then return ← read h key
        return none}
    rows := (l,r) :: rows
    cur := tail
  return s

private def collectRow [MonadStateOf (Stack N) m]
    (eachAnswer : N → (N → m Bool) → m Bool) (left right : N) : m Bool :=
  eachAnswer right fun k =>
    eachAnswer left fun v => do pushFrameRow (v,k); return true

private inductive Builtin where
  | format | eval | bindFrame | direct | swap | witnessed
  | scan | walk | focus | eachFF | eachTF | eachTT | apply | collect | bindStream

private structure DispatchTable (N : Type) [BEq N] [Hashable N] where
  keys : Array N
  builtins : Std.HashMap N Builtin

private def buildDispatchTable [Hashable N] (put : FNode → m N) : m (DispatchTable N) := do
  let mut keys := Array.emptyWithCapacity 13
  for i in [:13] do
    keys := keys.push (← put (fIndex i))
  let mut builtins : Std.HashMap N Builtin := ∅
  let entries : List (FNode × Builtin) := [
    (scopeNode (scopeNode (scopeNode (scopeNode (scopeNode fZero)))), .format),
    (scopeKey, .eval),
    (scopeNode (scopeNode (scopeNode fOne)), .bindFrame),
    (fZero, .direct),
    (scopeNode fZero, .swap),
    (scopeNode (scopeNode fZero), .witnessed),
    (scopeNode (scopeNode scopeKey), .scan),
    (scopeNode scopeKey, .walk),
    (scopeNode (scopeNode (scopeNode fZero)), .focus),
    (fOne, .eachFF),
    (scopeNode fOne, .eachTF),
    (scopeNode (scopeNode fOne), .eachTT),
    (scopeNode (scopeNode (scopeNode (scopeNode fZero))), .apply),
    (scopeNode (scopeNode (scopeNode scopeKey)), .collect),
    (scopeNode (scopeNode (scopeNode (scopeNode fOne))), .bindStream)]
  for (node, tag) in entries do
    builtins := builtins.insert (← put node) tag
  return ⟨keys, builtins⟩

/-- An application pairs the argument with a callable graph. The graph
    binds a plan, an optional input projection and an optional output key. -/
private partial def dispatchCore [Hashable N] [MonadStateOf (Stack N) m]
    (s : Stdlib.Access m N σ) (put : FNode → m N) (table : DispatchTable N) (request : N ⊕ (N × N))
    (emit : Nat → N → m Bool) (fail : String → m Bool)
    (external : Option (N → N → N → m (Option N)) := none)
    (valueOnly : Bool := false)
    (first : Option (N → N → m (Option (Option N))) := none)
    (pool : Option (Scheduler m N) := none) : m Bool := do
  -- A continuation already supplies the two sides of the application.
  -- Materialize a request only when it crosses a graph boundary.
  let pair ← match request with
    | .inl h => s.singleton? h
    | .inr row => pure (some row)
  let some (input,program) := pair | return ← fail "expected one application"
  let some (config,cap) ← s.singleton? program | return ← fail "expected a callable node"
  let key := fun (i : Nat) => if h : i < table.keys.size then pure table.keys[i] else put (fIndex i)
  let fields ← configView s config
  let fieldOf := fun node (i : Nat) => do fields.fibre node (← key i)
  let oneOf? := fun node (i : Nat) (amb : String) => do optFibre fields fail node (← key i) amb
  let reqOf? := fun node (i : Nat) (err : String) => do reqFibre fields fail node (← key i) err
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
    dispatchCore s put table (.inr (arg,fn)) emit fail external valueOnly first pool
  let answer := emit 0
  let emit := fun tag value => do
    if let [callee] := next then
      if tag == 0 then
        -- A continuation can capture a projection of its caller's input.
        let mut argument := value
        for layout in ← fieldOf config 8 do
          let (some captured,_) ← (← s.projection layout) (s.fibre input) ∅ | return true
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
    let node ← match request with
      | .inl h => pure h
      | .inr row => s.make [row]
    unless ← emit 1 node do return false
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
      let (some rs,_) ← (← s.projection plan) (s.fibre args) ∅ | return ← emit 1 args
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
      let mut cache := ∅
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
    let mut cache := ∅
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
    let mut report : Option (N × N) := none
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
    else
      if let [spec] ← fieldOf config 4 then
        let some selector ← reqOf? spec 0 "missing scope selector" | return false
        let some mode ← reqOf? spec 1 "missing initial mode" | return false
        let some fields ← reqOf? spec 2 "missing field selector" | return false
        let some fallback ← reqOf? spec 3 "missing default selector" | return false
        let some rule ← reqOf? spec 4 "missing rule selector" | return false
        let env ← fieldOf spec 5
        match ← (if env.isEmpty then s.fibre input selector else pure env) with
        | [] => pure ()
        | [scope] => policy := some (scope,mode,fields,fallback,rule)
        | _ => return ← fail "ambiguous policy"
      if let [layout] ← fieldOf config 6 then
        let some mergedKey ← reqOf? layout 0 "missing merged field" | return false
        let some conflictsKey ← reqOf? layout 1 "missing conflicts field" | return false
        report := some (mergedKey, conflictsKey)
    let push := fun keyFound group (vs : Option (List N)) => do
      if let some project := unmatched then
        if vs.isSome then return true
        let cols := (keyFound,k) :: group
        let (some rs,_) ← project (pure ∘ s.hit cols) ∅ | return true
        return ← emit 0 (← s.make rs)
      match vs with
      | none => emit 1 keyFound
      | some values => emit 0 (← record s put [keyFound,← record s put values])
    let encodePaths := fun (paths : List (List N)) => do
      record s put (← paths.mapM (record s put))
    match ← grouped s family plan k byPair (if collect then none else some push) only policy with
    | .streamed more => return more
    | .built result =>
      match report with
      | none => emit 0 result
      | some (mergedKey, conflictsKey) =>
        emit 0 (← s.make [(result, mergedKey), (← key 0, conflictsKey)])
    | .missing paths =>
      let encoded ← encodePaths paths
      match report with
      | none => emit 1 encoded
      | some (_, conflictsKey) =>
        emit 0 (← s.make [(encoded, conflictsKey)])
  -- Core primitive 5: higher-order application, collection, and dependent bind streaming.
  let subRun : Run m N := fun req send =>
    dispatchCore s put table (.inl req) (fun tag v => do
      if tag == 0 then return ← send v
      discard <| emit tag v
      return false) fail external (pool := pool)
  let collect := fun (plan args : N) (literal : Option N) => do
    if let some h := literal then return ← emit 0 h
    -- A collection can explicitly close its rows over an empty grant
    -- scope. Its caller's continuation retains the original grants.
    let mut grants := external
    match ← fieldOf config 12 with
    | [] => pure ()
    | [scope] =>
      unless scope == (← key 0) do return ← fail "expected an empty grant scope"
      grants := none
    | _ => return ← fail "ambiguous grant scope"
    let eachAnswer := fun fn (yield : N → m Bool) => do
      dispatchCore s put table (.inr (args,fn)) (fun tag v => do
        if tag == 0 then return ← yield v
        failFrame tag v
        return false) fail grants (pool := pool)
    openFrame N
    -- Indexed collection preserves order and repeated answers.
    let specs ← fieldOf config 9
    -- Union a stream of relations without taking the Cartesian product
    -- of their keys and values. Keep the same failure frame as collection.
    if !(← fieldOf config 10).isEmpty then
      unless specs.isEmpty do return ← fail "conflicting collection layouts"
      discard <| eachAnswer plan fun relation => do
        for row in ← s.rows relation do pushFrameRow row
        return true
    else if !specs.isEmpty then
      discard <| eachAnswer plan fun v => do pushFrameRow (v,plan); return true
    else
      -- Keep both halves of each row together: the key may suppress the
      -- value, or emit several alternatives. Only siblings are independent.
      let width := if grants.isSome then 1 else (pool.map (·.width)).getD 1
      let mut cur ← s.openRows plan none
      repeat
        let mut batch := []
        for _ in [:width] do
          let some ((_,left,right),tail) ← s.next cur | break
          batch := (left,right) :: batch
          cur := tail
        if batch.isEmpty then break
        if let [(left,right)] := batch then
          let more ← collectRow eachAnswer left right
          if !more || width > 1 then break
          continue
        let some jobs := pool | return ← fail "missing scheduler"
        let answers ← jobs.run args batch.reverse
        for (tag,v) in answers do
          if tag != 0 then
            failFrame tag v
            break
          for row in ← s.rows v do pushFrameRow row
        if answers.any (·.1 != 0) then break
        unless answers.length == batch.length do return ← fail "incomplete collection batch"
        if batch.length < width then break
    let some result ← closeFrame N | return ← fail "missing collection"
    match result with
    | .error (tag,v) => emit tag v
    | .ok rows =>
      if specs.isEmpty then return ← emit 0 (← s.make rows)
      let [spec] := specs | return ← fail "ambiguous collection layout"
      let some t ← layout spec | return ← fail "invalid collection layout"
      emit 0 (← t.pack s.make key (fun xs => record s put xs.toList) (rows.reverse.map Prod.fst).toArray)
  let [plan] ← fieldOf config 0 | return ← fail "missing or ambiguous plan"
  let mut args := input
  let some layoutOpt ← oneOf? config 1 "ambiguous input layout" | return false
  if let some layout := layoutOpt then
    let (some rows,_) ← (← s.projection layout) (s.fibre input) ∅ | return ← emit 1 input
    args ← s.make rows
  let some output ← oneOf? config 2 "ambiguous output key" | return false
  if let some builtin := table.builtins[cap]? then
    match builtin with
    | .format =>
      let some result ← Source.applyFormat s put plan args | return true
      return ← emit 0 result
    | .eval => return ← evaluate plan args output
    | .bindFrame => return ← bindFrame plan args output
    | .direct => return ← projectRows .direct plan args output
    | .swap => return ← projectRows .swap plan args output
    | .witnessed => return ← projectRows .witnessed plan args output
    | .scan => return ← scan plan args output
    | .walk => return ← walk plan args output
    | .focus => return ← focus s put input config plan args output emit fail
    | .eachFF => return ← each false false plan args output
    | .eachTF => return ← each true false plan args output
    | .eachTT => return ← each true true plan args output
    | .apply =>
      if next.isEmpty && first.isSome then
        let some (arg,fn) ← s.singleton? args | return ← fail "expected one application"
        return ← tail arg fn
      return ← dispatchCore s put table (.inl args) emit fail external (pool := pool)
    | .collect => return ← collect plan args output
    | .bindStream => return ← bindStream s put subRun emit fail plan args
  if let some invoke := external then
    let some result ← invoke cap config args | return true
    return ← emit 0 result
  fail "No handler in scope for capability"

private def dispatch [Hashable N] (s : Stdlib.Access m N σ) (put : FNode → m N) (request : N)
    (emit : Nat → N → m Bool) (fail : String → m Bool)
    (external : Option (N → N → N → m (Option N)))
    (valueOnly : Bool := false)
    (first : Option (N → N → m (Option (Option N))) := none)
    (pool : Option (Scheduler m N) := none)
    (job : Option (N × N) := none) : m Bool := do
  -- Structural keys and capability nodes are constant within this invocation.
  -- Pre-populate a HashMap dispatch table and O(1) index key array once.
  let access : Stdlib.Access (StateT (Stack N) (StateT (List (FNode × N)) m)) N σ :=
    { openRows := fun h k => liftM (s.openRows h k), next := fun c => liftM (s.next c),
      make := fun rows => liftM (s.make rows), hit := s.hit,
      loaded := s.loaded.map fun read h key => liftM (read h key) }
  let constant : FNode → StateT (Stack N) (StateT (List (FNode × N)) m) N := fun n => do
    if let some h := (← getThe (List (FNode × N))).lookup n then return h
    let h ← liftM (put n)
    modifyThe (List (FNode × N)) ((n,h) :: ·)
    return h
  let ((table, _), consts) ← (buildDispatchTable (N := N) constant).run [] |>.run []
  if let some (left,right) := job then
    let run := collectRow (fun fn yield =>
      dispatchCore access constant table (.inr (request,fn)) (fun tag v => do
        if tag == 0 then return ← yield v
        failFrame tag v
        return false) (fun msg => liftM (fail msg))) left right
    let ((_,stack),_) ← run [.ok []] consts
    match stack with
    | [.error (tag,v)] => return ← emit tag v
    | [.ok rows] => return ← emit 0 (← s.make rows)
    | _ => return ← fail "missing collection"
  let run := dispatchCore access constant table (.inl request)
    (fun i v => liftM (emit i v)) (fun msg => liftM (fail msg))
    (external.map fun f a b c => liftM (f a b c)) valueOnly
    (first.map fun f a b => liftM (f a b))
    (pool.filter (·.width > 1) |>.map fun p => ⟨p.width,fun a rows => liftM (p.run a rows)⟩)
  return (← run [] consts).1.1

-- A worker runs the ordinary row operation with a fresh
-- frame stack. It cannot spawn more workers or acquire capability grants.
def collectJob [Hashable N] (s : Stdlib.Access m N σ) (put : FNode → m N) (args left right : N)
    (send : Nat → N → m Bool) (fail : String → m Bool) : m Bool := do
  dispatch s put args send fail none (job := some (left,right))

/-- Encode events only for consumers of the raw transport protocol. -/
def serve [Hashable N] (s : Stdlib.Access m N σ) (put : FNode → m N) (request : N)
    (send : N → m Bool) (fail : String → m Bool)
    (external : Option (N → N → N → m (Option N)) := none) (valueOnly : Bool := false)
    (pool : Option (Scheduler m N) := none) : m Bool :=
  dispatch s put request (fun i v => do send (← s.make [(v,← put (fIndex i))])) fail external valueOnly (pool := pool)

/-- A group command is a graph of two programs with separate capability scopes.
    Only the returned edit is eligible for conditional publication. -/
def groupStep [Hashable N] (s : Stdlib.Access m N σ) (put : FNode → m N)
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

def invoke [Hashable N] (s : Stdlib.Access IO N σ) (put : FNode → IO N) (request : N)
    (onResult : N → IO Bool)
    (external : Option (N → N → N → IO (Option N)) := none)
    (onMissing : Option (N → IO Unit) := none)
    (pool : Option (Scheduler IO N) := none) : IO Bool := do
  dispatch s put request (fun tag answer =>
    if tag == 0 then onResult answer
    else if tag == 3 then do
      let some report := onMissing | throw (IO.userError "unresolved graph request")
      report answer
      return false
    else throw (IO.userError "unresolved graph request"))
    (fun msg => throw (IO.userError msg)) external (pool := pool)

/-- Deliver one answer at a time. False means the consumer stopped early. -/
def query [Hashable N] (s : Stdlib.Access IO N σ) (put : FNode → IO N) (scope : N) (name : String)
    (input : N) (onResult : N → IO Bool)
    (external : Option (N → N → N → IO (Option N)) := none)
    (onMissing : Option (N → IO Unit) := none)
    (pool : Option (Scheduler IO N) := none) : IO Bool := do
  let program ← resolve s put scope name
  let request ← s.make [(input,program)]
  invoke s put request onResult external onMissing pool

/-- Supply a compare-exchange on a single head to the library's publication
    program. A stale predecessor produces no version. -/
def publishVersion [Hashable N] (s : Stdlib.Access IO N σ) (put : FNode → IO N) (lib input : N)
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
    match spec with
      | [] => do decode ByteArray.empty (← orderedFn (← remote.rows h))
      | [layout] => do
        let some t ← pageLayout? remote index layout | return ← failed "invalid page layout"
        t.foldPages remote index orderedFn failed h ByteArray.empty decode
      | _ => failed "invalid byte request"

  let positions := fun (rows : List (String × String)) => do
    let pairs ← rows.mapM fun (v,k) => do return (← address v,← address k)
    let some items := (← letters (max 8 pairs.length)).ordered? pairs | return ← failed "invalid byte positions"
    return items
  let appendBytes := fun (out : ByteArray) items => do
    let some bytes := (← letters 8).octets? items | return ← failed "expected a byte record"
    return out ++ bytes
  let appendBits := fun (out : ByteArray) (items : Array String) => do
    let zero ← index 0
    let one ← index 1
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
  match parts with
  | "transferable" :: boundary :: root :: scopes =>
    let dict ← letters 8
    let atom := fun h => (Store.parseCid? h).any fun (_,id) => encodingAtom dict id
    let ok ← transferable remote (← symbol remote intern "modality") (← symbol remote intern boundary)
      (← intern fOne) atom scopes root
    discard (send (if ok then "+" else "-"))
  | ["number",kind,h,rhs] =>
    unless kind == "nat" || kind == "int" do failed "invalid numeric type"
    let some n ← integer? (fun v => do ordered (← remote.rows v)) (← index 0) (← index 1) h (kind == "int")
      | failed "invalid bit record"
    if rhs == "value" then discard (send (toString n))
    else
      let some k := rhs.toInt? | failed "expected an integer"
      discard (send (if n < k then "-1" else if n == k then "0" else "1"))
  | ["bytes",data] => discard (send (← byteRecord remote intern (← bytesOf data)))
  | ["form",data] =>
    let some h ← formFields remote intern (← bytesOf data) | failed "invalid URL-encoded form"
    discard (send h)
  | "structuralBytes" :: h :: spec => discard (send (hex (← decodePaged h spec ordered appendBits)))
  | "octets" :: h :: spec => discard (send (hex (← decodePaged h spec positions appendBytes)))
  | ["value",mode,root,str,list,int,named,spec] =>
    let some layout ← pageLayout? remote index spec | failed "invalid layout"
    let read := fun {β} (positions : List (String × String) → Host (Array β))
        (append : ByteArray → Array β → Host ByteArray) h paged => do
      let bytes ← if paged then layout.foldPages remote index positions failed h ByteArray.empty append
        else do append .empty (← positions (← remote.rows h))
      let some value := String.fromUTF8? bytes | failed "invalid UTF-8"
      return value
    let text := if mode == "structural" then read ordered appendBits else read positions appendBytes
    let handles := if mode == "structural" then ordered else fun rows => do return (← positions rows).map Store.cid
    let mut seen : Std.HashSet String := ∅
    let mut stack := [root]
    while let h :: rest := stack do
      stack := rest
      if seen.contains h then continue
      seen := seen.insert h
      let (parts,children) ← match ← decodeValue remote index str list int named layout handles text failed h with
        | .str v => pure (["s",hex v.toUTF8],[])
        | .int n => pure (["i",toString n],[])
        | .seq xs => pure ("l" :: xs.toList,xs.toList)
        | .ctor name fields =>
          pure ("c" :: hex name.toUTF8 :: fields.toList.flatMap (fun (k,v) => [hex k.toUTF8,v]),
            fields.toList.map Prod.snd)
      unless ← send (String.intercalate " " (h :: parts)) do break
      stack := children ++ stack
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

private def workers (width : Nat) : Scheduler Host String where
  width := width
  run args rows := do
    let tickets ← rows.mapM fun (l,r) => ask s!"fork {args} {l} {r}"
    let mut results := []
    for ticket in tickets do
      let [kind,value] := (← ask ("join " ++ ticket)).splitOn " "
        | return ← failed "invalid job result"
      let some tag := kind.toNat? | return ← failed "invalid job tag"
      results := (tag,value) :: results
      if tag != 0 then break
    return results.reverse

set_option maxHeartbeats 600000 in
private def start (request : String) : Host Unit := do
  let send := fun h => do return (← ask ("result " ++ h)) == "+"
  if request.startsWith "job " then
    let [_,args,l,r] := request.splitOn " " | return ← failed "invalid job"
    discard <| collectJob remote intern args l r (fun i v => send s!"{i} {v}") failed
    return
  let mut request := request
  let mut pool := none
  if request.startsWith "parallel " then
    let _ :: width :: rest := request.splitOn " " | return ← failed "invalid scheduler"
    let some n := width.toNat? | return ← failed "invalid worker count"
    pool := some (workers n)
    request := String.intercalate " " rest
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
    let granted := request.startsWith "granted "
    if granted then request := (request.drop 8).toString
    let grants := if pool.isSome && !granted then none else some invoke
    if request.startsWith "first " then
      let observe := fun arg fn => do
        match ← ask s!"derive {arg} {fn}" with
        | "?" => return none
        | "-" => return some none
        | v => return some (some v)
      discard <| dispatch remote intern (request.drop 6).toString (fun i v => do
        discard (send (← remote.make [(v,← intern (fIndex i))]))
        return false) failed grants false (some observe) pool
      return
    let valueOnly := request.startsWith "value "
    let id := if valueOnly then (request.drop 6).toString else request
    discard (serve remote intern id send failed grants valueOnly pool)

private abbrev Replies := Std.HashMap String String
private initialize pending : IO.Ref (Std.TreeMap String (String → Reply × Replies)) ← IO.mkRef ∅

@[export graphlang_eval]
def eval (input : String) : IO String := do
  let token := (input.takeWhile (· != ' ')).toString
  let data := (input.drop (token.length+1)).toString
  let saved := (← pending.get).get? token
  pending.modify (·.erase token)
  if data.isEmpty then return "done"
  let (initial, replies) := match saved with
    | some resume => resume data
    | none => (start data (fun _ => .finish "done"), ∅)
  let mut current := initial
  let mut hits := 0
  repeat
    match current with
    | .memo action resume => current := resume (← action)
    | .later resume => current := resume ()
    | .finish status => return status
    | .ask request resume constant =>
      -- Only complete immutable reads marked by the owner can be replayed.
      -- Bound consecutive hits so cancellation can still reach a busy job.
      let reading := request.startsWith "open "
      if constant || (reading && hits < 64) then
        if let some h := replies[request]? then
          hits := hits + 1
          current := resume h
          continue
      pending.modify (·.insert token fun h =>
        if reading && h.startsWith "!" then
          let row := (h.drop 1).toString
          (resume row, if replies.size < 2048 then replies.insert request row else replies)
        else (resume h, if constant then replies.insert request h else replies))
      return request

end Graphlang.Wasm
