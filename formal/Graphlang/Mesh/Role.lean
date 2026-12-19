/-!
# Roles

Who may ask for what, and who may state what. A role lists patterns of paths its holders
may send goals to (`grants`), patterns they may state proofs on (`exports`), and what a
group holding the role must provide between them to be ready (`obligations`). An attachment
puts one account in one role, in one scope, under one instance name. Patterns may mention
the attachment's scope and instance.

Everything an account may do through roles comes from its own attachments: with none it
may do nothing, other accounts' attachments make no difference to it, and attaching more
never takes a permission away.

Source: robo1 `RoleDef`, `RoleAttachment`, `Broker.is_permitted`,
`Broker.is_export_permitted`, `Broker._resolve_role_obligations`.
-/

namespace Graphlang.Mesh.Role

/-- One segment against a pattern in which `*` stands for any run of characters. -/
def glob : List Char → List Char → Bool
  | [], [] => true
  | '*' :: ps, [] => glob ps []
  | '*' :: ps, c :: cs => glob ps (c :: cs) || glob ('*' :: ps) cs
  | p :: ps, c :: cs => p == c && glob ps cs
  | _, _ => false
termination_by ps cs => ps.length + cs.length

/-- A path against a pattern. A final `*` stands for whatever remains, if anything does. -/
def matchPath : List String → List String → Bool
  | [], [] => true
  | ["*"], _ :: _ => true
  | p :: ps, s :: ss => glob p.toList s.toList && matchPath ps ss
  | _, _ => false

def segments (s : String) : List String := (s.splitOn "/").filter (· != "")

structure RoleDef where
  grants : List String := []
  exports : List String := []
  obligations : List String := []
  /-- Patterns its holders may read and inspect without being able to invoke or state. -/
  views : List String := []

structure Attachment where
  account : String
  scope : String
  role : String
  inst : String
  deriving DecidableEq, Repr

/-- Where a role instance lives: `<scope>/role/<role>/<instance>`. -/
def Attachment.root (a : Attachment) : List String := [a.scope, "role", a.role, a.inst]

/-- A pattern as it reads for one attachment. A leading `/` means it is written from the
top; otherwise, for exports, it is below the role instance. -/
def expand (a : Attachment) (pat : String) : List String :=
  segments ((pat.replace "{scope}" a.scope).replace "{instance}" a.inst)

def exportPattern (a : Attachment) (pat : String) : List String :=
  if pat.startsWith "/" then expand a pat else a.root ++ expand a pat

/-- What one attachment lets its holder ask for: what its role grants, and any capability
in its scope whose manifest names the role. -/
def Attachment.grants (roles : String → Option RoleDef) (named : List String) (a : Attachment)
    (path : List String) : Bool :=
  ((roles a.role).any fun r => r.grants.any fun g => matchPath (expand a g) path) ||
    (path.head? == some a.scope && named.contains a.role)

/-- What one attachment lets its holder state: the role instance itself, and what the role
exports. -/
def Attachment.exports (roles : String → Option RoleDef) (a : Attachment) (path : List String) : Bool :=
  path == a.root || ((roles a.role).any fun r => r.exports.any fun e => matchPath (exportPattern a e) path)

variable (roles : String → Option RoleDef)

def mayAsk (atts : List Attachment) (named : List String) (account : String) (path : List String) : Bool :=
  atts.any fun a => a.account == account && a.grants roles named path

def mayState (atts : List Attachment) (account : String) (path : List String) : Bool :=
  atts.any fun a => a.account == account && a.exports roles path

variable {roles}

/-- A permission always comes from one of the account's own attachments. -/
theorem mayAsk_iff {atts : List Attachment} {named : List String} {account : String}
    {path : List String} :
    mayAsk roles atts named account path = true ↔
      ∃ a ∈ atts, a.account = account ∧ a.grants roles named path = true := by
  simp [mayAsk]

theorem mayState_iff {atts : List Attachment} {account : String} {path : List String} :
    mayState roles atts account path = true ↔
      ∃ a ∈ atts, a.account = account ∧ a.exports roles path = true := by
  simp [mayState]

/-- With no attachment, roles permit nothing. -/
theorem mayAsk_none {atts : List Attachment} {named : List String} {account : String}
    {path : List String} (h : ∀ a ∈ atts, a.account ≠ account) :
    mayAsk roles atts named account path = false := by
  cases hm : mayAsk roles atts named account path
  · rfl
  · obtain ⟨a, ha, hacc, _⟩ := mayAsk_iff.1 hm
    exact absurd hacc (h a ha)

theorem mayState_none {atts : List Attachment} {account : String} {path : List String}
    (h : ∀ a ∈ atts, a.account ≠ account) : mayState roles atts account path = false := by
  cases hm : mayState roles atts account path
  · rfl
  · obtain ⟨a, ha, hacc, _⟩ := mayState_iff.1 hm
    exact absurd hacc (h a ha)

/-- Other accounts' attachments make no difference. -/
theorem mayAsk_own (atts : List Attachment) (named : List String) (account : String)
    (path : List String) :
    mayAsk roles (atts.filter (·.account == account)) named account path =
      mayAsk roles atts named account path := by
  rw [Bool.eq_iff_iff, mayAsk_iff, mayAsk_iff]
  constructor
  · rintro ⟨a, ha, h⟩
    exact ⟨a, (List.mem_filter.1 ha).1, h⟩
  · rintro ⟨a, ha, hacc, h⟩
    exact ⟨a, List.mem_filter.2 ⟨ha, by simp [hacc]⟩, hacc, h⟩

/-- Attaching more never takes a permission away, and detaching never adds one. -/
theorem mayAsk_mono {atts atts' : List Attachment} (hsub : ∀ a ∈ atts, a ∈ atts')
    {named : List String} {account : String} {path : List String}
    (h : mayAsk roles atts named account path = true) :
    mayAsk roles atts' named account path = true := by
  obtain ⟨a, ha, rest⟩ := mayAsk_iff.1 h
  exact mayAsk_iff.2 ⟨a, hsub a ha, rest⟩

theorem mayState_mono {atts atts' : List Attachment} (hsub : ∀ a ∈ atts, a ∈ atts')
    {account : String} {path : List String} (h : mayState roles atts account path = true) :
    mayState roles atts' account path = true := by
  obtain ⟨a, ha, rest⟩ := mayState_iff.1 h
  exact mayState_iff.2 ⟨a, hsub a ha, rest⟩

/-- Once every attachment of an account is removed, roles permit it nothing. -/
theorem mayAsk_detached (atts : List Attachment) (named : List String) (account : String)
    (path : List String) :
    mayAsk roles (atts.filter (·.account != account)) named account path = false :=
  mayAsk_none fun a ha => by simpa using (List.mem_filter.1 ha).2

/-- A member of a role instance may always state the instance itself. -/
theorem mayState_root {atts : List Attachment} {a : Attachment} (ha : a ∈ atts) :
    mayState roles atts a.account a.root = true :=
  mayState_iff.2 ⟨a, ha, rfl, by simp [Attachment.exports]⟩

/-! ## Seeing

Nothing is visible by default. An attachment lets its holder see what it lets them ask for
or state, everything below its own role instance, and whatever the role lists under `views`.
A role with only `views` is a read-only role. -/

def Attachment.sees (roles : String → Option RoleDef) (named : List String) (a : Attachment)
    (path : List String) : Bool :=
  a.grants roles named path || a.exports roles path || a.root.isPrefixOf path ||
    ((roles a.role).any fun r => r.views.any fun v => matchPath (expand a v) path)

def maySee (roles : String → Option RoleDef) (atts : List Attachment) (named : List String)
    (account : String) (path : List String) : Bool :=
  atts.any fun a => a.account == account && a.sees roles named path

theorem maySee_iff {atts : List Attachment} {named : List String} {account : String}
    {path : List String} :
    maySee roles atts named account path = true ↔
      ∃ a ∈ atts, a.account = account ∧ a.sees roles named path = true := by
  simp [maySee]

/-- With no attachment, roles show nothing. -/
theorem maySee_none {atts : List Attachment} {named : List String} {account : String}
    {path : List String} (h : ∀ a ∈ atts, a.account ≠ account) :
    maySee roles atts named account path = false := by
  cases hm : maySee roles atts named account path
  · rfl
  · obtain ⟨a, ha, hacc, _⟩ := maySee_iff.1 hm
    exact absurd hacc (h a ha)

/-- Whoever may ask for something may see it. -/
theorem maySee_of_mayAsk {atts : List Attachment} {named : List String} {account : String}
    {path : List String} (h : mayAsk roles atts named account path = true) :
    maySee roles atts named account path = true := by
  obtain ⟨a, ha, hacc, hg⟩ := mayAsk_iff.1 h
  exact maySee_iff.2 ⟨a, ha, hacc, by simp [Attachment.sees, hg]⟩

/-- Whoever may state something may see it. -/
theorem maySee_of_mayState {atts : List Attachment} {named : List String} {account : String}
    {path : List String} (h : mayState roles atts account path = true) :
    maySee roles atts named account path = true := by
  obtain ⟨a, ha, hacc, hg⟩ := mayState_iff.1 h
  exact maySee_iff.2 ⟨a, ha, hacc, by simp [Attachment.sees, hg]⟩

/-- Seeing does not let one ask: a role that only lists `views` grants no goal. -/
theorem views_grant_nothing {r : RoleDef} (hg : r.grants = []) {a : Attachment}
    (hr : roles a.role = some r) (path : List String) :
    a.grants roles [] path = false := by
  simp [Attachment.grants, hr, hg]

/-! ## Holding a role as a group

An attachment may name a group in place of an account. Every member then holds the role,
for exactly as long as they are members: who is in a group is decided elsewhere (pudding's
groups change only by their members' agreement), and the role follows. -/

/-- An attachment to a group is one attachment for each member. -/
def Attachment.spread (members : String → Option (List String)) (a : Attachment) : List Attachment :=
  match members a.account with
  | some ms => ms.map fun m => { a with account := m }
  | none => [a]

def spread (members : String → Option (List String)) (atts : List Attachment) : List Attachment :=
  atts.flatMap (Attachment.spread members)

/-- An account holds what is attached to it, and what is attached to a group it is in. -/
theorem mayAsk_spread {members : String → Option (List String)} {atts : List Attachment}
    {named : List String} {account : String} {path : List String} :
    mayAsk roles (spread members atts) named account path = true ↔
      ∃ a ∈ atts, a.grants roles named path = true ∧
        ((members a.account = none ∧ a.account = account) ∨
          ∃ ms, members a.account = some ms ∧ account ∈ ms) := by
  rw [mayAsk_iff]
  constructor
  · rintro ⟨b, hb, hacc, hg⟩
    obtain ⟨a, ha, hba⟩ := List.mem_flatMap.1 hb
    refine ⟨a, ha, ?_⟩
    unfold Attachment.spread at hba
    split at hba
    · rename_i ms hms
      obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hba
      exact ⟨hg, .inr ⟨ms, hms, hacc ▸ hm⟩⟩
    · rename_i hnone
      rw [List.mem_singleton] at hba
      subst hba
      exact ⟨hg, .inl ⟨hnone, hacc⟩⟩
  · rintro ⟨a, ha, hg, (⟨hnone, hacc⟩ | ⟨ms, hms, hm⟩)⟩
    · exact ⟨a, List.mem_flatMap.2 ⟨a, ha, by simp [Attachment.spread, hnone]⟩, hacc, hg⟩
    · exact ⟨{ a with account := account },
        List.mem_flatMap.2 ⟨a, ha, by simp only [Attachment.spread, hms]; exact List.mem_map.2 ⟨account, hm, rfl⟩⟩,
        rfl, hg⟩

/-- Someone who is in no group that holds a role, and holds none directly, is given nothing:
leaving a group ends what the group's role gave. -/
theorem mayAsk_spread_none {members : String → Option (List String)} {atts : List Attachment}
    {named : List String} {account : String} {path : List String}
    (h : ∀ a ∈ atts, (members a.account = none → a.account ≠ account) ∧
      ∀ ms, members a.account = some ms → account ∉ ms) :
    mayAsk roles (spread members atts) named account path = false := by
  cases hm : mayAsk roles (spread members atts) named account path
  · rfl
  · obtain ⟨a, ha, _, (⟨hnone, hacc⟩ | ⟨ms, hms, hmem⟩)⟩ := mayAsk_spread.1 hm
    · exact absurd hacc ((h a ha).1 hnone)
    · exact absurd hmem ((h a ha).2 ms hms)

/-! ## Readiness of a role instance -/

/-- A role instance is ready when someone holds it and every obligation is met by some
member. -/
def roleReady {M O : Type} (members : List M) (obligations : List O) (fulfils : M → O → Bool) : Bool :=
  !members.isEmpty && obligations.all fun o => members.any fun m => fulfils m o

theorem roleReady_iff {M O : Type} {members : List M} {obligations : List O} {fulfils : M → O → Bool} :
    roleReady members obligations fulfils = true ↔
      members ≠ [] ∧ ∀ o ∈ obligations, ∃ m ∈ members, fulfils m o = true := by
  simp [roleReady]

theorem roleReady_empty {M O : Type} (obligations : List O) (fulfils : M → O → Bool) :
    roleReady ([] : List M) obligations fulfils = false := rfl

end Graphlang.Mesh.Role
