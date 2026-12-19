import Graphlang.Mesh.Source
import Graphlang.Mesh.Role
import Graphlang.Mesh.Linear
import Graphlang.Kernel.Distributed

/-!
# First-class groups and client/server as a group relation

Unifies three previously separate concepts into one group abstraction:

1. **Groups as ordinary nodes (`GroupNode` over `Source`).** A group `g` in any `Source A` is
   a node whose rows `(role, member)` record that `member` holds `role` in `g`. Every
   rows-preserving map (`Source.Hom`) preserves group membership (`hom_preserves_role`).

2. **One generalized quorum safety theorem (`group_quorum_agreement`).** Over any member list
   `ms` with at most `f` Byzantine members and threshold `k` satisfying `2 * k > ms.length + f`,
   any two threshold-`k` quorums intersect at an honest member and therefore agree. Four
   coordination regimes fall out as direct corollaries:
   - **Singleton authority (`n = 1, k = 1, f = 0`)**: a single server or exclusive owner commits
     locally with zero external coordination;
   - **Pudding unanimity (`k = n, n > 0, f = 0`)**: unanimous approval (`∀ m ∈ ms, voted m`)
     is literally the `k = n` special case of quorum consensus (closing `docs/consolidation.md`);
   - **CFT strict majority (`2 * k > n, f = 0`)**: crash-fault-tolerant Paxos clusters;
   - **BFT supermajority (`2 * k > n + f`, e.g. `n = 3f + 1, k = 2f + 1`)**: Byzantine-tolerant
     clusters.

3. **Client/server relations as asymmetric 2-role groups (`clientServerGroup`).**
   A client/server relationship is NOT a separate architectural primitive: it is a group with
   two roles (`"server"` with commit/export authority and threshold `1`, `"client"` with
   `ask`/`view` permissions and no export authority). Removing a client immediately revokes its
   permissions (`cs_client_leave_revokes`), and upgrading the singleton server to a replicated
   CFT/BFT/unanimous cluster keeps every client's permissions and protocol interface
   **identically unchanged** (`upgrade_server_to_cluster_preserves_clients`).
-/

namespace Graphlang.Mesh.Group

open Graphlang.Mesh
open Graphlang.Mesh.Source
open Graphlang.Mesh.Role
open Fos.Core.Distributed

/-! ## 1. Groups as nodes over any `Source` -/

/-- In any `Source A`, a group node `g` assigns `role` to `member` when `(role, member) ∈ S.rows g`. -/
def hasRole {A : Type} (S : Source A) (g member role : A) : Prop :=
  (role, member) ∈ S.rows g

/-- All members holding `role` in group node `g`. -/
def holdersOf {A : Type} [DecidableEq A] (S : Source A) (g role : A) : List A :=
  (S.rows g).filterMap fun (r, m) => if r == role then some m else none

theorem mem_holdersOf {A : Type} [DecidableEq A] {S : Source A} {g member role : A} :
    member ∈ holdersOf S g role ↔ hasRole S g member role := by
  unfold holdersOf hasRole
  simp only [List.mem_filterMap, beq_iff_eq]
  constructor
  · rintro ⟨⟨r, m⟩, hmem, hif⟩
    split at hif
    · rename_i heq
      cases hif
      rw [← heq]
      exact hmem
    · cases hif
  · intro hmem
    exact ⟨(role, member), hmem, by simp⟩

/-- Any rows-preserving map carries group role assignments unchanged across representations
(`Graph`, `FNode`, `RawNode`, `PuddingDB.Log.Model`). -/
theorem hom_preserves_role {A B : Type} {S : Source A} {S' : Source B} (f : Hom S S')
    {g member role : A} (h : hasRole S g member role) :
    hasRole S' (f.map g) (f.map member) (f.map role) := by
  unfold hasRole at h ⊢
  rw [f.rows_map]
  exact List.mem_map.2 ⟨(role, member), h, rfl⟩

/-! ## 2. Generalized threshold quorum agreement -/

/-- A quorum certificate over an arbitrary member type `M` and value type `V`. -/
structure GroupCert (M V : Type) where
  round  : Nat
  val    : V
  voters : M → Bool

/-- A certificate is valid at threshold `k` over member list `ms` when at least `k` members of
`ms` voted for `c.val` in `c.round`. -/
def ValidThresholdCert {M V : Type} (ms : List M) (k : Nat)
    (voteRecord : Nat → M → V → Prop) (c : GroupCert M V) : Prop :=
  k ≤ ms.countP c.voters ∧ ∀ m ∈ ms, c.voters m = true → voteRecord c.round m c.val

/-- **Master Theorem (Generalized Group Quorum Agreement):**
    Over *any* group `ms` with at most `f` Byzantine members (`ms.countP isByz ≤ f`), if honest
    members obey single-vote linearity per round and `2 * k > ms.length + f`, then any two
    threshold-`k` certificates in the same round intersect at an **honest** member and MUST
    agree on the committed value! -/
theorem group_quorum_agreement {M V : Type}
    (ms : List M) (f k : Nat)
    (isByz : M → Bool) (hByz : ms.countP isByz ≤ f)
    (voteRecord : Nat → M → V → Prop)
    (hHonestSingle : ∀ r m v₁ v₂, m ∈ ms → isByz m = false →
      voteRecord r m v₁ → voteRecord r m v₂ → v₁ = v₂)
    (hThresh : 2 * k > ms.length + f)
    {c₁ c₂ : GroupCert M V} (hRound : c₁.round = c₂.round)
    (h₁ : ValidThresholdCert ms k voteRecord c₁)
    (h₂ : ValidThresholdCert ms k voteRecord c₂) :
    c₁.val = c₂.val := by
  have hsum : ms.countP c₁.voters + ms.countP c₂.voters > ms.length + ms.countP isByz := by
    have hk1 := h₁.1
    have hk2 := h₂.1
    omega
  rcases list_pigeonhole_honest ms isByz c₁.voters c₂.voters hsum with ⟨m, hm, hhon, hv1, hv2⟩
  have hr1 := h₁.2 m hm hv1
  have hr2 := h₂.2 m hm hv2
  rw [← hRound] at hr2
  exact hHonestSingle c₁.round m c₁.val c₂.val hm hhon hr1 hr2

/-- Helper: if every member of `ms` satisfies predicate `p`, then `ms.countP p = ms.length`. -/
theorem countP_eq_length_of_all {M : Type} :
    ∀ (ms : List M) (p : M → Bool), (∀ m ∈ ms, p m = true) → ms.countP p = ms.length
  | [], _, _ => rfl
  | a :: tl, p, hall => by
    have ha : p a = true := hall a List.mem_cons_self
    have htl := countP_eq_length_of_all tl p fun m hm => hall m (List.mem_cons_of_mem a hm)
    simp [ha, htl]

/-- Helper: with no Byzantine members (`isByz := fun _ => false`), `countP isByz = 0`. -/
theorem countP_false_zero {M : Type} : ∀ (ms : List M), ms.countP (fun _ => false) = 0
  | [] => rfl
  | _ :: tl => by simp [countP_false_zero tl]

/-- **Corollary 2a (Singleton Authority — Server / Exclusive Owner, `n = 1, k = 1, f = 0`):**
    A singleton commit group `[server]` satisfies quorum agreement locally with zero external
    coordination. -/
theorem singleton_authority_agreement {M V : Type} (server : M)
    (voteRecord : Nat → M → V → Prop)
    (hSingle : ∀ r v₁ v₂, voteRecord r server v₁ → voteRecord r server v₂ → v₁ = v₂)
    {c₁ c₂ : GroupCert M V} (hRound : c₁.round = c₂.round)
    (h₁ : ValidThresholdCert [server] 1 voteRecord c₁)
    (h₂ : ValidThresholdCert [server] 1 voteRecord c₂) :
    c₁.val = c₂.val :=
  group_quorum_agreement [server] 0 1 (fun _ => false) (by simp)
    voteRecord (fun r m v₁ v₂ hm _ hv₁ hv₂ => by
      rw [List.mem_singleton] at hm; subst hm; exact hSingle r v₁ v₂ hv₁ hv₂)
    (by simp) hRound h₁ h₂

/-- **Corollary 2b (Pudding Unanimity Is a Special Case of Quorum Consensus, `k = |ms|, f = 0`):**
    Unanimous agreement over any non-empty group (`∀ m ∈ ms, voteRecord r m v`, matching
    `GraphlangAccounts.State.agreed`) is literally the `k = ms.length, f = 0` instance of
    `group_quorum_agreement`! -/
theorem unanimity_agreement {M V : Type} (ms : List M) (hne : ms ≠ [])
    (voteRecord : Nat → M → V → Prop)
    (hSingle : ∀ r m v₁ v₂, m ∈ ms → voteRecord r m v₁ → voteRecord r m v₂ → v₁ = v₂)
    {r : Nat} {v₁ v₂ : V}
    (hu₁ : ∀ m ∈ ms, voteRecord r m v₁)
    (hu₂ : ∀ m ∈ ms, voteRecord r m v₂) :
    v₁ = v₂ := by
  have hpos : 0 < ms.length := by
    cases ms with
    | nil => exact absurd rfl hne
    | cons _ _ => simp
  let c₁ : GroupCert M V := ⟨r, v₁, fun _ => true⟩
  let c₂ : GroupCert M V := ⟨r, v₂, fun _ => true⟩
  have hvalid₁ : ValidThresholdCert ms ms.length voteRecord c₁ :=
    ⟨by rw [countP_eq_length_of_all ms (fun _ => true) (fun _ _ => rfl)]; exact Nat.le_refl _,
     fun m hm _ => hu₁ m hm⟩
  have hvalid₂ : ValidThresholdCert ms ms.length voteRecord c₂ :=
    ⟨by rw [countP_eq_length_of_all ms (fun _ => true) (fun _ _ => rfl)]; exact Nat.le_refl _,
     fun m hm _ => hu₂ m hm⟩
  exact group_quorum_agreement ms 0 ms.length (fun _ => false)
    (by simp [countP_false_zero]) voteRecord
    (fun r m a b hm _ ha hb => hSingle r m a b hm ha hb)
    (by omega) (c₁ := c₁) (c₂ := c₂) rfl hvalid₁ hvalid₂

/-- **Corollary 2c (CFT Strict Majority — Paxos Cluster, `2 * k > n, f = 0`):** -/
theorem cft_majority_agreement {M V : Type} (ms : List M) (k : Nat)
    (voteRecord : Nat → M → V → Prop)
    (hSingle : ∀ r m v₁ v₂, m ∈ ms → voteRecord r m v₁ → voteRecord r m v₂ → v₁ = v₂)
    (hMaj : 2 * k > ms.length)
    {c₁ c₂ : GroupCert M V} (hRound : c₁.round = c₂.round)
    (h₁ : ValidThresholdCert ms k voteRecord c₁)
    (h₂ : ValidThresholdCert ms k voteRecord c₂) :
    c₁.val = c₂.val :=
  group_quorum_agreement ms 0 k (fun _ => false) (by simp [countP_false_zero])
    voteRecord (fun r m a b hm _ ha hb => hSingle r m a b hm ha hb)
    (by omega) hRound h₁ h₂

/-- **Corollary 2d (BFT Supermajority — `n = 3f + 1, k = 2f + 1`):** -/
theorem bft_3f1_agreement {M V : Type} (ms : List M) (f : Nat)
    (hlen : ms.length = 3 * f + 1)
    (isByz : M → Bool) (hByz : ms.countP isByz ≤ f)
    (voteRecord : Nat → M → V → Prop)
    (hHonestSingle : ∀ r m v₁ v₂, m ∈ ms → isByz m = false →
      voteRecord r m v₁ → voteRecord r m v₂ → v₁ = v₂)
    {c₁ c₂ : GroupCert M V} (hRound : c₁.round = c₂.round)
    (h₁ : ValidThresholdCert ms (2 * f + 1) voteRecord c₁)
    (h₂ : ValidThresholdCert ms (2 * f + 1) voteRecord c₂) :
    c₁.val = c₂.val :=
  group_quorum_agreement ms f (2 * f + 1) isByz hByz voteRecord hHonestSingle
    (by omega) hRound h₁ h₂

/-! ## 3. Role-structured groups and `Mesh/Role` integration -/

/-- A first-class group specification combining:
- `scope` & `inst`: where the group lives in the path namespace,
- `roles`: the role definitions (`grants`, `exports`, `views`, `obligations`),
- `members`: pairs `(account, roleName)` (which are node rows `(role, member)` in `Source`),
- `commitRole` & `commitThreshold`: which role holds commit authority and at what quorum size. -/
structure GroupSpec where
  scope : String
  inst : String
  roles : String → Option RoleDef
  members : List (String × String)
  commitRole : String
  commitThreshold : Nat

namespace GroupSpec

/-- The accounts holding a given role in the group. -/
def membersOf (g : GroupSpec) (roleName : String) : List String :=
  g.members.filterMap fun (acc, r) => if r == roleName then some acc else none

theorem mem_membersOf {g : GroupSpec} {acc roleName : String} :
    acc ∈ g.membersOf roleName ↔ (acc, roleName) ∈ g.members := by
  unfold membersOf
  simp only [List.mem_filterMap, beq_iff_eq]
  constructor
  · rintro ⟨⟨a, r⟩, hmem, hif⟩
    split at hif
    · rename_i heq; cases hif; rw [← heq]; exact hmem
    · cases hif
  · intro hmem
    exact ⟨(acc, roleName), hmem, by simp⟩

/-- Committers of the group (members of `g.commitRole`). -/
def committers (g : GroupSpec) : List String := g.membersOf g.commitRole

/-- Group-level attachment for a single role name, expanded to per-member attachments using
`Mesh/Role.spread`. -/
def roleGroupKey (g : GroupSpec) (roleName : String) : String :=
  s!"group:{g.scope}:{g.inst}:{roleName}"

/-- Member lookup table for `Role.spread`: maps each role group key to its current members. -/
def memberTable (g : GroupSpec) (roleNames : List String) (key : String) : Option (List String) :=
  match roleNames.find? fun r => g.roleGroupKey r == key with
  | some r => some (g.membersOf r)
  | none => none

/-- The expanded `Role.Attachment`s for every `(account, role)` pair in the group. -/
def attachments (g : GroupSpec) : List Attachment :=
  g.members.map fun (acc, r) =>
    { account := acc, scope := g.scope, role := r, inst := g.inst }

/-- Remove an account from the group across all roles. -/
def removeMember (g : GroupSpec) (acc : String) : GroupSpec :=
  { g with members := g.members.filter fun p => p.1 != acc }

/-- Add an account in a given role. -/
def addMember (g : GroupSpec) (acc roleName : String) : GroupSpec :=
  { g with members := (acc, roleName) :: g.members }

/-- An account may ask a path in group `g` iff it holds some role in `g` granting that path. -/
theorem mayAsk_iff (g : GroupSpec) (named : List String) (acc : String) (path : List String) :
    mayAsk g.roles g.attachments named acc path = true ↔
      ∃ r, (acc, r) ∈ g.members ∧
        ({ account := acc, scope := g.scope, role := r, inst := g.inst } : Attachment).grants
          g.roles named path = true := by
  rw [Role.mayAsk_iff]
  constructor
  · rintro ⟨a, ha, hacc, hg⟩
    unfold attachments at ha
    obtain ⟨⟨acc', r⟩, hmem, rfl⟩ := List.mem_map.1 ha
    dsimp only at hacc
    subst hacc
    exact ⟨r, hmem, hg⟩
  · rintro ⟨r, hmem, hg⟩
    exact ⟨{ account := acc, scope := g.scope, role := r, inst := g.inst },
      List.mem_map.2 ⟨(acc, r), hmem, rfl⟩, rfl, hg⟩

/-- An account may state/export a path in group `g` iff it holds some role in `g` exporting it. -/
theorem mayState_iff (g : GroupSpec) (acc : String) (path : List String) :
    mayState g.roles g.attachments acc path = true ↔
      ∃ r, (acc, r) ∈ g.members ∧
        ({ account := acc, scope := g.scope, role := r, inst := g.inst } : Attachment).exports
          g.roles path = true := by
  rw [Role.mayState_iff]
  constructor
  · rintro ⟨a, ha, hacc, he⟩
    unfold attachments at ha
    obtain ⟨⟨acc', r⟩, hmem, rfl⟩ := List.mem_map.1 ha
    dsimp only at hacc
    subst hacc
    exact ⟨r, hmem, he⟩
  · rintro ⟨r, hmem, he⟩
    exact ⟨{ account := acc, scope := g.scope, role := r, inst := g.inst },
      List.mem_map.2 ⟨(acc, r), hmem, rfl⟩, rfl, he⟩

/-- An account may see a path in group `g` iff it holds some role in `g` seeing it. -/
theorem maySee_iff (g : GroupSpec) (named : List String) (acc : String) (path : List String) :
    maySee g.roles g.attachments named acc path = true ↔
      ∃ r, (acc, r) ∈ g.members ∧
        ({ account := acc, scope := g.scope, role := r, inst := g.inst } : Attachment).sees
          g.roles named path = true := by
  rw [Role.maySee_iff]
  constructor
  · rintro ⟨a, ha, hacc, hs⟩
    unfold attachments at ha
    obtain ⟨⟨acc', r⟩, hmem, rfl⟩ := List.mem_map.1 ha
    dsimp only at hacc
    subst hacc
    exact ⟨r, hmem, hs⟩
  · rintro ⟨r, hmem, hs⟩
    exact ⟨{ account := acc, scope := g.scope, role := r, inst := g.inst },
      List.mem_map.2 ⟨(acc, r), hmem, rfl⟩, rfl, hs⟩

/-- Removing an account from a group immediately revokes all ask, state, and see permissions. -/
theorem removeMember_revokes (g : GroupSpec) (named : List String) (acc : String)
    (path : List String) :
    mayAsk (g.removeMember acc).roles (g.removeMember acc).attachments named acc path = false ∧
    mayState (g.removeMember acc).roles (g.removeMember acc).attachments acc path = false ∧
    maySee (g.removeMember acc).roles (g.removeMember acc).attachments named acc path = false := by
  refine ⟨?_, ?_, ?_⟩
  · apply Role.mayAsk_none
    intro a ha
    unfold attachments removeMember at ha
    obtain ⟨⟨acc', r⟩, hmem, rfl⟩ := List.mem_map.1 ha
    have hne := (List.mem_filter.1 hmem).2
    simpa using hne
  · apply Role.mayState_none
    intro a ha
    unfold attachments removeMember at ha
    obtain ⟨⟨acc', r⟩, hmem, rfl⟩ := List.mem_map.1 ha
    have hne := (List.mem_filter.1 hmem).2
    simpa using hne
  · apply Role.maySee_none
    intro a ha
    unfold attachments removeMember at ha
    obtain ⟨⟨acc', r⟩, hmem, rfl⟩ := List.mem_map.1 ha
    have hne := (List.mem_filter.1 hmem).2
    simpa using hne

end GroupSpec

/-! ## 4. Client/server relation modeled as an asymmetric 2-role group -/

/-- The two roles of a client/server relation:
- `"server"`: may ask, export/state, and view anything under `{scope}/*`; obliged to `"serve"`.
- `"client"`: may ask `{scope}/ask/*` and view `{scope}/view/*`, with **zero** exports. -/
def csRoles : String → Option RoleDef
  | "server" => some {
      grants := ["{scope}/*"]
      exports := ["/{scope}/*"]
      obligations := ["serve"]
      views := ["{scope}/*"]
    }
  | "client" => some {
      grants := ["{scope}/ask/*"]
      exports := []
      obligations := []
      views := ["{scope}/view/*"]
    }
  | _ => none

/-- General service group: `servers` hold `"server"` (with commit quorum threshold `k`) and
`clients` hold `"client"`. A classic client/server architecture is simply `servers = [srv]`,
`k = 1`! -/
def serviceGroup (scope inst : String) (servers clients : List String) (commitThreshold : Nat) :
    GroupSpec where
  scope := scope
  inst := inst
  roles := csRoles
  members := servers.map (·, "server") ++ clients.map (·, "client")
  commitRole := "server"
  commitThreshold := commitThreshold

/-- Classic single-server client/server relation as a 2-role group (`servers = [srv], k = 1`). -/
def clientServerGroup (scope inst server : String) (clients : List String) : GroupSpec :=
  serviceGroup scope inst [server] clients 1

private theorem serviceGroup_committers (scope inst : String) (servers clients : List String)
    (k : Nat) :
    (serviceGroup scope inst servers clients k).committers = servers := by
  unfold GroupSpec.committers GroupSpec.membersOf serviceGroup
  simp only [List.filterMap_append]
  have h1 : (servers.map (·, "server")).filterMap
      (fun (acc, r) => if r == "server" then some acc else none) = servers := by
    induction servers with
    | nil => rfl
    | cons s ss ih =>
      simp only [List.map_cons, List.filterMap_cons, beq_self_eq_true, ↓reduceIte]
      exact congrArg (s :: ·) ih
  have h2 : (clients.map (·, "client")).filterMap
      (fun (acc, r) => if r == "server" then some acc else none) = [] := by
    induction clients with
    | nil => rfl
    | cons c cs ih =>
      simp only [List.map_cons, List.filterMap_cons]
      exact ih
  rw [h1, h2, List.append_nil]

/-- **Theorem (Client/Server Commit Authority Is Singleton Quorum Agreement):**
    In `clientServerGroup scope inst srv clients`, the committers are `[srv]` with threshold `1`,
    so `srv` satisfies `group_quorum_agreement` locally with zero client coordination! -/
theorem cs_server_singleton_commit {V : Type}
    (scope inst srv : String) (clients : List String)
    (voteRecord : Nat → String → V → Prop)
    (hSingle : ∀ r v₁ v₂, voteRecord r srv v₁ → voteRecord r srv v₂ → v₁ = v₂)
    {c₁ c₂ : GroupCert String V} (hRound : c₁.round = c₂.round)
    (h₁ : ValidThresholdCert (clientServerGroup scope inst srv clients).committers
      (clientServerGroup scope inst srv clients).commitThreshold voteRecord c₁)
    (h₂ : ValidThresholdCert (clientServerGroup scope inst srv clients).committers
      (clientServerGroup scope inst srv clients).commitThreshold voteRecord c₂) :
    c₁.val = c₂.val := by
  unfold clientServerGroup at h₁ h₂
  rw [serviceGroup_committers] at h₁ h₂
  exact singleton_authority_agreement srv voteRecord hSingle hRound h₁ h₂

/-- **Theorem (Client Isolation — Clients Cannot Export Outside Their Own Role Root):**
    For *any* `scope`, `inst`, `servers`, `clients`, `k`, any client `c ∈ clients` (`c ∉ servers`),
    and *any* path `path ≠ [scope, "role", "client", inst]` (e.g., `[scope, "commit"]`),
    `c` is strictly prevented from stating/exporting `path`! -/
theorem cs_client_cannot_export
    (scope inst : String) (servers clients : List String) (k : Nat) (c : String)
    (hns : c ∉ servers) {path : List String}
    (hneRoot : path ≠ [scope, "role", "client", inst]) :
    let g := serviceGroup scope inst servers clients k
    mayState g.roles g.attachments c path = false := by
  dsimp only
  cases hst : mayState (serviceGroup scope inst servers clients k).roles
    (serviceGroup scope inst servers clients k).attachments c path
  · rfl
  · rw [GroupSpec.mayState_iff] at hst
    obtain ⟨r, hmem, hexp⟩ := hst
    simp only [serviceGroup, List.mem_append, List.mem_map, Prod.mk.injEq] at hmem
    rcases hmem with ⟨s, hs, rfl, rfl⟩ | ⟨c', _, rfl, rfl⟩
    · exact absurd hs hns
    · simp only [serviceGroup, Attachment.exports, Attachment.root, csRoles,
        Option.any_some, List.any_nil, Bool.or_false, beq_iff_eq] at hexp
      exact absurd hexp hneRoot

/-- **Theorem (Client Ask & See Access):**
    Any client `c ∈ clients` may ask and see any capability path `scope :: rest` whose manifest
    names `"client"`, and any path matched by `"client"`'s grant/view patterns. -/
theorem cs_client_mayAsk_and_maySee
    (scope inst : String) (servers clients : List String) (k : Nat) (c : String)
    (hc : c ∈ clients) (rest : List String) :
    let g := serviceGroup scope inst servers clients k
    mayAsk g.roles g.attachments ["client"] c (scope :: rest) = true ∧
    maySee g.roles g.attachments ["client"] c (scope :: rest) = true := by
  dsimp only
  have hAsk : mayAsk (serviceGroup scope inst servers clients k).roles
      (serviceGroup scope inst servers clients k).attachments ["client"] c (scope :: rest) = true := by
    rw [GroupSpec.mayAsk_iff]
    refine ⟨"client", List.mem_append_right _ (List.mem_map.2 ⟨c, hc, rfl⟩), ?_⟩
    simp [serviceGroup, Attachment.grants]
  exact ⟨hAsk, Role.maySee_of_mayAsk hAsk⟩

/-- **Theorem (Server Ask, Export, and See Authority):**
    Any server `s ∈ servers` may ask any capability under `scope` naming `"server"`, may state
    its role root `[scope, "role", "server", inst]`, and may state any path matching `"server"`'s
    export pattern `/{scope}/*`. -/
theorem cs_server_full_authority
    (scope inst : String) (servers clients : List String) (k : Nat) (s : String)
    (hs : s ∈ servers) (rest : List String)
    {exportPath : List String}
    (hMatch : matchPath (exportPattern
      { account := s, scope := scope, role := "server", inst := inst } "/{scope}/*")
      exportPath = true) :
    let g := serviceGroup scope inst servers clients k
    mayAsk g.roles g.attachments ["server"] s (scope :: rest) = true ∧
    mayState g.roles g.attachments s exportPath = true ∧
    maySee g.roles g.attachments ["server"] s exportPath = true := by
  dsimp only
  have hMem : (s, "server") ∈ (serviceGroup scope inst servers clients k).members :=
    List.mem_append_left _ (List.mem_map.2 ⟨s, hs, rfl⟩)
  have hAsk : mayAsk (serviceGroup scope inst servers clients k).roles
      (serviceGroup scope inst servers clients k).attachments ["server"] s (scope :: rest) = true := by
    rw [GroupSpec.mayAsk_iff]
    exact ⟨"server", hMem, by simp [serviceGroup, Attachment.grants]⟩
  have hState : mayState (serviceGroup scope inst servers clients k).roles
      (serviceGroup scope inst servers clients k).attachments s exportPath = true := by
    rw [GroupSpec.mayState_iff]
    refine ⟨"server", hMem, ?_⟩
    simp [serviceGroup, Attachment.exports, csRoles, hMatch]
  exact ⟨hAsk, hState, Role.maySee_of_mayState hState⟩

/-- **Theorem (Outsiders Are Completely Denied):**
    Any account `u` that is neither in `servers` nor in `clients` has zero ask, state, or see
    permissions in the service group. -/
theorem cs_outsider_denied
    (scope inst : String) (servers clients : List String) (k : Nat)
    (named : List String) (u : String) (path : List String)
    (hns : u ∉ servers) (hnc : u ∉ clients) :
    let g := serviceGroup scope inst servers clients k
    mayAsk g.roles g.attachments named u path = false ∧
    mayState g.roles g.attachments u path = false ∧
    maySee g.roles g.attachments named u path = false := by
  dsimp only
  have hno : ∀ a ∈ (serviceGroup scope inst servers clients k).attachments, a.account ≠ u := by
    intro a ha
    unfold GroupSpec.attachments serviceGroup at ha
    obtain ⟨⟨acc, r⟩, hmem, rfl⟩ := List.mem_map.1 ha
    simp only [List.mem_append, List.mem_map, Prod.mk.injEq] at hmem
    rcases hmem with ⟨s, hs, rfl, _⟩ | ⟨c, hc, rfl, _⟩
    · intro heq; subst heq; exact hns hs
    · intro heq; subst heq; exact hnc hc
  exact ⟨Role.mayAsk_none hno, Role.mayState_none hno, Role.maySee_none hno⟩

/-- **Theorem (Seamless Topology Upgrade — Single Server → Replicated Cluster Preserves Every Client):**
    Upgrading a single-server `clientServerGroup scope inst srv clients` to ANY replicated
    cluster `serviceGroup scope inst cluster clients k` (e.g., 3-node CFT majority, 4-node BFT,
    or unanimous peer group) leaves `mayAsk`, `mayState`, and `maySee` **identically unchanged**
    for every client `c` not in the server set! -/
theorem upgrade_server_to_cluster_preserves_clients
    (scope inst srv : String) (cluster clients : List String) (k : Nat)
    (named : List String) (c : String) (path : List String)
    (hnotSrv : c ≠ srv) (hnotCluster : c ∉ cluster) :
    let gSingle  := clientServerGroup scope inst srv clients
    let gCluster := serviceGroup scope inst cluster clients k
    mayAsk gSingle.roles gSingle.attachments named c path =
      mayAsk gCluster.roles gCluster.attachments named c path ∧
    mayState gSingle.roles gSingle.attachments c path =
      mayState gCluster.roles gCluster.attachments c path ∧
    maySee gSingle.roles gSingle.attachments named c path =
      maySee gCluster.roles gCluster.attachments named c path := by
  dsimp only
  have hmemIff : ∀ r, (c, r) ∈ (clientServerGroup scope inst srv clients).members ↔
      (c, r) ∈ (serviceGroup scope inst cluster clients k).members := by
    intro r
    simp only [clientServerGroup, serviceGroup, List.mem_append, List.mem_map,
      List.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro (⟨s, rfl, hcs, _⟩ | hcl)
      · exact absurd hcs.symm hnotSrv
      · exact .inr hcl
    · rintro (⟨s, hs, rfl, _⟩ | hcl)
      · exact absurd hs hnotCluster
      · exact .inr hcl
  refine ⟨?_, ?_, ?_⟩
  · rw [Bool.eq_iff_iff, GroupSpec.mayAsk_iff, GroupSpec.mayAsk_iff]
    exact ⟨fun ⟨r, hm, hg⟩ => ⟨r, (hmemIff r).1 hm, hg⟩,
           fun ⟨r, hm, hg⟩ => ⟨r, (hmemIff r).2 hm, hg⟩⟩
  · rw [Bool.eq_iff_iff, GroupSpec.mayState_iff, GroupSpec.mayState_iff]
    exact ⟨fun ⟨r, hm, he⟩ => ⟨r, (hmemIff r).1 hm, he⟩,
           fun ⟨r, hm, he⟩ => ⟨r, (hmemIff r).2 hm, he⟩⟩
  · rw [Bool.eq_iff_iff, GroupSpec.maySee_iff, GroupSpec.maySee_iff]
    exact ⟨fun ⟨r, hm, hs⟩ => ⟨r, (hmemIff r).1 hm, hs⟩,
           fun ⟨r, hm, hs⟩ => ⟨r, (hmemIff r).2 hm, hs⟩⟩

/-! ## 5. Group-scoped linear pool, stream credit, and escrow -/

/-- A live group session combining a `GroupSpec`, a shared linear resource pool (`Mesh/Linear.Shared`),
and per-stream credit (`Mesh/Linear.Credit`). -/
structure GroupSession (R : Type) where
  group  : GroupSpec
  pool   : Shared R
  credit : Credit

/-- Leasing from the group's shared linear pool conserves every resource, and running credit moves
between clients (asking) and server (answering) never passes more answers than granted. -/
theorem groupSession_conserves {R : Type} [DecidableEq R]
    (s : GroupSession R) (id : Nat) (p' : Shared R) (htake : s.pool.take id = some p')
    (consume : Bool) (r : R) (ms : List Credit.Move) :
    p'.everything.count r = s.pool.everything.count r ∧
    (p'.settle consume id).everything.count r = s.pool.everything.count r ∧
    ((({} : Credit).run ms).passed + (({} : Credit).run ms).left = (({} : Credit).run ms).granted) :=
  ⟨Shared.take_conserves htake r,
   by rw [Shared.settle_conserves, Shared.take_conserves htake],
   Credit.run_bounded ms⟩

end Graphlang.Mesh.Group
