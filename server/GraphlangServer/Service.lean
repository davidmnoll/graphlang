import GraphlangEngine.Client
import GraphlangEngine.Translate
import GraphlangEngine.NodeQuery
import GraphlangAccounts.Auth
import GraphlangServer.Persist

namespace PuddingDB.Service
open Lean
private def err (code : String) (detail : Lean.Json := .null) :=
  Lean.Json.mkObj [("error", toJson code), ("detail", detail)]

/-- Anyone can register, so accounts other than administrators get a budget for recursive queries. -/
private def datalogLimit (role : Pudding.Auth.Role) : Option Nat :=
  if role == .admin then none else some 5000000

private def queryNative (role : Pudding.Auth.Role) (args : Lean.Json)
    (load : List Merkle.Hash → IO Graphlang.NodeQuery.NativeView) : IO (Except String Lean.Json) := do
  let input : Except String (String × Lean.Json × Query.Mode × Query.Aliases) := do
    let mode ← match args.getObjVal? "mode" with
      | .ok value => fromJson? value
      | .error _ => pure .execute
    let aliases ← match args.getObjVal? "aliases" with
      | .ok value => fromJson? value
      | .error _ => pure []
    return (← args.getObjValAs? String "language", ← args.getObjVal? "spec", mode, aliases)
  match input with
  | .error e => return .error e
  | .ok (language, spec, mode, aliases) =>
    match language with
    | "type" =>
      match (fromJson? spec : Except String Schema) with
      | .ok schema => return .ok (Lean.Json.mkObj [("rows", toJson (← Graphlang.NodeQuery.selectJson (← load (Graphlang.NodeQuery.typeTerms schema)) schema))])
      | .error e => return .error e
    | "sql" =>
      let plan := spec.getStr? >>= fun sql => Query.plan sql ((args.getObjVal? "params").toOption.getD .null) aliases
      match plan with
      | .ok p => Graphlang.NodeQuery.runSql p (← load (Graphlang.NodeQuery.sqlTerms p)) mode
      | .error e => return .error e
    | "datalog" =>
      match fromJson? spec with
      | .ok p => Graphlang.NodeQuery.runDatalog p aliases (← load (Graphlang.NodeQuery.datalogTerms p aliases)) mode (datalogLimit role)
      | .error e => return .error e
    | _ => return .error "Unknown query language"

private def query (role : Pudding.Auth.Role) (args : Lean.Json) (view : View) : IO (Except String Lean.Json) := do
  let input : Except String (String × Lean.Json × Query.Mode × Query.Aliases) := do
    let mode ← match args.getObjVal? "mode" with
      | .ok value => fromJson? value
      | .error _ => pure .execute
    let aliases ← match args.getObjVal? "aliases" with
      | .ok value => fromJson? value
      | .error _ => pure []
    return (← args.getObjValAs? String "language", ← args.getObjVal? "spec", mode, aliases)
  match input with
  | .error e => return .error e
  | .ok (language, spec, mode, aliases) =>
    match language with
    | "type" =>
      match (fromJson? spec : Except String Schema) with
      | .ok schema => return .ok (Lean.Json.mkObj [("rows", toJson (view.select schema))])
      | .error e => return .error e
    | "sql" =>
      let plan := spec.getStr? >>= fun sql => Query.plan sql ((args.getObjVal? "params").toOption.getD .null) aliases
      match plan with
      | .ok p => Query.run p view mode
      | .error e => return .error e
    | "datalog" =>
      match fromJson? spec with
      | .ok p => Datalog.run p aliases view mode (datalogLimit role)
      | .error e => return .error e
    | _ => return .error "Unknown query language"

open Graphlang.Persist in
/-- What each name of a scope holds, where it is a record. -/
def targets (store : Handler) (v : Version) (scope : String) (pre : String := "") :
    IO (List (String × Repo.Target)) :=
  return (← store.named v scope pre).filterMap fun (name, n) => (targetOf? n).map (name, ·)

open Graphlang.Persist in
/-- What a caller may query in a version: the records in the scopes it may see, members and
what names hold. The query languages read records; a node that is not one is not seen. -/
def viewOf (store : Handler) (v : Version) (visible : String → Bool) : IO View := do
  let mut values : Array Value := #[]
  for scope in (← store.scopes v).filter visible do
    for (key, n) in ← store.rows v scope do
      if (Graphlang.Mesh.Read.untag 9 key).isSome then
        if let some value := toValue? n then values := values.push value
      else if let some t := targetOf? n then values := values.push t.value
  return View.ofValues values

open Graphlang.Persist in
/-- The translation rules of a version: one under each name in the `rules` scope. -/
def rulesOf (store : Handler) (v : Version) : IO (Array (String × Rule)) :=
  return (← targets store v Translate.scope).toArray.filterMap fun (name, t) =>
    ((decode t.value : Except String Rule).toOption).map (name, ·)

open Graphlang.Persist in
/-- Every translated object that matches a type, with where it was read from. -/
def originsOf (store : Handler) (v : Version) (visible : String → Bool) (rules : Array (String × Rule))
    (schema : Schema) : IO (Array (Value × Translate.Origin)) := do
  let mut out := #[]
  for s in (← store.scopes v).filter visible do
    for (name, t) in ← targets store v s do
      for (ruleName, r) in rules do
        for (path, view) in r.occurrences t.value do
          if schema.accepts 0 view then out := out.push (view, ⟨ruleName, s, name, path⟩)
  return out

open Graphlang.Persist in
/-- Write a changed translated object back where it was read from (`Translate.put`). -/
def putThrough (store : Handler) (author base : String) (origin : Translate.Origin) (value : Value)
    (schema : Option Schema := none) : IO (Except String String) := do
  let some version ← store.find? base | return .error "unknown base"
  let some (_, rule) := (← rulesOf store version).find? (·.1 == origin.rule) | return .error s!"no rule {origin.rule}"
  let some target := (← store.at? version origin.scope origin.name).bind targetOf?
    | return .error s!"no pointer {origin.name}"
  let lens := (focus origin.path).comp rule.lens
  let value := match schema, lens.get target.value with
    | some schema, some old => schema.carry 0 old value
    | _, _ => value
  let some written := lens.put value target.value
    | return .error "this value cannot be written there: it would not read back as written"
  let write := put origin.scope origin.name (ofTarget { target with value := written })
  match ← store.commit author { base, message := s!"Write through {origin.rule}", writes := [write] } none [] false with
  | .ok v => return .ok v.id
  | .error e => return .error (toJson e).compress

/-- Answer one request. Its token's authority is what the account may do now, narrowed by the token's
grant if it is one; `grant` makes a narrower token, and `revoke` ends the one it is sent with.
What is asked of is kept through `store`, the capability to persist. `extra` is written with a
commit whatever becomes of its merge (the instance's chain head), and `extraValues` are seen by a
query beside what is kept (capabilities that are live). -/
def handle (store : Graphlang.Persist.Handler) (root : System.FilePath) (args : Lean.Json)
    (extra : List Graphlang.Persist.Write := []) (extraValues : Array Value := #[])
    (extraNodes : Array Fos.Core.Finite.FNode := #[]) : IO Lean.Json := do
  let .ok op := args.getObjValAs? String "op" | return err "invalid_request"
  if op == "login" then
    let .ok name := args.getObjValAs? String "login" | return err "invalid_request"
    let .ok password := args.getObjValAs? String "password" | return err "invalid_request"
    match ← Pudding.Auth.login root name password with
    | .success _ token => return Lean.Json.mkObj [("token", toJson token)]
    | .denied => return err "unauthorized"
    | .throttled => return err "throttled"
  let .ok token := args.getObjValAs? String "token" | return err "unauthorized"
  let some actor ← Pudding.Auth.authenticate root token (database := true) | return err "unauthorized"
  unless Pudding.Auth.Limits.allows actor.limits.ops op do return err "forbidden"
  -- The socket is the administrators'. Others use it only when they have opened it to them; every read and
  -- commit checks this again, as the accounts are when it is made.
  unless ← Pudding.Auth.reading root fun _ c => pure (c.mayConnect actor.user.id) do return err "forbidden"
  if op == "grant" then
    let limit := fun (k : String) => (args.getObjValAs? (Array String) k).toOption
    let seconds := (args.getObjValAs? Nat "seconds").toOption.getD 3600
    match ← Pudding.Auth.grant root actor ⟨limit "read", limit "write", limit "ops"⟩ seconds with
    | some grant => return Lean.Json.mkObj [("token", toJson grant)]
    | none => return err "unauthorized"
  if op == "revoke" then
    Pudding.Auth.logout root actor
    return Lean.Json.mkObj [("revoked", true)]
  -- `CommitTo` decides for each place a change lands in, by the same rule as the site.
  if op == "put" then
    -- Write a translated object back where it was read from.
    let .ok base := args.getObjValAs? String "base" | return err "invalid_request"
    let .ok origin := args.getObjValAs? Translate.Origin "origin" | return err "invalid_request"
    let .ok value := args.getObjValAs? Value "value" | return err "invalid_request"
    -- `spec` is the type the writer read the object at; what it does not list is kept.
    let schema := (args.getObjVal? "spec" >>= fromJson? : Except String Schema).toOption
    return ← Pudding.Auth.reading root fun _ c => do
      let some current ← Pudding.Auth.authenticate root token (database := true) | return err "unauthorized"
      let some permission := c.commitTo? current.user.id current.limits [⟨origin.scope, some origin.name⟩]
        | return err "forbidden"
      match ← putThrough store permission.user base origin value schema with
      | .ok id => return Lean.Json.mkObj [("id", toJson id)]
      | .error e => return err "rejected" (toJson e)
  if op == "commit" then
    let .ok tx := (args.getObjVal? "transaction").bind Graphlang.Persist.txOfWire | return err "invalid_transaction"
    -- Account changes wait until the commit is made, so the permission holds when it is.
    return ← Pudding.Auth.reading root fun _ c => do
      let some current ← Pudding.Auth.authenticate root token (database := true) | return err "unauthorized"
      let some permission := c.commitTo? current.user.id current.limits (Pudding.Auth.placesOf tx.writes) | return err "forbidden"
      match ← store.commit permission.user tx none extra false with
      | .ok v => return Lean.Json.mkObj [("id", toJson v.id)]
      | .error .unknownBase => return err "unknown_base"
      | .error (.invalid msg) => return err "invalid_transaction" (toJson msg)
      | .error (.conflict h keys) =>
        return err "conflict" (Lean.Json.mkObj [("head", toJson h), ("scopes", toJson keys)])
  unless ["read","public","query","pointer","pointers"].contains op do return err "unknown_operation"
  -- A checkout carries the commit's author and message, which can name what others are writing.
  if op == "read" && actor.user.role != .admin then return err "forbidden"
  let head ← store.head
  let commit? : Except String (Option String) := match args.getObjVal? "commit" with
    | .error _ => .ok none
    | .ok v => fromJson? v
  let .ok requested := commit? | return err "invalid_commit"
  -- graphlang: `branch` is a version the current one need not descend from: the end of an open
  -- transaction. The instance sets it; it is never taken from a request.
  let id := ((args.getObjValAs? String "branch").toOption <|> requested).getD head.id
  let found ← store.find? id
  let some version := found | return err "unknown_commit"
  -- Access depends on scopes, so the service needs no application types. A read is allowed by the
  -- accounts as they are when it starts.
  let visible ← Pudding.Auth.reading root fun _ c => pure (c.visible actor.user.id actor.limits)
  -- graphlang: a request may narrow itself to one scope (`within`). It never widens what is visible.
  -- Internal chain-head pointers (`graphlang.chains`) stay hidden from unscoped queries.
  let within := (args.getObjValAs? String "within").toOption
  let visible := fun scope => visible scope && within.all (· == scope) &&
    (scope != Graphlang.Persist.ownScope "chains" || within == some (Graphlang.Persist.ownScope "chains"))
  if op == "pointer" then
    let .ok scope := args.getObjValAs? String "scope" | return err "invalid_request"
    let .ok name := args.getObjValAs? String "name" | return err "invalid_request"
    unless visible scope do return err "forbidden"
    return Lean.Json.mkObj [("id", toJson id),
      ("target", ((← store.at? version scope name).map Graphlang.Persist.heldJson).getD .null)]
  if op == "pointers" then
    let .ok scope := args.getObjValAs? String "scope" | return err "invalid_request"
    let pre := (args.getObjValAs? String "prefix").toOption.getD ""
    unless visible scope do return err "forbidden"
    return Lean.Json.mkObj [("id", toJson id), ("pointers", toJson ((← store.named version scope pre).map fun (name, n) =>
      Lean.Json.mkObj [("name", name), ("target", Graphlang.Persist.heldJson n)]))]
  if op == "read" then
    let info ← store.info version
    let previous := info.map (·.previous)
    let mut changes : Array Repo.Change := #[]
    for scope in (← store.scopes version).filter visible do
      let members := (← store.members version scope).filterMap Graphlang.Persist.toValue?
      unless members.isEmpty do changes := changes.push ⟨scope, members.toArray, #[]⟩
    let view : Socket.Checkout := ⟨id, previous, previous,
      (info.map (·.author)).getD "", (info.map (·.message)).getD "", changes⟩
    return Lean.Json.mkObj [("commit", toJson view)]
  if op == "query" then
    let rules ← rulesOf store version
    let queryRes ←
      if rules.isEmpty then
        -- Native node query path: runs directly against lazy disk `Persist.Cursor` handles
        -- and live `FNode`s without converting scopes into `PuddingDB.Value` records.
        let allExtraNodes := extraNodes ++ extraValues.map Graphlang.Persist.ofValue
        queryNative actor.user.role args fun terms =>
          Graphlang.NodeQuery.loadView store version visible allExtraNodes (terms := terms)
      else
        let baseView := Translate.translated (← viewOf store version visible) (rules.map (·.2))
        let extraAll := extraValues ++ extraNodes.filterMap Graphlang.Persist.toValue?
        let view := if extraAll.isEmpty then baseView else baseView.extend extraAll
        query actor.user.role args view
    match queryRes with
    | .ok result =>
      let result := result.setObjVal! "commit" (toJson id)
      -- On request, say where each translated object of this type was read from, so it can be written.
      if (args.getObjValAs? Bool "origins").toOption == some true then
        if let .ok schema := (args.getObjVal? "spec" >>= fromJson? : Except String Schema) then
          let found ← originsOf store version visible rules schema
          return result.setObjVal! "origins" (toJson (found.map fun (v, o) =>
            Lean.Json.mkObj [("value", toJson v), ("origin", toJson o)]))
      return result
    | .error e => return err "invalid_query" (toJson e)
  -- Public values are the scope's members and what its pointers refer to, such as the site's pages.
  unless visible publicScope do return err "forbidden"
  let members := (← store.members version publicScope).filterMap Graphlang.Persist.toValue?
  let held := (← targets store version publicScope).map (·.2.value)
  return Lean.Json.mkObj [("id", toJson id), ("values", toJson (members ++ held))]

end PuddingDB.Service
