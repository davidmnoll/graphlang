# Programming with Modalities in GraphLang

GraphLang lets a single program combine **five orthogonal modality axes** on the same graph nodes, without separate languages or reserved data tags:

| Axis | Values | What it controls | Formal basis |
|---|---|---|---|
| **Substructural mode** | `linear` (exact once), `affine` (at most once), `relevant` (at least once), `persistent`/`unrestricted` (any #) | How many times a variable, capability, handler, or record field may be used | `Mesh/ModalSystem`, `Mesh/ModalDependent`, `Mesh/TypedHandler` |
| **Evaluation mode** | `opaque` ⊑ `structural` ⊑ `workspace` | Whether a node is matched whole-object (`opaque`), reduced inside rows (`structural`), or executed as a rule workspace (`workspace`) | `Mesh/ModalSystem.ModalStep`, `Mesh/ModalPreservation` |
| **Nested modal boxes** | `{"box": {"mode": ..., "place": ..., "linear": ..., "affine": ..., "term": ...}}` | Locally narrow evaluation mode (`workspace → structural → opaque`), scope linear/affine discharge, and select spatial locality (`mobile`, `local`, `{"at": place}`, `{"quorum": k}`) | `Mesh/ModalSystem.ModeTheory`, `Eval.evalBoxes`, `Node.resolveSpatialBoxes` |
| **Spatial locality (`PlaceMode`)** | `"mobile"`, `"local"`, `{"at": "<place>"}`, `{"quorum": k}` | Control where a subcomputation executes (pure portable anywhere, pinned to a named machine, or agreed across `k` replicas) without leaking local handles across machines | `Mesh/ModalSystem.PlaceMode`, `Cluster.remoteEval` |
| **Dependent type/contract gate** | `inputs`/`outcomes` telescopes, `outcomeType`, `expectedType` | Dependent modal type checking (`MDep.check`) on handler inputs, handler answers, and continuation results | `Mesh/ModalDependent`, `Mesh/ContractBridge`, `DepCheck` |
| **Lifetime & Consensus** | `durable` vs `ephemeral` (leased/connection-bound); `quorum` (`1/1`, CFT majority, `n/n`) | Whether a binding survives restart and how many cluster replicas must agree | `Mesh/Group`, `Cluster.lean` |

---

## 1. Combining Modalities in One Python Program

Suppose you are building a station controller that combines:
- **Persistent durable data** (routing rules and config that survive restarts and replicate across a cluster),
- **Ephemeral live capabilities** (a phone camera/cue handler bound to a live session with idle timeout),
- **Linear single-shot authorization** (an approval handler that may be called **exact once** and cannot be duplicated),
- **Affine resource pools** (cancellable booking/credit leases that can be consumed or released at most once),
- **Nested modal boxes** (`opaque` IDs that must not be subterm-rewritten alongside `structural` evaluation and sealed `linear` boxes),
- **Dependent modal types** (`outcomeType` / `expectedType` checked by `MDep.check` before resuming a continuation).

```python
import graphlang

with graphlang.login(55440, "ada", "correct horse battery staple") as node:
    # 1. Persistent durable variable (unrestricted, survives restarts & replicates)
    node.step("cap").step("ada").step("station_id").bind("station-7")

    # 2. Affine pool (leases are affine: each lease settles at most once — consume OR release)
    credits = node.step("cap").step("ada").step("credits")
    credits.bind({"balance": 10}, manifest={"pool": True})
    lease = credits.reserve(1, seconds=30)      # holds 1 credit atomically across quorum
    credits.consume(lease)                      # settled once; a second consume is refused

    # 3. Linear effect handler (mode: "linear" -> discharged exact once per evaluation)
    node.step("cap").step("ada").step("deploy_auth").serve(
        lambda args, caller: {"approved_by": caller["login"], "nonce": "n-42"},
        manifest={"mode": "linear"},
    )

    # 4. Dependent modal handler: outcomeType verified by MDep.check BEFORE continuation runs!
    target_ty = {"rows": [[1, "t1_tag"]]}
    photo_t1  = {"rows": [[1, "p1_tag"]]}
    photo_t2  = {"rows": [[1, "p2_tag"]]}
    photo_fam = {"rows": [[photo_t1, "t1"], [photo_t2, "t2"]]}
    lin_unit  = {"unit": True}

    node.step("cap").step("ada").step("capture_album").serve(
        lambda args, caller: {"target": "t1", "photo": "p1", "token": 1},
        manifest={
            "outcomeType": {
                "type": {"target": target_ty, "photo": photo_fam, "token": lin_unit},
                "readings": [
                    {"node": target_ty, "kind": "enum", "values": ["t1", "t2"]},
                    {"node": photo_t1,  "kind": "enum", "values": ["p1"]},
                    {"node": photo_t2,  "kind": "enum", "values": ["p2"]},
                    {"node": photo_fam, "kind": "dep", "depDepth": 0, "depSlot": "target"},
                    {"node": lin_unit,  "kind": "any", "mode": "linear"},
                ],
            }
        },
    )

    # 5. Evaluate a single term mixing ALL modalities via nested `graphlang.box(...)`:
    #    - outer mode is "structural"
    #    - `opaque_ref` narrows to "opaque" so nested refs stay literal/unexpanded
    #    - `auth_box` scopes a linear token and discharges it exact once inside the box
    #    - `album` invokes the dependent handler; MDep.check validates before returning
    result = node.eval_modal(
        {
            "station": graphlang.ref("ada", "station_id"),
            "opaque_pattern": graphlang.box(
                {"raw_id": graphlang.ref("ada", "station_id")},
                mode="opaque",
            ),
            "auth": graphlang.ref("ada", "deploy_auth"),
            "album": graphlang.ref("ada", "capture_album"),
        },
        mode="structural",
    )
    print(result)
```

### What gets rejected automatically (and why)
- **Duplicating a linear handler or variable** (`[ref("ada", "deploy_auth"), ref("ada", "deploy_auth")]`): rejected with `rejected_by_constraints` *before* the handler is ever called.
- **Dropping a required linear variable** (`eval_modal(1, linear=[["ada", "tok"]])`): rejected with `rejected_by_constraints` (linear requires exact-once completion).
- **Escalating mode inside a box** (`eval_modal(box(ref("ada", "x"), mode="structural"), mode="opaque")`): rejected with `mode_escalation` (`EvalModeOrder.allowBox` allows narrowing `workspace → structural → opaque`, never widening).
- **Ill-typed handler reply** (`capture_album` returning `{"target": "t1", "photo": "p2", "token": 1}` or omitting `"token"`): rejected with `type_error` *before* the continuation resumes.

---

## 2. Running the Same Modal Evaluator Standalone in WebAssembly

The exact same evaluator (`Eval.lean`) compiles to `wasm/dist/graphlang.wasm` via Emscripten (`wasm/build.sh`):

```js
import createGraphlang from "./wasm/dist/graphlang.mjs";
const mod = await createGraphlang();
const evalJson = mod.cwrap("graphlang_eval", "string", ["string"]);

const out = JSON.parse(evalJson(JSON.stringify({
  mode: "structural",
  bound: [
    { path: ["x"], value: 42 },
    { path: ["tok"], value: "once" },
  ],
  term: {
    expanded: { ref: ["x"] },
    kept_opaque: { box: { mode: "opaque", term: { nested: { ref: ["x"] } } } },
    sealed: { box: { mode: "structural", linear: [["tok"]], term: { used: { ref: ["tok"] } } } },
  },
})));
// out.status === "terminated"
// out.values[0] === { expanded: 42, kept_opaque: { nested: { ref: ["x"] } }, sealed: { used: "once" } }
```

---

## 3. Running a Multi-Node Replicated Cluster

Start 3 instances sharing an initialized `.pudding` account authority directory:

```bash
export GRAPHLANG_CLUSTER_SECRET="your-shared-secret"
export GRAPHLANG_QUORUM=2   # CFT majority over 3 nodes (or 3 for unanimity)

GRAPHLANG_PLACE=node1 GRAPHLANG_PORT=55461 GRAPHLANG_PEERS=55462,55463 graphlang-node &
GRAPHLANG_PLACE=node2 GRAPHLANG_PORT=55462 GRAPHLANG_PEERS=55461,55463 graphlang-node &
GRAPHLANG_PLACE=node3 GRAPHLANG_PORT=55463 GRAPHLANG_PEERS=55461,55462 graphlang-node &
```

- Commits, durable variables/pools, chain heads, delegations/revocations, and live ephemeral capability presence replicate across peers automatically.
- `sub/<scope>` and `sub/manifest/<prefix>` subscribers receive live push events regardless of which node originated the change.
- Live capabilities on Peer 1 are queryable (`store/<scope>` with `"includeLive": true`) and invocable (`cap/<path>`) from clients connected to Peer 2.

---

## 4. Spatial Modalities in Practice (`place="mobile"` / `{"at": ...}` / `{"quorum": k}`)

Remote execution is a first-class third modality axis (`SpatialGraphMode P = (StructuralRules × EvalMode) × PlaceMode P` in `formal/Graphlang/Mesh/ModalSystem.lean`), executed directly by `graphlang-node` and `graphlang.wasm`:

```python
import graphlang

with graphlang.login(55461, "ada", "correct horse battery staple") as node1:
    result = node1.eval_modal(
        {
            # Pure portable subcomputation: forbidden from touching pinned handlers
            "portable": graphlang.box(
                graphlang.ref("ada", "shared_tag"),
                mode="structural",
                place="mobile",
            ),
            # Runs on `node2`, invoking a live sensor handler pinned ONLY to `node2`,
            # returning a mobile JSON value back to `node1`
            "remote_sensor": graphlang.box(
                graphlang.ref("ada", "node2_sensor"),
                mode="structural",
                place={"at": "node2"},
            ),
            # Evaluates across replicas in parallel and succeeds iff >= 2 agree
            "agreed": graphlang.box(
                graphlang.ref("ada", "shared_tag"),
                mode="structural",
                place={"quorum": 2},
            ),
        },
        mode="structural",
    )
```

### Spatial safety enforced at runtime (matching `spatialMode_box_discipline`)
- `place="mobile"` (and standalone `graphlang.wasm`) refuses pinned handlers and nested `{"at": ...}` / `{"quorum": k}` boxes with `place_violation`.
- `place={"at": "node1"}` refuses handlers pinned to a *different* machine (`node2`) with `place_violation` — crossing machines requires an explicit `{"at": "node2"}` box that ships mobile JSON.
- `place={"quorum": k}` refuses pinned single-node handlers (`place_violation`) and refuses minority partitions (`no_quorum`).

---

## 5. Architecture: Lean 4 Core vs Thin Client Drivers

Everything in GraphLang's core is written in **Lean 4** (zero core logic is in Python):

| Layer | Implementation | Role |
|---|---|---|
| Kernel, modalities, proofs | `formal/` (**Lean 4**) | 5-rule modal kernel, `ModalSystem` (`PlaceMode`), `ModalDependent`, `Group`, zero `sorry`/axioms |
| Sorted-set Merkle filestore | `engine/` (**Lean 4** + tiny `file.c`) | Persistent `.pudding/store.pudding` log, SQL/Datalog/row queries, atomic transactions |
| Live node & cluster server | `server/` (**Lean 4**) | `graphlang-node` binary: TCP/WebSocket protocol, `MDep.check`, 2PC quorum replication, spatial RPCs |
| Standalone WASM evaluator | `wasm/` (**Lean 4 → C → Emscripten**) | `graphlang.wasm` pure mobile evaluator |
| Client drivers | `drivers/python`, `drivers/ts`, `drivers/rust`, `server/GraphlangServer/Client.lean` | Thin wire clients connecting over TCP/WebSocket to `graphlang-node` (which owns the on-disk filestore) |

From Lean itself, you can either connect to a running `graphlang-node` via `GraphlangServer.Client`, or embed `GraphlangEngine` directly against a local `.pudding` filestore with no network hop.
