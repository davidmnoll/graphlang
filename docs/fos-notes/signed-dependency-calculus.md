# Consolidated Formal Specification: Signed Dependency & Residuation Calculus (`(+L, -R)`) and Implementation Delta

> [!NOTE]
> **Status:** Working formal specification consolidated from the research brief and seven mechanical experiment suites in [scratch/](file://.gemini/antigravity-cli/brain/75afd016-d5ae-4c9a-b7dd-9f86c734f624/scratch/). The semantics are **not yet closed**: Section 7 lists the exact compositionality theorems slated for Lean 4 formalization before any production kernel changes.

### Epistemic Status Tags Used Throughout

* **[Proven]** — Established by complete mathematical argument (ready to mechanize in Lean 4).
* **[Verified]** — Mechanically tested across finite/fuzz cases in the scratch suites ([exp_carry_and_scopes.py](file://.gemini/antigravity-cli/brain/75afd016-d5ae-4c9a-b7dd-9f86c734f624/scratch/exp_carry_and_scopes.py), [exp_semantics_v2.py](file://.gemini/antigravity-cli/brain/75afd016-d5ae-4c9a-b7dd-9f86c734f624/scratch/exp_semantics_v2.py), [exp_card_residuation.py](file://.gemini/antigravity-cli/brain/75afd016-d5ae-4c9a-b7dd-9f86c734f624/scratch/exp_card_residuation.py), [exp_heyting_cps.py](file://.gemini/antigravity-cli/brain/75afd016-d5ae-4c9a-b7dd-9f86c734f624/scratch/exp_heyting_cps.py), [unified_kernel.py](file://.gemini/antigravity-cli/brain/75afd016-d5ae-4c9a-b7dd-9f86c734f624/scratch/unified_kernel.py), [fused_kernel.py](file://.gemini/antigravity-cli/brain/75afd016-d5ae-4c9a-b7dd-9f86c734f624/scratch/fused_kernel.py), [exp_monotone_linear_total.py](file://.gemini/antigravity-cli/brain/75afd016-d5ae-4c9a-b7dd-9f86c734f624/scratch/exp_monotone_linear_total.py), [exp_dep_mult_obs.py](file://.gemini/antigravity-cli/brain/75afd016-d5ae-4c9a-b7dd-9f86c734f624/scratch/exp_dep_mult_obs.py), [exp_four_investigations.py](file://.gemini/antigravity-cli/brain/75afd016-d5ae-4c9a-b7dd-9f86c734f624/scratch/exp_four_investigations.py)).
* **[Proposed]** — Design hypothesis consistent with current tests, not yet proven under arbitrary composition.
* **[Open]** — Unresolved seam or required Lean 4 proof obligation.

---

## 1. Recursive Node Universe, Polarity, and Information Order

### 1.1 Pure Node Syntax & Neutral Singleton Tower
The committed object universe is pure finite sets of ordered pairs:
$$N = \mathcal{P}_{\text{fin}}(N \times N), \qquad 0 \triangleq \varnothing, \qquad b_0 \triangleq \{(0, 0)\} = 1, \qquad b_{k+1} \triangleq \{(b_k, b_k)\}.$$

* **[Proven]** Every row $(L, R)$ follows **`(+L, -R)`** polarity (matching [FosKernel.lean](file://fos/shared/kernel/FosKernel.lean#L56-L63) and [docs/language-design.md](file://fos/docs/language-design.md#L101)): provision/codomain/type on the **left** ($+L$), requirement/domain/source on the **right** ($-R$).
* **[Proven]** For every $k \in \mathbb{N}$, the neutral singleton tower $b_k$ satisfies simultaneously:
  1. $b_k \neq 0$ and $b_i \neq b_j$ for $i \neq j$;
  2. $|b_k| = 1$ under $|N| = \sum_{(L,R)\in N} |L|^{|R|}$ (base $0^0 = 1$, step $1^1 = 1$);
  3. $\mathrm{alg}(b_k) = 0$ under signed dependency accounting $(+L - R)$.
* **[Verified]** Naive tree traversal of $b_k$ visits $2^k$ paths while its DAG has $k+1$ nodes; implementations **must** hash-cons / memoize nodes (already done in [shared/kernel/kernel.rs](file://fos/shared/kernel/kernel.rs#L67-L93)).

### 1.2 Alignment of the Three Row Interpretations (`(A, 1)` Fix)

| Pure Row `(L, R)` | Type ($L^R$) | Cardinality | Dependency ($L - R$) | Constraint ($R \le L$) |
|---|---|---|---|---|
| `(0, 0)` | $0^0 = 1$ | $1$ | $0$ | $0 \le 0$ (trivial) |
| `(A, 0)` | $A^0 = 1$ | **$1$** (not $|A|$) | $+A$ | $0 \le A$ (vacuous!) |
| **`(A, 1)`** | $A^1 \cong A$ | **$|A|$** | $+A - 0 = +A$ | **$1 \le A$** ($A$ inhabited / provision) |
| `(0, A)` | $0^A = \neg A$ | $1$ if $|A|=0$, else $0$ | $-A$ | $A \le 0$ (refutation) |
| `(1, A)` | $1^A = 1$ | $1$ | $-A$ | $A \le 1$ (obligation / weakening) |
| `(B, A)` | $B^A$ | $|B|^{|A|}$ | $+B - A$ | $A \le B$ (function / entailment) |

* **[Proven]** **`(A, 1)`** (where $1 = b_0 = \{(0, 0)\}$), **not `(A, 0)`**, is the unique row where all three readings agree on a positive provision of $A$ (`|(A, 1)| = |A|`, `alg = +A`, and `1 ≤ A` composes transitively with `A ≤ B` to yield `1 ≤ B`).

### 1.3 Bounded-Complete Information CPO ($\bot \neq 0$) & Strict vs. Reflexive Order
During evaluation and constraint solving, partial information lives in:
$$\mathsf{PNode} \;\triangleq\; \bot \;\mid\; \mathsf{KNOWN}\big(\mathrm{Map}[\mathrm{TotalKey},\, \mathsf{PNode}]\big)$$
with empty node $0 \triangleq \mathsf{KNOWN}(\varnothing)$ strictly above unknown $\bot$: $\bot \sqsubset_{\text{info}} 0$.

* **[Proven / Verified]** (`fused_kernel.py` Suite 1): Under `m1 ⊑ m2` iff $\mathrm{dom}(m_1) \subseteq \mathrm{dom}(m_2) \land \forall k \in \mathrm{dom}(m_1),\, m_1[k] \sqsubseteq m_2[k]$, `info_join` ($\sqcup$) forms a **bounded-complete CPO**: idempotent, commutative, associative, antisymmetric, exact LUB ($a \sqsubseteq b \iff a \sqcup b = b$, and $a, b \sqsubseteq u \implies a \sqcup b \sqsubseteq u$), raising `CLASH` iff no upper bound exists.
* **[Proven / Verified]** (`exp_heyting_cps.py` Part 1): Strict `<` breaks residuation at $(C=1, A=0, B=1)$ ($1 \land 0 < 1$ is true, $1 < (0 \Rightarrow 1) = 1$ is false). Therefore:
  * **Strict `<` / `⊏`** governs **computational progression** ($\Gamma_0 \sqsubset \Gamma_1 \sqsubset \cdots$, inductive decrease, coinductive progress).
  * **Reflexive closure `≤ = (< ∨ =)`** governs **entailment and residuation** ($W \otimes A \le B \iff W \le B^A$).

---

## 2. Bi-Interpreted `W ≤ T`, Dependent $\Sigma$/$\Pi$, and Multiplicity (`6` vs. `9` vs. `3`)

### 2.1 Left = Cardinality/Type, Right = Residuation/Inhabitant
In a statement-workspace constraint `(T, W)` (read $W \le T$):
* **Left ($T$)** uses the **Type / Cardinality** interpretation.
* **Right ($W$)** uses the **Inhabitant / Residuation** interpretation.
* **Core Residuation Law:**
  $$W \;\le\; \Pi_{x:A}\, B(x) \quad\Longleftrightarrow\quad \forall a \le A,\; (W \mathbin{@} a) \;\le\; B(a)$$
  where evaluating $W \mathbin{@} a$ uses `info_join` across matching rows (`0` matches $\to \bot$ fails $\le$; $\ge 2$ conflicting outputs $\to \mathrm{CLASH}$ fails $\le$).

* **[Proven / Verified]** (`unified_kernel.py` Test A, `exp_dep_mult_obs.py` Part 1):
  * For every closed finite type $T \in \mathcal{P}_{\text{fin}}(N \times N)$, the count of extensional pure-Node inhabitants $\{W \mid W \le T\}$ equals $|T| = \sum_{(L,R)\in T} |L|^{|R|}$ identically (verified on `0, 1, 2, 3, 0^2, 2^0, 2^1, 2^2, 3^2, 2^3, (2^2)^2 = 16`, and mixed `1 + 2^2 = 5`).
  * **Dependent Sum:** $\Sigma_{x:A} B(x) \triangleq \{(B(a), b_a) \mid a \in A\}$ is an ordinary multi-row node with cardinality $\sum_{a \in A} |B(a)|^1 = \sum_{a \in A} |B(a)|$ and pure 1-row inhabitants $\{(w, a)\}$.
  * **Dependent Product:** $\Pi_{x:A} B(x)$ (a single scoped row $\{(B(x), x{:}A)\}$) has cardinality $\prod_{a \in A} |B(a)|$, collapsing to $|B|^{|A|}$ when $x$ is unused.
  * **Cartesian Product Emerges:** $A \times B \cong \Pi_{b:\mathsf{Bit}}\, (\text{if } b \text{ then } A \text{ else } B)$ recovers $|A| \cdot |B|$ (verified `Bit → (2, 3)` gives $|\Sigma| = 5$, $|\Pi| = 6$; `3 → (0, 2, 3)` gives $|\Sigma| = 5$, $|\Pi| = 0$).

### 2.2 Investigation 2: Distinguishing $2A$, $A^2$, and Diagonal $\Delta(A)$ (for $|A| = 3$)

**[Proven / Verified]** (`exp_four_investigations.py` Investigation 2): For $|A| = 3$, three distinct constructions correspond to three distinct cardinalities and resource roles:

| Construction | Type Expression | Pure-Node Inhabitant Shape | Cardinality ($|A|=3$) | Relationship to `CarryBag` & Resources |
|---|---|---|---|---|
| **Two distinguishable alternatives** ($2A$) | $\Sigma_{b:\mathsf{Bit}}\, A = \{(A, b_0), (A, b_1)\}$ | 1-row injection $\{(a, b_0)\}$ or $\{(a, b_1)\}$ | **$6$** | Coproduct choice (holds **1** value + tag of which slot). |
| **Two independently supplied values** ($A^2$) | $\Pi_{b:\mathsf{Bit}}\, A = \{(A, \mathsf{Bit})\}$ | 2-row table $\{(a_i, b_0), (a_j, b_1)\}$ | **$9$** | Linear 2-copy bundle (`CarryBag` holding **2 independent** values). |
| **Two copies of the same value** ($\Delta(A)$) | Image of $\Delta : A \to A^2$ ($w(b_0) = w(b_1)$) | Constant 2-row table $\{(a_i, b_0), (a_i, b_1)\}$ | **$3$** | Strict subset $\Delta(A) \subsetneq A^2$ (contraction / diagonal duplication). |

* **[Verified]** (`exp_carry_and_scopes.py` Part 1): Binary carry/borrow $W_n(x) = \{(P_k(x), b_k) \mid \text{bit } k \text{ of } n = 1\}$ with $P_{k+1}(x) = \{(P_k(x), b_0), (P_k(x), b_1)\}$ gives canonical $O(\log n)$ representations with $|W_n(A)| = n|A|$ (as coproduct type $\Sigma_{i:\mathrm{Fin}(n)} A$) and $n$-leaf address trees (as inhabitants of $A^{\mathrm{Fin}(n)} = \Pi_{i:\mathrm{Fin}(n)} A$). Both `carry_add` ($n \to n+1$) and arbitrary middle `borrow_take` ($n \to n-1$) emit exact invertible reindexing bijections $\sigma : \mathrm{Addr}_{\text{old}} \xrightarrow{\sim} \mathrm{Addr}_{\text{new}}$ (verified over 80 randomized steps + full drain to $0$).

---

## 3. Scoping, Heyting Separation, and Three Distinct Dualities

### 3.1 Scoped Variable & Effect Unification
* **[Proposed / Verified]** (`exp_carry_and_scopes.py` Part 2): Introducing a hypothetical variable/effect of type $A$ across a scope boundary creates:
  * **Parent:** negative obligation `(1, A)` (stored in Parent's `CarryBag` $W_n$ so sibling scopes demanding $A$ carry/borrow cleanly without losing individual references);
  * **Child:** positive provision `(A, 1)` linked to Parent's boundary handle.
* Child consuming `(A, 1)` does **not** discharge Parent's obligation; premature export of a Child result depending on an undischarged obligation is blocked (must either wait for Parent discharge or package as a closure `(R, A)`).
* Parent handler `(A, B)` transfers `-A + (A - B) = -B` outward while recording the forwarding witness inward.

### 3.2 Genuine Heyting Separation & Direct Values vs. Consumer Interactions
* **[Proven / Verified]** (`exp_heyting_cps.py`, `fused_kernel.py` Suite 3):
  * Nested scope boundaries **must not** flatten `-(-A) = A`: all three of $A \to \neg\neg A$, $\neg\neg\neg A \to \neg A$, and $\neg\neg A \to A$ have flattened weight `0`, yet in $H_3 = \{0 < a < 1\}$ (where $a < \neg\neg a = 1$) and in scoped proof search:
    * $A \to \neg\neg A$ and $\neg\neg\neg A \to \neg A$ are **provable** for arbitrary hypothetical $A$;
    * $\neg\neg A \to A$ is **unprovable** for arbitrary hypothetical $A$ without $\mathsf{Dec}(A) = A + \neg A$;
    * $\mathsf{Dec}(A) \to (\neg\neg A \to A)$ is **provable and executable as a closure** (and automatically derived for closed finite types `0, 1, 2`).
  * Generalizing $\neg\neg A = \{(0, \{(0, A)\})\}$ to arbitrary answer type $R$ yields the continuation/effect monad $\mathsf{Cont}_R(A) = \{(R, \{(R, A)\})\}$: `return` is `doubleNegIntro`, `bind` constructs via scoped cancellation, `Cont_R(A) → A` is unconstructible for opaque $R$, and `runCont_A : Cont_A(A) → A` succeeds only once a handler closes the boundary at $R = A$. For $|Bit|=2, |R|=2$, $|Bit| = 2$ vs. $|\mathsf{Cont}_2(Bit)| = 16$ (2 lifted direct values vs. 14 effectful consumer interactions like `abort` and multi-shot `both_or`).

### 3.3 Investigation 4: Three Distinct Operations (Why Heyting $\neg$ Cannot Drive $\nu F$)

**[Proven / Verified]** (`exp_four_investigations.py` Investigation 4): **Heyting negation**, **polarity reversal**, and **observational duality** are three strictly distinct operations:

| Operation | Definition | Involutive? | Valid Role |
|---|---|---|---|
| **1. Heyting negation** ($\neg A$) | $\{(0, A)\} = A \Rightarrow 0$ | **No** ($a < \neg\neg a$ in $H_3$) | Refutation; idempotent closure $\neg\neg$ / CPS boundary $\mathsf{Cont}_R$. **Fails** $\nu F = \neg\mu Y.(\neg F(\neg Y))$: on constant $F(X) = a$ in $H_3$, true $\nu F = a$, while $\neg\mu Y.(\neg a) = \neg 0 = 1 \neq a$. |
| **2. Polarity reversal** ($\mathsf{flip}$) | $\{(R, L) \mid (L, R) \in N\}$ ($\mathcal{C}^{\mathrm{op}}$) | **Yes** ($\mathsf{flip}^2 = \mathrm{id}$) | Categorical opposite: reverses $R \le L$ and $L - R$; initial algebras in $\mathcal{C}$ dualize to terminal coalgebras in $\mathcal{C}^{\mathrm{op}}$. Recovers $\nu X.\, a = a$ in $H_3^{\mathrm{op}}$. |
| **3. Observational duality** | Constructive pairing $\nu F \times \mathsf{Obs}_F \to A$ | N/A (adjunction) | Pairs coinductive streams with **ordinary inductive** observation paths ($\mathsf{Obs}_{\mathsf{Stream}} = \mu Y.\,(1 + Y) \cong \mathbb{N}$). Uses **zero** double-negation elimination; valid in every intuitionistic logic. |

---

## 4. Higher-Order Dependent Multiplicity & Proof Admissibility

### 4.1 Investigation 3: Semiring Usage Compilation (`+`, `case`, `×`)
**[Verified]** (`exp_dep_mult_obs.py` Part 2, `exp_four_investigations.py` Investigation 3): Resource usage of a variable $x$ inside a witness $w$ compiles to an **ordinary `Nat`-valued witness** evaluated by the existing `eval_lfp` solver:

$$\begin{aligned}
\mathrm{usage}(\mathsf{var}(x), x) &= 1, \qquad \mathrm{usage}(\mathsf{var}(y), x) = 0 \;(y \neq x),\\
\mathrm{usage}(\mathsf{case}(s, \{t_i \Rightarrow e_i\}), x) &= \mathrm{usage}(s, x) + \mathsf{case}\big(s,\; \{t_i \Rightarrow \mathrm{usage}(e_i, x)\}\big),\\
\mathrm{usage}(\mathsf{app}(fn, arg), x) &= \mathrm{usage}(fn, x) + \mathbf{m_{\mathrm{param}}(fn)} \times \mathrm{usage}(arg, x).
\end{aligned}$$

* **Dependent first-order (`f False x = ()`, `f True x = (x, x)`):** `usage_f(b)` evaluates via `eval_lfp` to `(0, 2)`, matching dependent return type `Out(b) = (1, A × A)` and drawing $W_0(A)$ vs. $W_2(A)$.
* **Mutually exclusive linear branches (`g b x = case b { False => inl(x), True => inr(x) }`):** `usage_g(b)` evaluates to `(1, 1)` $\implies$ strictly linear (`= 1`) with no ad-hoc `max` rule.
* **Higher-order closure scaling (`twice f = (f (), f ())`, `example x = twice (\_ -> x)`):** Even though $x$ appears syntactically once, multiplicative scaling via `W_MUL` computes `usage(example, x) = 2 × 1 = 2`, rejecting linear `x :_1 A` and requiring `x :_2 A`. Dependent higher-order `repeat_b b (\_ -> x)` computes `(0, 2)`.
* **[Open]** Deciding `usage(n) == m(n)` for **infinite** domains (`n : Nat`, e.g., `replicate n x`) requires symbolic/inductive conversion in the solver rather than finite case evaluation.

### 4.2 Multiplicity Governs Proof Admissibility (`runCont` Theorem)
* **[Proven / Verified]** (`exp_monotone_linear_total.py` Part 2): For $\forall A.\;((A \to A) \to A) \to A$:
  * In **unrestricted** intuitionistic logic, `runCont = λc. c(λx. x)` and `runCont' = λc. c(λx. c(λy. y))` both typecheck parametrically yet evaluate to `True` vs. `False` on `c = λk. not (k False)` (6 normal inhabitants already at $\le 3$ uses of `c`).
  * Under **linear (`= 1`)**, **affine (`≤ 1`)**, OR **relevant (`≥ 1`)** multiplicity, `λc. c(λx. x)` is **unique** (breaking uniqueness requires *both* contraction on `c` and weakening on `x`).

---

## 5. Unified Solver `solve(Γ, T, W)`, Executable Witnesses, and `μ`/`ν` Totality

### 5.1 Monotone Solution-Space Refinement (Reverse Inclusion)
* **[Proven / Verified]** (`exp_monotone_linear_total.py` Part 1): A single-witness greedy solver breaks monotonicity (`⊥ ⊑ True` yet `solve(Bit, ⊥) = False ⋢ True`). Replacing single choice with the **remaining solution space (coproduct)** restores exact monotonicity under reverse inclusion:
  $$\Gamma_1 \sqsubseteq_{\text{info}} \Gamma_2 \;\land\; W_1 \sqsubseteq_{\text{info}} W_2 \;\Longrightarrow\; \mathrm{Sol}(\Gamma_2, T, W_2) \subseteq \mathrm{Sol}(\Gamma_1, T, W_1),$$
  with $\mathrm{Sol}(p_1 \sqcup p_2) = \mathrm{Sol}(p_1) \cap \mathrm{Sol}(p_2)$ (`4 → 2 → 1 → 0` verified on `Bit → Bit`).
* **[Verified]** (`fused_kernel.py` Suites 2, 4, 5): All four modes (`Verification`, `Proof Search`, `Inference`, `Bidirectional Refinement`) specialize the same `(T, W)` constraint relation. Every emitted witness is independently verified by linear-time `verify_witness` (zero search) and **serves directly as the executable closure** under Scott-monotone Kleene LFP (`lookup_monotone(Γ, q) = ⊔ { v | q' ⊑ q }`), which is provably monotone under workspace extension ($\Gamma_1 \sqsubseteq \Gamma_2$) and required for finite observations (`take`, `nth`) over infinite streams (`nats`).

### 5.2 Investigation 1: `F(X) = X` Counterexample & `μ`/`ν` Polarity
* **[Proven / Verified]** (`exp_four_investigations.py` Investigation 1):
  * **Counterexample:** For $F(X) = X$, both `(X, F(X))` and `(F(X), X)` collapse to `(X, X)`, even though $\mu X.\, X = \bot \neq \top = \nu X.\, X$ in any nontrivial complete lattice. **Raw row orientation alone is insufficient in general.**
  * **Guarded Rank Theorem:** `(X, F(X)) = (F(X), X) ⟺ F(X) = X`. For every strictly guarded functor ($\mathrm{rank}(F(X)) > \mathrm{rank}(X)$), orientation *does* distinguish `μ` from `ν`.
  * **Resolution:** For total guarded types, admissibility rules out $F(X) = X$ anyway; for general unguarded fixed points (or mutual recursion `X = Y, Y = X`), the **enclosing scope/binder modality** must specify least vs. greatest solution.

### 5.3 Totality (`μ`), Observational Productivity (`ν`), and Partiality
* **[Verified]** (`exp_monotone_linear_total.py` Part 3, `exp_dep_mult_obs.py` Part 3):
  * **Partial CPO mode** (`verify_witness`) permits arbitrary monotone `fix` (evaluating `x = x` and `bad = tail(bad)` safely to $\bot \neq 0$).
  * **Total logical proof mode** (`check_total_proof`) enforces:
    1. **Inductive `μ`:** strict structural decrease `arg' <_sub arg` on a `μ`-typed parameter (`add`, `nth` accepted; `x = x`, `x = S(x) : μNat`, `f(x)=f(x)`, `f(x)=f(S(x))` rejected).
    2. **Coinductive `ν` (Observational Productivity + Compositional Totality):** every recursive occurrence must be guarded under a productive constructor, **AND** every payload inside that constructor must itself satisfy `check_total_proof`, ensuring every finite observation `obs ∈ Obs_F` reaches a total (`⊥`-free) value. This accepts `x = S(x) : νCoNat` and `nats : Nat → νStream`, while rejecting `x = x`, `bad = tail(bad)`, `fake = S(loop)`, `badStream = Cons(loop, badStream)` (strictly growing spine with all-`⊥` elements!), and `halfBad = Cons(0, badStream)`.

---

## 6. Minimal Syntax Audit: Derived Structure vs. Beyond-Syntax Information

| Semantic Distinction | Derived purely from `N = P_fin(N × N)`? | Information Required Beyond Raw Node Shape |
|---|---|---|
| `0`, `1`, neutral tower `b_k`, `Sum`, `Arr`, `Σ`, `CarryBag` $W_n$ | **Yes** | None (row arity + `b_k`). |
| `μ` vs. `ν` on guarded functors | **Yes** (orientation `(X, F(X))` vs. `(F(X), X)`) | **Enclosing scope/binder polarity** needed for unguarded $F(X) = X$ or mutual recursion. |
| Unknown `⊥` vs. empty type `0 = ∅` | **Not in syntax** | **Workspace state** ($q \notin \mathrm{dom}(\Gamma)$ vs. `KNOWN(∅)`). |
| Multiplicity grades (`0, 1, 2, m(b)`) | **Yes** (ordinary `Nat` expressions + `W_m`) | **Binder/scope discipline** specifying linear/affine/relevant/graded policy. |
| Data constructor vs. function elimination | **No** (if undeclared defaults to data, monotonicity breaks!) | **Monotone scope declaration** (`⊥ ⊑ Constructor` vs. `⊥ ⊑ Function`; both = `CLASH`) or explicit modality. |
| Total proof vs. partial CPO computation | **No** (same witness syntax `w_fix`) | **Checking modality** (`total_proof` vs. `partial_eval`). |

---

## 7. Implementation Delta to `docs/language-design.md` and `shared/kernel/FosKernel.lean`

*(No production files have been modified; this section maps the exact gap and Lean 4 formalization roadmap.)*

### 7.1 Delta to [docs/language-design.md](file://fos/docs/language-design.md)

| Area in `docs/language-design.md` | Current State | Proposed Update / Alignment |
|---|---|---|
| **Nodes & polarity** ([L9-L15](file://fos/docs/language-design.md#L9-L15), [L101-L104](file://fos/docs/language-design.md#L101-L104)) | `(type, proof)` / `(constructor, projection)`; `0 = ∅`, `1 = {(0,0)}`; nullary tag `(T, 1)` proposed. | Aligns directly with `(+L, -R)` and our **`(A, 1)` provision fix**. Explicitly state the bi-interpretation: Left = cardinality/type ($L^R, \Sigma, \Pi$), Right = residuation/inhabitant, row `(T, W)` = $W \le T$. |
| **Exponent view** ([L448-L453](file://fos/docs/language-design.md#L448-L453)) | "Expansion laws, composition laws, categorical foundation, and choice semantics remain unselected." | Specify $|N| = \sum |L|^{|R|}$, neutral unit tower $b_k$ ($|b_k|=1, \mathrm{alg}=0$), $\Sigma$/$\Pi$ cardinalities, and the $2A$ vs. $A^2$ vs. $\Delta(A)$ split. |
| **Silence vs. bottom** ([L82-L85](file://fos/docs/language-design.md#L82-L85), [L397-L398](file://fos/docs/language-design.md#L397-L398)) | "Silence is not a failed check or refutation"; "Empty graph structure is not automatically logical bottom." | Formalize via bounded-complete CPO `PNode` (`⊥ <_info 0`) + Scott-monotone lookup $\Gamma_{\text{mono}}$ + reverse-inclusion solution sets (`Sol₂ ⊆ Sol₁`) for `resolveAll` superposition. |
| **Modalities & recursion** ([L110](file://fos/docs/language-design.md#L110), [L296-L310](file://fos/docs/language-design.md#L296-L310)) | "No blanket cycle rejection... local checking policy determines admissibility." | Split cleanly into **Partial CPO modality** vs. **Total Proof modality** (`μ` strict decrease + `ν` observational productivity), and separate **Heyting `¬`** / **`Cont_R`** from **polarity `flip`** and **resource multiplicity**. |
| **Products & sums** ([L415-L425](file://fos/docs/language-design.md#L415-L425)) | "Demonstrate products and sums using ordinary row semantics." | Record $\Sigma_{b:\mathsf{Bit}}$ (coproduct $A + B$) and $\Pi_{b:\mathsf{Bit}}$ (Cartesian product $A \times B$) arising from the same `Bit`-indexed family. |

### 7.2 Delta to [shared/kernel/FosKernel.lean](file://fos/shared/kernel/FosKernel.lean) & Lean 4 Formalization Roadmap

What [FosKernel.lean](file://fos/shared/kernel/FosKernel.lean), [FosNat.lean](file://fos/shared/kernel/FosNat.lean), and [FosRecord.lean](file://fos/shared/kernel/FosRecord.lean) **already provide**:
* `Core` coalgebraic model with `zero`, `one`, `ofRows`, `ext`, and bisimulation `ObservationModel` (including coinductive `omega` at [FosKernel.lean](file://fos/shared/kernel/FosKernel.lean#L946-L976)).
* `index n` positional keys ([FosKernel.lean](file://fos/shared/kernel/FosKernel.lean#L148-L162)), `FrameAt` / `Bound` scoping ([L419-L510](file://fos/shared/kernel/FosKernel.lean#L419-L510)), `NatProof.cycle_cannot_close` ([FosNat.lean](file://fos/shared/kernel/FosNat.lean#L143-L150)), and `RecordLookup.Forward` alias forwarding ([FosRecord.lean](file://fos/shared/kernel/FosRecord.lean#L13-L38)).

**Concrete Lean 4 Proof Targets (ordered to test compositionality before modifying production code):**
1. **Neutral Tower & CarryBag Bijection (`FosCarry.lean`):** Define `unitTag k` ($b_0 = \mathsf{one}$, $b_{k+1} = \mathsf{singleRow}\, b_k\, b_k$), prove `unitTag_inj`, `card (unitTag k) = 1`, `alg (unitTag k) = 0`, and prove `carry_add` / `borrow_take` preserve canonical $W_n(x)$ with exact address bijection $\sigma$ (connecting $\sigma$ directly to `FosRecord.lean`'s `Forward`).
2. **Bounded-Complete CPO & Scott-Monotone Lookup (`FosOrder.lean`):** Formalize `PNode`, prove `info_leq` is a partial order with `BOT <_info zero`, prove `info_join` satisfies LUB axioms, and prove `lookup_monotone` preserves monotonicity of Kleene LFP under workspace extension $\Gamma_1 \sqsubseteq \Gamma_2$.
3. **Cardinality–Residuation & $\Sigma/\Pi$ Soundness (`FosResiduation.lean`):** Formalize `W ≤ T` over pure nodes and prove `# {W | W ≤ T} = card T` for finite types, plus $|\Sigma_A B| = \sum_a |B(a)|$ and $|\Pi_A B| = \prod_a |B(a)|$.
4. **Graded Higher-Order Usage & Linear Uniqueness (`FosMultiplicity.lean`):** Prove soundness of multiplicative usage scaling (`usage(app f a) = u(f) + m(f) * u(a)`) under $\beta$-reduction, and mechanize the uniqueness of `λc. c(λx. x)` for linear/affine/relevant $\forall A.((A \multimap A) \multimap A) \multimap A$.
5. **Subject Reduction & Observational Productivity (`FosTotal.lean`):** Prove that `check_total_proof` implies (a) finite termination to a total value for `μ` derivations, (b) finite-step total convergence for every inductive observation `obs ∈ Obs_F` on `ν` derivations (excluding `badStream = Cons(loop, badStream)`), and (c) logical soundness (`¬ ∃ w, check_total_proof ∅ 0 w`) under arbitrary composition.
