# goldbach-cubic-moment-lean

Lean 4 + Mathlib formalisation of reusable infrastructure for the **cubic eighth-moment**
problem (Weyl sums of a cubic polynomial and the 8-tuple collision count), extracted from a
"cut" of the cubic eighth-moment claim on [goldbach.tech](https://www.goldbach.tech) and from
the discussion threads
[`#5737`](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/5737),
[`#7063`](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/7063),
[`#7418`](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/7418)
of [`CGandGameEngineLearner/goldbach-proofs`](https://github.com/CGandGameEngineLearner/goldbach-proofs).

All declarations are **verified by `lake env lean`** against pinned Mathlib with Lean 4.36.0:
no `sorry`, no `native_decide`, no extra axioms.

## Contents

Two documents:
* [GoldbachCubicMoment.lean](GoldbachCubicMoment.lean) — the verified module;
* [D8-EQUIVALENCE.md](D8-EQUIVALENCE.md) — what the cut is equivalent to, what is proved, what is open.

### `DivisorBound` 鈥?divisor growth
* `tau_le_rpow` and friends: for every `未 > 0` there is `C` with `蟿(n) 鈮?C 路 n^未`.
  Unconditional, no limits: the constant is produced by induction over prime powers.

### `DivisorBound.R2` 鈥?sums of two squares
* `r鈧?R) 鈮?4蟿(|R|) + 4` for the number of representations of `R` as a sum of two squares,
  proved through `Prime.dvd_or_dvd` and union bounds (`Finset.card_biUnion_le_card_mul`) rather
  than the Gaussian-integer UFD; classifies by whether the odd part is `1 mod 4`.
* `sum_r2pair_eq`, `sumSq_moment_le`: `危_m r鈧?m) = N虏` and `危_m r鈧?m)虏 鈮?L鈧?N虏`.

### `DivisorBound.CubicSupport` 鈥?the cubic layers
* **Layer A** 鈥?`quad_eq`, `fiber_le_two`, `cube_sum_factor`.
* **Layer B** 鈥?theta series, Parseval, and the symmetric invariants
  `4Q = S虏 + U虏 + V虏 + W虏`, `16T = S鲁 + 3S(U虏+V虏+W虏) + 6UVW`.
* **Layer C** 鈥?the Hadamard identities, the 2-vs-2 defect factorisation
  `饾挓 = h鈦?+ 3k虏 鈭?4hl = 3(2h x鈧?鈭?h虏 鈭?k)(2h x鈧?鈭?h虏 鈭?k)`, the triple-powsum polynomial,
  and the fibre bounds
  * `fourth_fibre_card_le : fibre.card 鈮?12 (蟿(|8T 鈭?6SQ + S鲁|) + 蟿(|4Q 鈭?S虏|) + 1)`,
  * hence `R鈧?S,Q,T) 鈮?12 max 蟿` and `R鈧?鈮猒蔚 M^蔚`.
* **Moment identities** 鈥?  `E8_eq_collisions`, `E4_eq_sum_r4 : E鈧?= 危_v r鈧?v)虏`,
  `sum_sq_sq_le : (危 a虏)虏 鈮?(危 a)(危 a鲁)`, `E4_sq_le : E鈧劼?鈮?|A|鈦?危_v r鈧?v)鲁`,
  `sum_r4_cube_eq : 危_v r鈧?v)鲁 = #{(x,y,z) : 危x鲁 = 危y鲁 = 危z鲁}`.
* **6-difference rectangles** (`#5737` 搂2/搂4) 鈥?`cubeDiffs`, `rectSet`, `rectCount` (`饾挰(V)`),
  `rStar` (`r_*`), `rectSum`, `rectCount_le_witness`, `witnessSet_card_le_split`,
  `rectCount_le_rectSum`, `rStar_le_tau`, and the algebraic identity
  `cubic_same_sum_identity : P(u)+P(v)鈭扨(w)鈭扨(z) = (3ah+2b)(u鈭抴)(u鈭抸)`.
* **The `D8` reduction skeleton** 鈥?the frozen non-degeneracy conditions `F0`鈥揱F6`,
  `viSet 鈯?collisionSet`, `collisionSet 鈯?viSet 鈭?badSet`, the split of `badSet` into six
  violation classes, `collision_card_le_viSet_add` (`E鈧?鈮?|饾挶| + C M^蔚 N鈦礰, the conditional form
  of CMR 搂4 eq (4)), and both directions of `E鈧?鈮?M^蔚N鈦?鉄?|饾挶| 鈮?M^蔚N鈦礰 modulo the six
  violation bounds.

## What is *not* here

Three analytic inputs are deliberately **not** formalised; two are recorded as explicit
interfaces (`RectangleBound`, `D8ViolationBound`) so that the reduction above is
machine-checkable and the gap is visible:

1. **The rectangle-to-moment step.** The two Cauchy鈥揝chwarz steps and the H枚lder step that give
   `E鈧?鈮?L虏N鈦答潚?V)^{1/3} + L N^{17/3}` are, as far as we could determine, not written down in
   any public source: the inequality appears only as a conclusion (`#5737` 搂2 and the
   `goldbach-eighth-moment-notes` README table).
2. **The six violation bounds** `#V_i 鈮?M^蔚 N鈦礰 of the `D8` reduction.
3. **`E鈧?鈮?M^蔚 N鈦礰** itself. At `M 鈮?N虏` this is stronger than Hughes鈥揥ooley's
   `M^{1+蔚} N鈦?= N鈦禶 by a full factor of `N`.

The last point matters: the `CubicMomentResearch` community release
(`CMR_Community_Release_20261202/01_D8_Equivalence_and_Integer_Branches.md`, 2026-12-02)
states that this `D8` problem **remains open**. The frozen target of the cut this code grew out
of is exactly that statement, so it cannot be closed with present techniques; this repository is
offered as reusable verified infrastructure, not as a proof.

## Build

With Lean `v4.36.0` and its matching Mathlib revision, inside any Lake project depending on
Mathlib:

```bash
lake env lean GoldbachCubicMoment.lean
```

Full elaboration takes roughly 30 s on a warm cache.

## Licence

Apache 2.0 (see `LICENSE`).

## Update 2026-12-03 — the rectangle chain of `#5737` §2 is now formalised

A reconstruction of the two-Cauchy–Schwarz-plus-Hölder derivation of

```
E₄ ≪ L² N⁴ 𝒬(V)^{1/3} + L N^{17/3}
```

was communicated in `#5737` on 2026-12-03 (author: `Flatseafly`, "independent reconstruction, not
the historical manuscript"). Its integer-power skeleton is now machine-checked:

| Declaration | Statement |
|---|---|
| `wgt` / `sSum` / `bSum` / `rSum` | the endpoint weight `W_t(x,y) = r_*(t−x³+y³)1_{x≠y}`, the row sums `S_t`, the pair correlations `B_t` and the weighted rectangle sum `R_t` |
| `sSum_sq_le` | first Cauchy–Schwarz: `S_t² ≤ N Σ_{y,y'} B_t` |
| `bsum_sq_le` | second Cauchy–Schwarz: `(Σ B_t)² ≤ N² Σ B_t²` |
| `bsum_sq_eq_rSum` | `Σ_{y,y'} B_t² = R_t` |
| **`sSum_pow_four_le`** | **`S_t⁴ ≤ N⁴ R_t`** (the reconstruction's inequality (1)) |
| `rectSum_le_chordMax_pow` | `rectSum ≤ L⁴ 𝒬(V)` |
| `rStar_le_tau`, `sum_rStar_eq` | `r_*(v) ≤ 4τ(\|v\|)`, and `Σ_v r_*(v) = N(N−1)` |
| `sum_wgt_le` | `Σ_t W_t(x,y) ≤ N(N−1)` |
| `cube_injective` | `z ↦ z³` is injective on `ℤ` |
| `fibre5N_card_le` | **each `(z,h,k)` has at most `L²` supported five-tuples** |
| `proj5N_mem_rectSet` | every supported five-tuple projects into the rectangle set |
| **`rSum5N_le_rectCount`** | **`Σ_t R_t^{nd} ≤ L⁶ 𝒬(V)`** (the reconstruction's inequality (2)) |
| `rSum5All_le_split` | `Σ_t R_t ≤ Σ R_t^{nd} + Σ R_t^{x=x'} + Σ R_t^{y=y'}` |
| `sSum_cube_le` | `(Σ S²)³ ≤ (Σ S)² (Σ S⁴)` (two ordinary Cauchy–Schwarz steps, no Hölder API) |
| `sum_sSum_le` | `Σ_t S_t ≤ N⁴` |
| `sum_sSum_pow_four_le` | `Σ_t S_t⁴ ≤ N⁴ Σ_t R_t` |
| **`sSum_cube_le_rSum`** | **`(Σ S²)³ ≤ (Σ S)² · N⁴ · Σ_t R_t`** |

**The chain is closed.** The integer form of the reconstruction's §6,

```
(Σ_t S_t²)³ ≤ L⁶ N¹² 𝒬(V) + 2 L³ N¹⁷ ,
```

is `sSum_cube_le_six`. Adding the last three pieces:

| Declaration | Statement |
|---|---|
| `prod5N_diag`, `prod5N_diag_le` | on `x = x'` the corner product collapses to `W(x,y)²W(x,y')² ≤ L³W(x,y)` |
| `prod5N_diagY`, `prod5N_diagY_le` | the `y = y'` analogue |
| `diagBox`, `sum_diag_reindex`, `diagBox_sum_eq` | reindexing the diagonal class onto `(a,b,c,t)` (a `sum_bij`) |
| `sum_diag_le`, `sum_diagY_le` | `Σ_{diagonal} W ≤ N³·N(N−1)` |
| `degX_le`, `degY_le` | each degenerate class is `≤ L³N⁴(N−1)` |
| **`rSum5All_le`** | **`Σ_t R_t ≤ L⁶𝒬(V) + 2L³N⁴(N−1)`** (the reconstruction's (2)+(3)) |
| `rSum5All_le'` | the simplified `Σ_t R_t ≤ L⁶𝒬(V) + 2L³N⁵` |
| `rSum_eq_eBox`, **`sum_rSum_eq_rSum5All`** | the `t`-indexed sum equals the five-tuple sum |
| **`sSum_cube_le_six`** | **`(Σ S²)³ ≤ L⁶N¹²𝒬(V) + 2L³N¹⁷`** |

Hence `E_* = Σ_t S_t² ≪ L²N⁴𝒬(V)^{1/3} + 2^{1/3}LN^{17/3}`, with no Hölder API.

Corrections welcome — especially on the `𝒬(V)`-versus-`L_F³/r` reading of the effective rectangle
count.

## Update 2026-12-03 (night) — CMR §3's bivariate value-sum bound, and the HRPC `L_F` engine

### The bivariate value-sum bound (CMR §3)

The analytic input shared by all six violation classes of the `D8` reduction: for a cubic
`P(X) = aX³ + bX² + cX + e` with `a ≠ 0`,

```
#{(u,v) ∈ A² : P(u) + P(v) = t}  ≤  4 τ(|27a²t − 2C₀|),      C₀ = 27a²e + 2b³ − 9abc.
```

| Declaration | Statement |
|---|---|
| `cubic_affine` | `27a²P(u) = U³ + B₀U + C₀` with `U = 3au + b`, `B₀ = 9ac − 3b²` |
| **`cubic_value_sum_factor`** | **`27a²(P(u)+P(v)) − 2C₀ = (U+V)(U² − UV + V² + B₀)`** |
| `affine_sum`, `affine_sq_sub`, `affine_diff_sq`, `affine_inj` | bookkeeping for the affine images |
| `pair_eq_or_swap` | a prescribed sum and product determine the pair up to a swap |
| `valueSumFibre` | `{(u,v) ∈ A² : P(u)+P(v) = t}` |
| `valueSum_dvd` | `(U+V) ∣ (27a²t − 2C₀)` |
| `valueSum_fibre_le_two` | at most two pairs per prescribed nonzero affine sum |
| `int_dvd_card_le` | a set of nonzero divisors of `N` has at most `2τ(|N|)` elements |
| **`valueSum_card_le`** | **the bound above** |

This is the same theorem as `cubic_pair_sum_fiber_bound` in
[`Flatseafly/goldbach-eighth-moment-notes`](https://github.com/Flatseafly/goldbach-eighth-moment-notes)
(`lean/DraftCubicMahlerAffineProof.lean`), reached independently; the two versions can be
cross-checked (theirs carries explicit coefficient bounds, this one gives `4τ(|N|)`).

### The HRPC `L_F` energy engine

`L_F(Z;H) = max_h ‖w_{h,F} * w_{h,F}‖²_{ℓ²}` is the energy of an `h`-step difference count. Its
two abstract inequalities are now machine-checked:

| Declaration | Statement |
|---|---|
| `convMult`, `convE` | the convolution multiplicity and its second-order energy |
| **`convE_ge`** | `(Σ r)² ≤ #S · convE` (Cauchy–Schwarz) |
| **`convE_le`** | `convE ≤ M · Σ r` (maximal multiplicity times total mass) |
| **`cubic_step_diff`** | `4(F(z+h) − F(z)) = 3h(2z+h)² + h³ + 4κh` |
| `step_diff_determines_sq` | for `h ≠ 0` the step difference determines `(2z+h)²` |

**Caveat, recorded deliberately.** `cubic_step_diff` presumes that the index step and the value
step coincide (`z_{i+h} = z_i + h`), i.e. that `Z` is an arithmetic progression. With the AP
structure one gets `r(t) ≤ r₂(4t) ≤ 4τ(4t) ≪ M^ε`, hence `(n−h)² ≤ L_F ≪_ε M^ε n²` — HRPC's
`𝒯₄` at the optimal `η₀ = 2/3 − ε` — **in the AP case only**. For general `Z` the identity fails
(counterexample: `F(z)=z³`, `z=5`, index step `h=1`, value step `3`: the left side is `387` while
the `h`-formula gives `127`), and `𝒯₄` for general `Z` remains open.

### Cross-reference to `#6911`

The `#6911` progress report and its README state: *"尚未突破的核心硬核：任意无结构临界稀疏集合
（N ≍ M^{1/2}）的全局固定幂次节省 κ>0 仍未解决"* — independently the same verdict as the
`N^{17/3}` floor of the `#5737` chain. ### Ported (verified verbatim against pinned Mathlib)

Two of their theorems are now carried in this repository:

* **`cubic_triple_rectangle_fiber_bound`** — `S.card ≤ 24 τ(Δ)²` with
  `Δ = T₁₁ − T₁₀ − T₀₁ + T₀₀ ≠ 0`. This is *rectangle rigidity*: a triple `(u₁,u₂,u₃)` whose
  four corner value-sums over the shift rectangle `{0,h} × {0,k}` are prescribed is determined by
  the discrete second difference up to `24 τ(Δ)²` possibilities. It belongs to the **rectangle /
  `𝒬(V)` side** of the reduction (the "six-difference rectangle" of `#5737` §2), not to the
  violation classes. Ported inline (275 lines, with attribution) together with its support
  lemmas `signedDivisors*`, `cubic_eval_eq`, `cubic_depress`, `triple_newton_poly_eq`.
* **`mahler_affine_sixth_energy_bound`** — for a cubic `P` and `ε > 0` there is `C > 0` such that
  for every `A ⊆ {1,…,M}` the number of pairs `(z,z')` of triples with equal value sums
  `Σ P(z_j) = Σ P(z'_j)` and a common affine-permutation triple is at most `C M^ε |A|³`.
  Ported as the standalone file `MahlerAffineMass.lean` (1387 lines), which also carries
  `mahlerF*`, `mahler_affine_{pair_fiber,family_mass,perm_mass}_bound`, `divisor_bound`,
  `cubic_pair_sum_fiber_bound` and `mahler_affine_S_at_card_le`.

**Scope statement (important).** `mahler_affine_sixth_energy_bound` has the magnitude
`C M^ε N³` that the `F4` row of the `D8` reduction asks for ("two-parameter sixth moment
`O(M^η N³)` times the trivial `N²`"), but it constrains a *different set*: equal **value sums** of
triples with a shared affine shape, whereas the `F4` violation is
`|Σx − Σy| ≤ 2` on **linear sums** of quadruples. The magnitude matches; the set correspondence is
**not established**, so this port does not discharge `N5Bound (fun A => violF4 A P)`. Recording
this explicitly supersedes an earlier over-strong claim in this file.

The same caveat applies to the rectangle side: `cubic_triple_rectangle_fiber_bound` gives the
per-fibre count behind the six-difference rectangle, but the passage from that count to
`RectangleBound`'s `E₄ ≤ C(L²N⁴𝒬(V)^{1/3} + LN^{17/3})` has not been carried out.

Their excluded models (Round 31: `x³ mod L` spread with all sixteen strips distinct but
`C₄^distinct = 0`; Round 32: even global injectivity of `x³ mod L²` with `r_{L²}(c) ≤ 1` gives
`C₄^distinct ≫ S⁵`) show that any `D8` route resting only on local `p`-adic structure must fail.

## Update 2026-12-04 — the `F4` row of the `D8` reduction is now a theorem

CMR's `01_D8_Equivalence_and_Integer_Branches.md` §4 derives the `F4` violation bound
(`N⁵`) from the *two-parameter sixth moment* of the curve `(u, P(u))`, via the Newton identity

```
(U₁+U₂)(U₁+U₃)(U₂+U₃) = (T³ − ΣUᵢ³)/3,        T = U₁+U₂+U₃,
```

obtained after the affine normalisation `Uᵢ = 3a·uᵢ + b`. That derivation is now machine-checked:

| Declaration | Statement |
|---|---|
| `triple_pairwise_product` | `3(U₁+U₂)(U₁+U₃)(U₂+U₃) = T³ − ΣUᵢ³` |
| `pairwise_sums_inj` | a triple is recovered from its three pairwise sums |
| `triple_prod_card_le` | a finite set of triples with fixed product `C ≠ 0` has `≤ (2τ(\|C\|))³` elements |
| **`triple_sixth_moment_le`** | **`#{(u) ∈ A³ : Σu = T, Σu³ = S} ≤ (2τ(\|C\|))³`** where `3C = T³ − S` |
| `triple_cubic_affine` | the affine normalisation summed: fixing `Σu` and `ΣP(u)` fixes `ΣU` and `ΣU³` |
| `violF4_fibre_structure` | for an `F4`-violating configuration, the right triple's value sum is pinned exactly and its ordinary sum up to `±2` |
| `tripleOf`, `tripleFibre`, `boxN_card'`, `quadruple_ext` | scaffolding |
| **`violF4_card_le`** | **`#violF4 ≤ 5 · N⁵ · F`**, `F` any bound for the triple fibre |

That is exactly CMR's `N⁵`: five free coordinates, five choices for the ordinary sum, and the
sixth-moment bound `(2τ)³ ≪ M^η` for the remaining triple.

**Still open in this row**: the bridge from `tripleFibre` (a `Finset ℕ`, `ΣP`-form) to
`triple_sixth_moment_le` (a `Finset ℤ`, `ΣU³`-form) — i.e. discharging the hypothesis `hF` of
`violF4_card_le` by `triple_cubic_affine` plus an injective change of variables. Three concrete
Lean issues remain there, all of the same kind (definitional equality versus syntactic form).

### A reusable lesson

When a hypothesis and the goal are **definitionally equal but syntactically different**
(`tripleOf q.2 i` versus `q.2 (Fin.castSucc i)`, say), `rw [h]` fails: `rw` matches syntactically
and does not unfold under binders. Restate the *hypothesis* in the goal's shape instead:

```lean
have h' : <the goal's syntactic form> := h   -- accepted by definitional equality
rw [h']                                      -- now it matches
```

## Update 2026-12-04 (later) — the `F5` witness count

CMR derives the `F5` row (`N⁵`) by fixing `x₁, x₂`, putting `h = P(x₁) + P(x₂)`, and observing
that for `h ≠ 0` the pairs `(t, x₃)` with `P(t) − P(x₃) = h` are controlled by the
nonzero-difference bound. That step is now machine-checked:

| Declaration | Statement |
|---|---|
| `valf` | the value of a cubic given its four coefficients |
| `f5Set` | the witness set `{(x₁,x₂,t,x₃) ∈ A⁴ : P(t) − P(x₃) = P(x₁) + P(x₂) ≠ 0}` |
| **`f5_witness_count`** | **`#f5Set ≤ N² · D`** for any `D` dominating `4τ(\|h\|)` on `h ≠ 0` |

That is CMR's `O(M^η N²)` witness-triple count: fix the first pair (`N²` ways); when its value
sum vanishes the fibre is empty by construction, and otherwise `diff_count_le` gives `4τ(|h|)`.

Status of the six violation rows: `F4` complete, `F5` witness count complete, `F2`/`F3`/`F6`
still to be assembled from their already-verified inputs (`cubic_same_sum_identity`, `r₂ ≤ 4τ`,
`E2_eq_sum_r2`).

## Update 2026-12-04 (later still) — the `F2` and `F3` collision identities

Two more rows of the `D8` table now have their counting skeleton machine-checked:

| Declaration | Statement |
|---|---|
| `addPair`, `addSumImage` | CMR's `c_A(l)`, and the set of attained pair sums |
| **`pair_sum_energy_eq`** | **`#{(x₁,x₂,y₁,y₂) ∈ A⁴ : x₁+x₂ = y₁+y₂} = Σ_l c_A(l)²`** |
| `sqPair`, `sqSumImage` | the two-square pair count and its attained values |
| **`sq_pair_energy_eq`** | **`#{(x₁,x₂,y₁,y₂) ∈ A⁴ : x₁²+x₂² = y₁²+y₂²} = Σ_m c^{(2)}_A(m)²`** |

Both are the `Σ_l c_A(l)c'_A(−l)` of CMR's table with the two factors coinciding, and both follow
the same `Finset.card_eq_sum_card_fiberwise` pattern as `E2_eq_sum_r2`.

**What remains for `F2`/`F3`.** For `F2`, `Σ_l c_A(l)² ≤ (max_l c_A(l))·Σ_l c_A(l) = (max)·N²`,
and `max_l c_A(l) ≤ N`, so the collision count is at most `N³` — already better than the `N⁴` of
the table. For `F3`, the same argument with the *trivial* two-square bound
`c^{(2)}_A(m) ≤ 2(2√m+1) ≪ M` gives `≪ M·N² = N⁴` at the critical scale `M ≍ N²`, which is
exactly the table's entry — no divisor bound on two-square representations is needed. Only the
cardinality bound `#(A.filter (fun a => a^2 ≤ m)) ≤ 2√m+1` remains to be written down.

A note on method: the two identities went through on the first attempt once written in exactly
the shape of the existing `E2_eq_sum_r2` (same `card_eq_sum_card_fiberwise` invocation, same
nested-pair destructuring `⟨⟨⟨⟨h1,h2⟩,⟨h3,h4⟩⟩,h5⟩,h6⟩`, `omega` for the side conditions). The
earlier failed attempt had tried `ext q; simp` followed by `linarith`, which loses to `Int`'s
case-split definition of addition.

## Update 2026-12-04 (night) — the `F4` row is discharged as `N5Bound`

The `D8` reduction needs six violation bounds, each of the form
`#viol_i ≤ C(ε) M^ε N⁵`. **The `F4` row is now a theorem at exactly that interface:**

```lean
theorem violF4_N5Bound (P : Polynomial ℤ) (hdeg : P.natDegree = 3) :
    CubicSupport.D8.N5Bound (fun A => CubicSupport.D8.violF4 A P)
```

with `C = 105 · 8 · C_τ³ · K^ε + 405`, `K = 2(3|a| + |b|)` and `C_τ` from `tau_le_rpow (ε/9)`.
`#print axioms` reports `[propext, choice, Quot.sound]` — no `sorryAx`. This is the first of the
six rows to be discharged.

### The mathematical content: split the keys, do not strengthen the fibre bound

The naive shape `#violF4 ≤ 5 N⁵ F` is **false as a route**: on degenerate keys (`C = 0`) a fibre
can have `N` elements, so a single fibre bound `F` cannot give `M^ε`. The correct split is

| slice | keys | fibre per key | contribution |
|---|---|---|---|
| non-degenerate | `N⁵` | `≤ 5F` | `5N⁵F` |
| degenerate | `≤ 20N⁴` | `≤ 5(F + 3N)` | `100N⁴F + 300N⁵` |

(`violF4_card_le_split`). Two independent bounds feed the two slices: `hF` for the non-degenerate
keys and `tripleFibre_card_le_degenerate ≤ 3|A|` for the degenerate ones, whose count is
`degenKeySet_card_le` / `degenKeys_card_le`.

### Two reusable lessons from this row

* **Constants by the product route.** Expanding the fibre coefficient into an explicit constant
  makes `ring` exceed its heartbeat budget; instead prove `C = ∏_{i<j}(U_i+U_j)` first
  (`violF4Coeff_eq_prod`), so `|C| ≤ (2(3|a|M+|b|))³` is three terms and `ring` is immediate.
* **`⌈·⌉` needs both directions.** `C₁M^ε ≤ F` (`Nat.le_ceil`) is what proves the inner
  `card ≤ F`; `F ≤ C₁M^ε + 1` (`Nat.ceil_lt_add_one`) is what closes the outer estimate. With
  only the second, the inner bound has the inequality facing the wrong way.

## What proving all six rows would — and would not — give

This is the single most important thing to get right about this repository.

The six bounds give `E₄ ≤ |𝒱| + C M^ε N⁵` (`collision_card_le_viSet_add`). Together with
`𝒱 ⊆ E₄` (`viSet_subset_collision`) this reads

```
|𝒱|  ≤  E₄  ≤  |𝒱| + O(M^ε N⁵),      i.e.   E₄ − |𝒱| = O(M^ε N⁵),
```

a **structural** statement that `𝒱` is almost all of `E₄`. It is *not* an upper bound for `|𝒱|`:
the six rows constrain the *complement* of `𝒱`, and are satisfied trivially if every collision
happens to satisfy `F0`–`F6`.

Hence proving all six yields exactly the **equivalence** (both directions are in this module)

```
|𝒱_P(A;M)| ≪_ε M^ε N⁵     ⟺     E₄ ≪_ε M^ε N⁵ ,
```

and **not** `D8` itself. The remaining input `E₄ ≪ M^ε N⁵` is the eighth moment: stronger than
Hughes–Wooley's `M^{1+ε}N⁴ = N⁶` by a full factor of `N` at `M ≍ N²`, and explicitly open
according to the `CubicMomentResearch` release of 2026-12-02 and the `#6911` progress report.

The value of the six rows is therefore to leave the reduction with **exactly one** open input and
nothing else, so that the gap is precisely the eighth-moment problem itself.

### Row-by-row status

| row | status |
|---|---|
| `F4` | ✅ `violF4_N5Bound` |
| `F1` same-side | ✅; cross-side reduces to `E₃³ ≪ M^ε N⁴` — a genuine analytic gap |
| `F2`, `F3` | collision identities proved (`pair_sum_energy_eq`, `sq_pair_energy_eq`); assembly to `violF23` open |
| `F5` | witness count proved (`f5_witness_count`); full row open (route: fix `y_j`, then a triple fibre) |
| `F6` | open — and structurally different from CMR's `F6`; route: fix `x`, then `y_k = ℓ − 2y_j` and a two-variable value-sum fibre |

**Caveat, recorded deliberately.** The frozen statement's `F5`/`F6` are *linear* constraints
(`Σx − x_i ≠ 2y_j + y_k`), whereas the CMR conditions of the same name are *cubic-value* ones
(`P(x_i)+P(x_j) ≠ P(y_k)+P(y_l)`). The two families are incomparable, so CMR's `E₂²` argument
and CMR §4 eq (4) cannot be transplanted; the frozen rows have their own `O(M^η N⁵)` routes.

## 2026-12-06 — all six violation rows are unconditional theorems

```lean
theorem D8ViolationBound_unconditional (P : Polynomial ℤ) (hdeg : P.natDegree = 3) :
    CubicSupport.D8.D8ViolationBound P
```

`D8ViolationBound` is the conjunction of six `N5Bound` statements. Each is a separate theorem
(`violF4_N5Bound`, `violF5_N5Bound`, `violF6_N5Bound`, `violF23_N5Bound`, `violF2_N5Bound`,
`violF3_N5Bound`, `violF1_N5Bound_of_E2P`, `violCross_N5Bound_of_E2P`), and each was checked with
`#print axioms` to depend only on `propext`, `choice`, `Quot.sound`. A finer companion,
`D8ViolationBoundFine_unconditional`, splits `F2` and `F3` into independent rows:

| row | bound |
|---|---|
| `F2` | `#violF2 ≤ 144·(N³·3N² + N⁴(9N + NF))` ⟹ `144·C₁ + 1872` |
| `F3` | `#violF3 ≤ 144·N⁴(18N + NF)` ⟹ `144·C₁ + 2736` |

The two sum to `288·C₁ + 4320`, matching the previously combined `violF23` constant, but the
split versions feed the finer interface. The shared divisor absorption lives in
`pairFibre_tau_bound`.

### The last analytic input, and how it was reached

`violCross` was the only row needing a genuine analytic estimate. The chain now closed is

```
violCross ≤ 16·N·E3P          (structural identity)
E3P ≤ N²·E2P                  ★ Cauchy–Schwarz, splitting r₃ by the last coordinate
E2P ≪_ε M^ε N²                ★ fourth moment, proved unconditionally (E2P_le)
⟹ violCross ≪_ε M^ε N⁵
```

The middle step is worth recording, because it changes the *kind* of input needed. Writing
`r₃(t)` for the number of triples of `A` with `P`-values summing to `t` and `r₂` for pairs,
splitting a triple by its last coordinate gives `r₃(t) = Σ_{c∈A} r₂(t − P(c))`; Cauchy–Schwarz
over the `|A|` terms gives `r₃(t)² ≤ N · Σ_c r₂(t − P(c))²`, and summing over `t` gives
`E3P ≤ N²·E2P`. This lowers the requirement from the *sixth* moment `E3P ≪ M^ε N³` (a `D6`-shaped
statement) to the *fourth* moment `E2P ≪ M^ε N²`, which is the size range of Hua's lemma.

### What is still missing

**`D8` itself.** The six bounds give `E₄ ≤ |𝒱| + O(M^ε N⁵)`; with `𝒱 ⊆ E₄` this reads
`E₄ − |𝒱| = O(M^ε N⁵)` — a structural statement that `𝒱` is almost all of `E₄`, not an upper
bound for `|𝒱|`. So all six together yield exactly the equivalence
`|𝒱| ≪ M^ε N⁵ ⟺ E₄ ≪ M^ε N⁵`, and the remaining input is the eighth moment `E₄ ≪ M^ε N⁵`,
still open.

The reduction side is now machine-checked end to end; the gap is exactly one open problem.
