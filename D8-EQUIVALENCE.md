# What the cubic eighth-moment `D8` cut is equivalent to

A note for follow-up work on the cubic eighth-moment problem. It records, with pointers to the
machine-checked declarations in [`GoldbachCubicMoment.lean`](GoldbachCubicMoment.lean), exactly
which part of the problem is settled, which part is reduced to explicit analytic statements, and
which part is open in the literature.

**Summary.** The frozen claim of the cut we worked on is the `D8` problem of
`CubicMomentResearch` (`CMR_Community_Release_20261202/01_D8_Equivalence_and_Integer_Branches.md`),
and that release states that `D8` **remains open** (2026-12-02). We formalised the reduction that
identifies it with the eighth-moment bound `E₄ ≪_ε M^ε N⁵`, so that (a) the definitional layer is
machine-checked and (b) the gap is visible as a small number of explicit analytic interfaces.

---

## 1. The objects

For a cubic `P ∈ ℤ[X]` and `A ⊆ [1,M]` with `N = |A|`:

| Symbol | Lean | Meaning |
|---|---|---|
| `E₄` | `collisionSet`, `E4` | `#{(x,y) ∈ A⁴×A⁴ : ΣP(x) = ΣP(y)}` = `∫|S|⁸` |
| `E₂` | `E2` | `#{(x₁,x₂,y₁,y₂) : x₁³+x₂³ = y₁³+y₂³}` = `∫|S|⁴` |
| `r₄(v)` | `r4` | `#{x ∈ A⁴ : Σx³ = v}` |
| `𝒱` | `viSet` | the frozen set: `F0` **and** all of `F1, F1', F2, F3, F4, F5, F6` |
| `V` | `cubeDiffs` | `{x³ − y³ : x ≠ y}` |
| `r_*(v)` | `rStar` | `#{(x,y) : x ≠ y, x³−y³ = v}` |
| `𝒬(V)` | `rectCount` | `#{(z,h,k) ∈ V³ : z−h, z+k, z−h+k ∈ V}` |
| --- | `rectSum` | `Σ_{z,h,k∈V} r_*(z) r_*(z−h) r_*(z+k) r_*(z−h+k)` |

The non-degeneracy conditions are the ones of the cut's frozen statement:

* `F0` — `ΣP(x) = ΣP(y)`;
* `F1'` / `F1` — the eight endpoints are cross-side distinct / pairwise distinct (`eightEnds`);
* `F2` — no cross-side equal pair-sums; `F3` — no cross-side equal pair-square-sums;
* `F4` — `2 < |Σx − Σy|`;
* `F5` — `Σx − x_i ≠ Σy − y_j`; `F6` — no `Σx − x_i = 2y_j + y_k` coincidence (both directions).

## 2. What is proved (all machine-checked)

### 2.1 The definitional equivalence

```
viSet ⊆ collisionSet                     viSet_subset_collision
collisionSet ⊆ viSet ∪ badSet            collisionSet_subset
badSet ⊆ ⋃_{6 classes} V_i               badSet_subset_violations
E₄ ≤ |𝒱| + Σ_i #V_i                      collision_card_le
E₄ ≤ |𝒱| + C M^ε N⁵   (given the V_i)   collision_card_le_viSet_add
E₄ ≪ M^εN⁵  ⟹  |𝒱| ≪ M^εN⁵              viSet_N5_of_collision_N5
|𝒱| ≪ M^εN⁵ (+ the V_i) ⟹ E₄ ≪ M^εN⁵    collision_N5_of_viSet_N5
```

So, **modulo the six violation bounds, the frozen statement and `E₄ ≪ M^εN⁵` are equivalent.**
Two interfaces record exactly what is being assumed: `D8ViolationBound` (six classes) and its
finer form `D8ViolationBoundFine` (one per row of CMR §4's table; `D8ViolationBound_of_fine`
merges the `F2` and `F3` rows).

### 2.2 The `F1` row entry point

`F1_of_distinct` (cross-side + same-side distinctness ⟹ eight distinct endpoints),
`card_le_seven_of_cross_failure`, `card_le_seven_of_same_side_left/_right` (any single
coincidence leaves at most seven endpoints). These are the combinatorial inputs the `F1` row of
CMR §4's table counts over.

### 2.3 The moment identities

```
E8_eq_collisions     E₄ = #{(x,y) ∈ A⁴×A⁴ : Σx³ = Σy³}
E4_eq_sum_r4         E₄ = Σ_v r₄(v)²
E2_eq_sum_r2         E₂ = Σ_t r₂(t)²
sum_r4_eq            Σ_v r₄(v) = |A|⁴
sum_sq_sq_le         (Σ a²)² ≤ (Σ a)(Σ a³)
E4_sq_le             E₄² ≤ |A|⁴ Σ_v r₄(v)³
sum_r4_cube_eq       Σ_v r₄(v)³ = #{(x,y,z) : Σx³ = Σy³ = Σz³}
sum_r2pair_eq        Σ_m r₂(m) = N²
sumSq_moment_le      Σ_m r₂(m)² ≤ L₂ N²
```

### 2.4 The fibre and divisor inputs

```
tau_le_rpow              ∀δ>0, ∃C, ∀n, τ(n) ≤ C n^δ
rStar_le_tau             r_*(v) ≤ 4τ(|v|)   (v ≠ 0)
fourth_fibre_card_le     fibre ≤ 12(τ(|8T−6SQ+S³|) + τ(|4Q−S²|) + 1)
E8_eq_collisions         (the eighth-moment identification)
cubic_same_sum_identity  P(u)+P(v)−P(w)−P(z) = (3ah+2b)(u−w)(u−z)   when w+z = u+v
```

## 3. What is *not* proved, and why

### 3.1 The rectangle-to-moment step (analytic, not in the literature)

`#5737` §2 asserts

```
E₄ ≪ L²N⁴ 𝒬(V)^{1/3} + L N^{17/3}
```

as following "by applying two Cauchy–Schwarz steps and Hölder to the endpoint convolution
matrices". A full audit of the public sources (both `Flatseafly` repositories at every commit and
every zip, all 898 discussions with their comments, issues, gists, and the two cited arXiv
papers) found the inequality **only as a conclusion** — the three steps are nowhere written down.
The closest fully-derived analogue is the HRPC chain
(`CubicMomentResearch@f318a42`, `EXP_GEN3_FINAL_01_Expert4_HRPC.md`, theorem 2.1), whose
`N^{17/3}` comes from the `k = 2` degenerate term `H₄²N³r` at `H₄ ≍ N r^{-1/3}`, `r ≍ N²`; its
main term is `N⁴ L_F^{3/4}`, not `L²N⁴𝒬(V)^{1/3}`. `RectangleBound` records the shape as an
interface.

### 3.2 `E₄ ≪ M^ε N⁵` (open)

At the critical scale `M ≍ N²`, `E₄ ≪ M^εN⁵` is stronger than Hughes–Wooley's
`M^{1+ε}N⁴ = N⁶` by a full factor of `N`. Also note that `#5737`'s displayed bound **cannot**
give `N⁵`: the additive term is `L N^{17/3} ≥ N^{17/3} > N⁵`, a hard floor. And the exclusive
cubic distance bound `N^{1/2−1/47500+ε}` (Lai–Wu, `arXiv:2611.32210`) is a different framework.
Hence the remaining analytic inputs are:

1. the six violation bounds `#V_i ≪ M^εN⁵` (CMR §4's table; per-row arguments are recorded in the
   docstring of `D8ViolationBound`);
2. the rectangle-to-moment step of §3.1;
3. structurally, the removal of the `N^{17/3}-LN` floor, i.e. the "12 pairwise distinct endpoints
   with all chords full length" barrier named in `#5737` §4 as the exact remaining obstruction.

## 4. How to reuse this

```
lake env lean GoldbachCubicMoment.lean
```

with Lean `v4.36.0` and matching Mathlib. The module is self-contained (`import Mathlib` only),
contains no `sorry`, and uses only the standard axioms.

Most reusable pieces, independent of the eighth-moment problem:

* `tau_le_rpow` — unconditional subpolynomial divisor bound;
* `r₂(R) ≤ 4τ(|R|) + 4` (family `R2.*`) — sums of two squares without Gaussian integers;
* `sum_sq_sq_le` — the interpolation inequality `(Σa²)² ≤ (Σa)(Σa³)`;
* `fourth_fibre_card_le` — a Hadamard-coordinate fibre bound of the form `≤ 12(τ+τ+1)`;
* `cubic_same_sum_identity` — the same-sum four-endpoint factorisation;
* `sumSq_moment_le` — `Σ_m r₂(m)² ≤ L₂ N²`.

## 5. Provenance

Produced while working on a cut of the cubic eighth-moment claim on
[goldbach.tech](https://www.goldbach.tech), with all discussions on
`CGandGameEngineLearner/goldbach-proofs`: `#5737` (the 6-difference rectangle reduction),
`#7063` (the chord finite-difference toolkit), `#7418` (our own progress thread), `#5542`
(the moment convention), `#7400` (the CMR community release). Corrections and alternative
readings of the `𝒬(V)`-vs-`L_F³/r` identification would be very welcome.

---

## 6. Addendum (2026-12-03): the rectangle chain, formalised

The `#5737` §2 chain `E₄ ≪ L²N⁴𝒬(V)^{1/3} + LN^{17/3}` had no public derivation until
`Flatseafly` posted an independent reconstruction on 2026-12-03 (see the `#5737` thread). Its
integer-power skeleton is now machine-checked in this module:

```
wgt / sSum / bSum / rSum                      -- W_t, S_t, B_t, R_t
sSum_sq_le, bsum_sq_le, bsum_sq_eq_rSum       -- the two Cauchy–Schwarz steps
sSum_pow_four_le :  S_t⁴ ≤ N⁴ R_t             -- inequality (1)
rectSum_le_chordMax_pow : rectSum ≤ L⁴ 𝒬(V)
fibre5N_card_le : #fibre ≤ L²                  -- the projection argument
proj5N_mem_rectSet                            -- the image lies in the rectangle set
rSum5N_le_rectCount : Σ R_t^{nd} ≤ L⁶ 𝒬(V)     -- inequality (2)
rSum5All_le_split : Σ R_t ≤ R^nd + R^x + R^y   -- the degenerate split
sSum_cube_le, sum_sSum_le, sum_sSum_pow_four_le, sSum_cube_le_rSum
                                               -- (Σ S²)³ ≤ (Σ S)² N⁴ Σ R
```

**The boxed integer statement is closed as well:**

```
sSum_cube_le_six : (Σ_t S_t²)³ ≤ L⁶N¹²𝒬(V) + 2L³N¹⁷
```

assembled from the two diagonal bounds `degX_le`/`degY_le` (each `≤ L³N⁴(N−1)`, via
`W²(W')² ≤ L³W` and `Σ_t W_t(x,y) ≤ N(N−1)`), the reindexing `sum_rSum_eq_rSum5All`, and the
synthesis `sSum_cube_le_rSum`. The full chain of the reconstruction is therefore machine-checked.

Note that this chain still does **not** prove the cut: the additive term satisfies
`L·N^{17/3} ≥ N^{17/3} > N⁵`, so it cannot deliver `E₄ ≪ M^εN⁵`. That is the `D8` barrier of §3.2.
