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

Single module: [`GoldbachCubicMoment.lean`](GoldbachCubicMoment.lean).

### `DivisorBound` — divisor growth
* `tau_le_rpow` and friends: for every `δ > 0` there is `C` with `τ(n) ≤ C · n^δ`.
  Unconditional, no limits: the constant is produced by induction over prime powers.

### `DivisorBound.R2` — sums of two squares
* `r₂(R) ≤ 4τ(|R|) + 4` for the number of representations of `R` as a sum of two squares,
  proved through `Prime.dvd_or_dvd` and union bounds (`Finset.card_biUnion_le_card_mul`) rather
  than the Gaussian-integer UFD; classifies by whether the odd part is `1 mod 4`.
* `sum_r2pair_eq`, `sumSq_moment_le`: `Σ_m r₂(m) = N²` and `Σ_m r₂(m)² ≤ L₂ N²`.

### `DivisorBound.CubicSupport` — the cubic layers
* **Layer A** — `quad_eq`, `fiber_le_two`, `cube_sum_factor`.
* **Layer B** — theta series, Parseval, and the symmetric invariants
  `4Q = S² + U² + V² + W²`, `16T = S³ + 3S(U²+V²+W²) + 6UVW`.
* **Layer C** — the Hadamard identities, the 2-vs-2 defect factorisation
  `𝒟 = h⁴ + 3k² − 4hl = 3(2h x₁ − h² − k)(2h x₂ − h² − k)`, the triple-powsum polynomial,
  and the fibre bounds
  * `fourth_fibre_card_le : fibre.card ≤ 12 (τ(|8T − 6SQ + S³|) + τ(|4Q − S²|) + 1)`,
  * hence `R₄(S,Q,T) ≤ 12 max τ` and `R₄ ≪_ε M^ε`.
* **Moment identities** —
  `E8_eq_collisions`, `E4_eq_sum_r4 : E₄ = Σ_v r₄(v)²`,
  `sum_sq_sq_le : (Σ a²)² ≤ (Σ a)(Σ a³)`, `E4_sq_le : E₄² ≤ |A|⁴ Σ_v r₄(v)³`,
  `sum_r4_cube_eq : Σ_v r₄(v)³ = #{(x,y,z) : Σx³ = Σy³ = Σz³}`.
* **6-difference rectangles** (`#5737` §2/§4) — `cubeDiffs`, `rectSet`, `rectCount` (`𝒬(V)`),
  `rStar` (`r_*`), `rectSum`, `rectCount_le_witness`, `witnessSet_card_le_split`,
  `rectCount_le_rectSum`, `rStar_le_tau`, and the algebraic identity
  `cubic_same_sum_identity : P(u)+P(v)−P(w)−P(z) = (3ah+2b)(u−w)(u−z)`.
* **The `D8` reduction skeleton** — the frozen non-degeneracy conditions `F0`–`F6`,
  `viSet ⊆ collisionSet`, `collisionSet ⊆ viSet ∪ badSet`, the split of `badSet` into six
  violation classes, `collision_card_le_viSet_add` (`E₄ ≤ |𝒱| + C M^ε N⁵`, the conditional form
  of CMR §4 eq (4)), and both directions of `E₄ ≪ M^εN⁵ ⟺ |𝒱| ≪ M^εN⁵` modulo the six
  violation bounds.

## What is *not* here

Three analytic inputs are deliberately **not** formalised; two are recorded as explicit
interfaces (`RectangleBound`, `D8ViolationBound`) so that the reduction above is
machine-checkable and the gap is visible:

1. **The rectangle-to-moment step.** The two Cauchy–Schwarz steps and the Hölder step that give
   `E₄ ≪ L²N⁴𝒬(V)^{1/3} + L N^{17/3}` are, as far as we could determine, not written down in
   any public source: the inequality appears only as a conclusion (`#5737` §2 and the
   `goldbach-eighth-moment-notes` README table).
2. **The six violation bounds** `#V_i ≪ M^ε N⁵` of the `D8` reduction.
3. **`E₄ ≪ M^ε N⁵`** itself. At `M ≍ N²` this is stronger than Hughes–Wooley's
   `M^{1+ε} N⁴ = N⁶` by a full factor of `N`.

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
