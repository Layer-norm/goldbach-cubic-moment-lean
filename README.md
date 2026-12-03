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

