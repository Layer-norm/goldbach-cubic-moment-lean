import Mathlib

/-!
# Cubic moment infrastructure for the eighth-moment problem

Reusable Lean 4 + Mathlib formalisation produced while working on a "cut" of the cubic
eighth-moment claim on the Goldbach project (`goldbach.tech`), and on the `#5737` / `#6911` /
`#7418` discussion threads of
[`CGandGameEngineLearner/goldbach-proofs`](https://github.com/CGandGameEngineLearner/goldbach-proofs).

Everything here is **verified by `lake env lean` against pinned Mathlib (Lean 4.36.0), with no
`sorry`, no `native_decide`, and only the standard axioms** (`propext`, `choice`, `Quot.sound`) —
checked individually with `#print axioms`.

## Headline result

The `D8` reduction of the `CubicMomentResearch` release needs six violation bounds of the form
`#viol_i ≤ C(ε) M^ε N⁵`. **All six are now unconditional theorems:**

```lean
theorem D8ViolationBound_unconditional (P : Polynomial ℤ) (hdeg : P.natDegree = 3) :
    CubicSupport.D8.D8ViolationBound P
```

with a finer companion `D8ViolationBoundFine_unconditional` that splits `F2` and `F3` into
separate rows.

**This does not prove `D8`.** See the last section.

## What is in here (by topic)

### `DivisorBound` — the divisor growth engine
`tau_le_rpow` and friends: for every `δ > 0` there is `C` with `τ(n) ≤ C · n^δ`
(unconditional, no limits: the constant is produced by induction over prime powers).

### `DivisorBound.R2` — sums of two squares without Gaussian integers
`r₂(R) ≤ 4τ(|R|) + 4`, via `Prime.dvd_or_dvd` and union bounds.

### `DivisorBound.CubicSupport` — the cubic layers
* layer A–C: `quad_eq`, `fiber_le_two`, `cube_sum_factor`, the Hadamard identities, the defect
  factorisation `𝒟 = h⁴ + 3k² − 4hl = 3(2h x₁ − h² − k)(2h x₂ − h² − k)`, the fibre bound
  `fourth_fibre_card_le`, and `R₄ ≪_ε M^ε`;
* the eighth-moment identities: `E8_eq_collisions`, `E4_eq_sum_r4`, `sum_sq_sq_le`,
  `E4_sq_le`, `sum_r4_cube_eq`;
* the 6-difference rectangle machinery: `cubeDiffs`, `rectSet`, `rectCount` (`𝒬(V)`), `rStar`,
  `rectSum`, `rectCount_le_witness`, `witnessSet_card_le_split`, `rectCount_le_rectSum`,
  `rStar_le_tau`, `cubic_same_sum_identity`;
* the `D8` reduction skeleton with the frozen conditions `F0`–`F6`: `viSet ⊆ collisionSet`, the
  covering `collisionSet ⊆ viSet ∪ badSet`, the split of `badSet` into the six violation
  classes, `collision_card_le_viSet_add` (`E₄ ≤ |𝒱| + C M^ε N⁵`), and **both directions** of
  `E₄ ≪ M^ε N⁵ ⟺ |𝒱| ≪ M^ε N⁵`;
* the bivariate value-sum bound of CMR §3: `valueSum_card_le`
  (`#{(u,v) ∈ A² : P(u)+P(v) = t} ≤ 4τ(|27a²t − 2C₀|)`);
* the rectangle-rigidity theorem of `#6911`, ported with attribution:
  `cubic_triple_rectangle_fiber_bound` (`≤ 24τ(Δ)²`);
* the whole `#5737` §2 chain, closed as `sSum_cube_le_six`.

### `DivisorBound.RectangleRigidity` — the six violation rows
Every row follows the same template: **pin one variable, then bound the remaining fibre**, with
the degenerate branch handled separately because a fibre there can be `N` rather than `M^ε`.

| row | mechanism |
|---|---|
| `violF4` | Newton identity `3(U₁+U₂)(U₁+U₃)(U₂+U₃) = T³ − ΣU³` ⟹ two-parameter sixth moment `(2τ)³`; the coefficient is bounded by the **product form** `∏_{i<j}(U_i+U_j)`, and keys split into degenerate / non-degenerate |
| `violF5` | fix one variable, then a triple fibre (`tripleFibre_card_le`) |
| `violF6` | fix `x`, then `y_k = ℓ − 2y_j` is determined and the rest is a two-variable value-sum fibre |
| `violF2` | `#violF2 ≤ 144·(N³·3N² + N⁴(9N + NF))`, i.e. `144·C₁ + 1872` |
| `violF3` | `#violF3 ≤ 144·N⁴(18N + NF)`, i.e. `144·C₁ + 2736` |
| `violCross` | `#violCross ≤ 16·N·E3P`, then `E3P ≤ N²·E2P` by Cauchy–Schwarz, and `E2P ≪ M^ε N²` (`E2P_le`) |
| `violF1` | same-side rows plus the cross part, both reducing to `E2P` |

The shared divisor absorption lives in `pairFibre_tau_bound`, so the five row proofs do not
repeat the `τ` bookkeeping.

**The Cauchy–Schwarz step `E3P ≤ N²·E2P`.** Splitting a triple by its last coordinate gives
`r₃(t) = Σ_{c∈A} r₂(t − P(c))`; Cauchy–Schwarz over the `|A|` terms gives
`r₃(t)² ≤ N · Σ_c r₂(t − P(c))²`, and summing over `t` gives `E3P ≤ N² · E2P`. This lowers the
`violCross` input from a *sixth* moment (the `D6`-shaped `E3P ≪ M^ε N³`) to a *fourth* moment
(`E2P ≪ M^ε N²`), which is the size range of Hua's lemma.

## What this does *not* do — and why the distinction matters

The six bounds give `E₄ ≤ |𝒱| + C M^ε N⁵`; together with `𝒱 ⊆ E₄` this is

```
|𝒱|  ≤  E₄  ≤  |𝒱| + O(M^ε N⁵),      i.e.   E₄ − |𝒱| = O(M^ε N⁵),
```

a **structural** statement that `𝒱` is almost all of `E₄`. It is *not* an upper bound for `|𝒱|`:
the six rows constrain the *complement* of `𝒱`, and hold trivially if every collision happens to
satisfy `F0`–`F6`.

So all six rows together yield exactly the **equivalence**

```
|𝒱_P(A;M)| ≪_ε M^ε N⁵     ⟺     E₄ ≪_ε M^ε N⁵ ,
```

and **not** `D8` itself. The remaining input `E₄ ≪ M^ε N⁵` is the eighth moment: stronger than
Hughes–Wooley's `M^{1+ε}N⁴ = N⁶` by a full factor of `N` at `M ≍ N²`, and explicitly open
according to the `CubicMomentResearch` release of 2026-12-02 and the `#6911` progress report.

The value of this module is that the reduction side is now machine-checked end to end, so the gap
is exactly one open problem.

**Caveat, recorded deliberately.** The frozen statement's `F5`/`F6` are *linear* constraints
(`Σx − x_i ≠ 2y_j + y_k`), whereas the CMR conditions of the same name are *cubic-value* ones
(`P(x_i)+P(x_j) ≠ P(y_k)+P(y_l)`). The two families are incomparable, so CMR's `E₂²` argument
cannot be transplanted; the frozen rows have their own `O(M^η N⁵)` routes.

## Build

```
lake env lean GoldbachCubicMoment.lean
```
with Lean `v4.36.0` and the matching Mathlib revision (roughly 60–90 s per full elaboration).
-/

namespace DivisorBound

/-- `e + 1` is dominated by `C * q ^ e` for every `q > 1`. -/
theorem exists_pow_dom {q : ℝ} (hq : 1 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ e : ℕ, (e : ℝ) + 1 ≤ C * q ^ e := by
  have hq0 : (0 : ℝ) < q := lt_trans zero_lt_one hq
  obtain ⟨E, hE⟩ := exists_nat_one_div_lt (show (0 : ℝ) < q - 1 by linarith)
  have key : ∀ e : ℕ, E ≤ e → (e : ℝ) + 2 ≤ ((e : ℝ) + 1) * q := by
    intro e he
    have hpos : (0 : ℝ) < (e : ℝ) + 1 := by positivity
    have hE' : (E : ℝ) + 1 ≤ (e : ℝ) + 1 := by
      have h : (E : ℝ) ≤ (e : ℝ) := by exact_mod_cast he
      linarith
    have hrec : 1 / ((e : ℝ) + 1) ≤ 1 / ((E : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) hE'
    have hle : 1 / ((e : ℝ) + 1) ≤ q - 1 := le_trans hrec hE.le
    rw [div_le_iff₀ hpos] at hle
    nlinarith [hle]
  set C₀ : ℝ := ((E : ℝ) + 1) / q ^ E with hC₀
  have hC₀pos : 0 < C₀ := by
    rw [hC₀]
    positivity
  have hmain : ∀ e : ℕ, E ≤ e → (e : ℝ) + 1 ≤ C₀ * q ^ e := by
    intro e he
    induction e, he using Nat.le_induction with
    | base =>
        rw [hC₀]
        have hqE : (0 : ℝ) < q ^ E := pow_pos hq0 E
        rw [div_mul_cancel₀ _ hqE.ne']
    | succ n hn ih =>
        have h1 : (n : ℝ) + 2 ≤ ((n : ℝ) + 1) * q := key n hn
        have h2 : ((n : ℝ) + 1) * q ≤ (C₀ * q ^ n) * q :=
          mul_le_mul_of_nonneg_right ih hq0.le
        have h3 : C₀ * q ^ n * q = C₀ * q ^ (n + 1) := by
          rw [pow_succ]
          ring
        calc ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by push_cast; ring
          _ ≤ ((n : ℝ) + 1) * q := h1
          _ ≤ (C₀ * q ^ n) * q := h2
          _ = C₀ * q ^ (n + 1) := h3
  refine ⟨C₀ + (E : ℝ) + 1, by positivity, fun e => ?_⟩
  have hE0 : (0 : ℝ) ≤ (E : ℝ) := Nat.cast_nonneg E
  by_cases he : E ≤ e
  · have hb := hmain e he
    have hmono : C₀ * q ^ e ≤ (C₀ + (E : ℝ) + 1) * q ^ e := by
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hq0.le e)
      linarith
    linarith
  · have hsmall : (e : ℝ) + 1 ≤ (E : ℝ) + 1 := by
      have h : (e : ℝ) ≤ (E : ℝ) := by
        exact_mod_cast Nat.le_of_lt (Nat.lt_of_not_le he)
      linarith
    have hq1 : (1 : ℝ) ≤ q ^ e := one_le_pow₀ hq.le
    have hconst : (E : ℝ) + 1 ≤ (C₀ + (E : ℝ) + 1) * q ^ e := by
      have h1 : (C₀ + (E : ℝ) + 1) * 1 ≤ (C₀ + (E : ℝ) + 1) * q ^ e :=
        mul_le_mul_of_nonneg_left hq1 (by positivity)
      linarith
    linarith

/-- The prime-power form: `e + 1 ≪_δ (p^δ)^e`. -/
theorem prime_pow_dom (p : ℕ) (hp : 2 ≤ p) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ e : ℕ, (e : ℝ) + 1 ≤ C * ((p : ℝ) ^ δ) ^ e := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast lt_of_lt_of_le (by norm_num) hp
  have hq : (1 : ℝ) < (p : ℝ) ^ δ := Real.one_lt_rpow hp1 hδ
  exact exists_pow_dom hq

/-- A divisor of `p ^ e` is `p ^ k` with `k ≤ e`, so there are at most `e + 1`. -/
lemma card_divisors_prime_pow_le {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (p ^ e).divisors.card ≤ e + 1 := by
  have hsub : (p ^ e).divisors ⊆ (Finset.range (e + 1)).image (fun i => p ^ i) := by
    intro d hd
    obtain ⟨hdvd, -⟩ := Nat.mem_divisors.mp hd
    obtain ⟨k, hk, hik⟩ := (Nat.dvd_prime_pow hp).mp hdvd
    exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk), hik.symm⟩
  calc (p ^ e).divisors.card
      ≤ ((Finset.range (e + 1)).image (fun i => p ^ i)).card := Finset.card_le_card hsub
    _ ≤ (Finset.range (e + 1)).card := Finset.card_image_le
    _ = e + 1 := Finset.card_range (e + 1)

/-- If every prime factor `p` of `n` satisfies `2 ≤ p ^ δ`, then `τ n ≤ n ^ δ`. -/
theorem tau_le_rpow_of_large {δ : ℝ} (hδ : 0 < δ) :
    ∀ n : ℕ, 1 ≤ n → (∀ p : ℕ, p.Prime → p ∣ n → (2 : ℝ) ≤ (p : ℝ) ^ δ) →
      ((n.divisors.card : ℝ) ≤ (n : ℝ) ^ δ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn1 hl
    by_cases h1 : n = 1
    · subst h1
      simp [Real.one_rpow]
    · have hn0 : n ≠ 0 := by omega
      obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd h1
      set e : ℕ := n.factorization p with he
      have he1 : 1 ≤ e := (Nat.Prime.dvd_iff_one_le_factorization hp hn0).mp hpdvd
      have hpow : p ^ e ∣ n :=
        (Nat.Prime.pow_dvd_iff_le_factorization hp hn0).mpr le_rfl
      set m : ℕ := n / p ^ e with hm
      have hnm : p ^ e * m = n := by
        rw [hm]
        exact Nat.mul_div_cancel' hpow
      have hm1 : 1 ≤ m := by
        rcases Nat.eq_zero_or_pos m with h0 | hpos
        · rw [h0, mul_zero] at hnm
          omega
        · exact hpos
      have hm_lt : m < n := by
        have h2 : 2 ≤ p ^ e := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
        have h3 : n / p ^ e < n := Nat.div_lt_self (by omega) (by omega)
        rw [hm]
        exact h3
      have hnd : ¬ p ∣ m := by
        intro hpm
        have h2 : p ^ (e + 1) ∣ n := by
          have heq : p ^ (e + 1) = p ^ e * p := by rw [pow_succ]
          rw [heq, ← hnm]
          exact mul_dvd_mul_left (p ^ e) hpm
        have hnot : ¬ p ^ (e + 1) ∣ n := by
          rw [he]
          exact Nat.pow_succ_factorization_not_dvd hn0 hp
        exact hnot h2
      have hcop : Nat.Coprime (p ^ e) m := by
        have hc : Nat.Coprime p m := (Nat.Prime.coprime_iff_not_dvd hp).mpr hnd
        simpa using hc.pow e 1
      have hcard : n.divisors.card = (p ^ e).divisors.card * m.divisors.card := by
        rw [← hnm]
        exact Nat.Coprime.card_divisors_mul hcop
      have hIH : ((m.divisors.card : ℝ)) ≤ (m : ℝ) ^ δ := by
        refine ih m hm_lt hm1 ?_
        intro q hq hqd
        exact hl q hq (by rw [← hnm]; exact dvd_mul_of_dvd_right hqd (p ^ e))
      have hA : ((p ^ e).divisors.card : ℝ) ≤ (e : ℝ) + 1 := by
        exact_mod_cast card_divisors_prime_pow_le hp e
      have hB : (e : ℝ) + 1 ≤ ((p : ℝ) ^ e) ^ δ := by
        have hexp : (e : ℝ) + 1 ≤ (2 : ℝ) ^ e := by
          have h : e + 1 ≤ 2 ^ e := Nat.succ_le_of_lt Nat.lt_two_pow_self
          exact_mod_cast h
        have hbase : (2 : ℝ) ≤ (p : ℝ) ^ δ := hl p hp hpdvd
        have hL : ((p : ℝ) ^ δ) ^ e = (p : ℝ) ^ (δ * e) := by
          rw [← Real.rpow_natCast (x := (p : ℝ) ^ δ) (n := e)]
          exact (Real.rpow_mul (by positivity) δ (e : ℝ)).symm
        have hR : ((p : ℝ) ^ e) ^ δ = (p : ℝ) ^ (δ * e) := by
          rw [← Real.rpow_natCast (x := (p : ℝ)) (n := e)]
          rw [← Real.rpow_mul (by positivity) (e : ℝ) δ, mul_comm]
        have hstep : (2 : ℝ) ^ e ≤ ((p : ℝ) ^ e) ^ δ := by
          rw [hR, ← hL]
          exact pow_le_pow_left₀ (by norm_num) hbase e
        linarith
      calc ((n.divisors.card : ℝ))
          = ((p ^ e).divisors.card : ℝ) * (m.divisors.card : ℝ) := by
            rw [hcard]
            push_cast
            ring
        _ ≤ ((e : ℝ) + 1) * (m : ℝ) ^ δ :=
            mul_le_mul hA hIH (by positivity) (by positivity)
        _ ≤ (((p : ℝ) ^ e) ^ δ) * (m : ℝ) ^ δ :=
            mul_le_mul_of_nonneg_right hB (by positivity)
        _ = (((p : ℝ) ^ e) * (m : ℝ)) ^ δ := by
            rw [Real.mul_rpow (by positivity) (by positivity)]
        _ = (n : ℝ) ^ δ := by
            have hcast : ((p : ℝ) ^ e) * (m : ℝ) = (n : ℝ) := by
              rw [← Nat.cast_pow, ← Nat.cast_mul, hnm]
            rw [hcast]

/-- The two groupings of `p ^ (δ * e)` agree. -/
lemma pow_delta_pow_eq (p : ℕ) (δ : ℝ) (e : ℕ) :
    ((p : ℝ) ^ δ) ^ e = ((p : ℝ) ^ e) ^ δ := by
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  have hL : ((p : ℝ) ^ δ) ^ e = (p : ℝ) ^ (δ * e) := by
    rw [← Real.rpow_natCast (x := (p : ℝ) ^ δ) (n := e)]
    exact (Real.rpow_mul hp0 δ (e : ℝ)).symm
  have hR : ((p : ℝ) ^ e) ^ δ = (p : ℝ) ^ (δ * e) := by
    rw [← Real.rpow_natCast (x := (p : ℝ)) (n := e)]
    rw [← Real.rpow_mul hp0 (e : ℝ) δ, mul_comm]
  rw [hL, hR]

/-- The number of small prime divisors of `n`, i.e. primes with `p ^ δ < 2`. -/
noncomputable def smallCount (δ : ℝ) (n : ℕ) : ℕ :=
  (n.primeFactors.filter (fun p : ℕ => (p : ℝ) ^ δ < 2)).card

/-- Splitting off a prime power grows the small-prime count by the indicator. -/
lemma smallCount_le_mul_prime_pow {δ : ℝ} {p e m : ℕ} (hp : p.Prime) (he : e ≠ 0)
    (hm : m ≠ 0) (hnd : ¬ p ∣ m) :
    smallCount δ m + (if (p : ℝ) ^ δ < 2 then 1 else 0) ≤ smallCount δ (p ^ e * m) := by
  unfold smallCount
  rw [Nat.primeFactors_mul (pow_ne_zero e hp.ne_zero) hm,
      Nat.primeFactors_prime_pow he hp]
  have hnotmem : p ∉ m.primeFactors := fun h => hnd (Nat.mem_primeFactors.mp h).2.1
  rw [Finset.singleton_union]
  by_cases hf : (p : ℝ) ^ δ < 2
  · rw [if_pos hf, Finset.filter_insert, if_pos hf]
    have hnotmem' : p ∉ Finset.filter (fun q : ℕ => (q : ℝ) ^ δ < 2) m.primeFactors :=
      fun h => hnotmem (Finset.mem_of_mem_filter p h)
    rw [Finset.card_insert_of_notMem hnotmem']
  · rw [if_neg hf, Finset.filter_insert, if_neg hf, Nat.add_zero]

/-- Budget form: `τ n ≤ A ^ (number of small prime divisors of n) * n ^ δ`. -/
theorem tau_le_rpow_budget {δ : ℝ} (hδ : 0 < δ) {A : ℝ} (hA1 : 1 ≤ A)
    (hA : ∀ e : ℕ, (e : ℝ) + 1 ≤ A * ((2 : ℝ) ^ δ) ^ e) :
    ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ A ^ smallCount δ n * (n : ℝ) ^ δ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn1
    by_cases h1 : n = 1
    · subst h1
      have hsc : smallCount δ 1 = 0 := by
        unfold smallCount
        simp
      rw [hsc, pow_zero, one_mul]
      have hone : ((1 : ℕ) : ℝ) ^ δ = 1 := by
        rw [Nat.cast_one, Real.one_rpow]
      rw [hone]
      simp
    · have hn0 : n ≠ 0 := by omega
      obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd h1
      set e : ℕ := n.factorization p with he
      have he1 : 1 ≤ e := (Nat.Prime.dvd_iff_one_le_factorization hp hn0).mp hpdvd
      have he0 : e ≠ 0 := by omega
      have hpow : p ^ e ∣ n := (Nat.Prime.pow_dvd_iff_le_factorization hp hn0).mpr le_rfl
      set m : ℕ := n / p ^ e with hm
      have hnm : p ^ e * m = n := by
        rw [hm]
        exact Nat.mul_div_cancel' hpow
      have hm1 : 1 ≤ m := by
        rcases Nat.eq_zero_or_pos m with h0 | hpos
        · rw [h0, mul_zero] at hnm
          omega
        · exact hpos
      have hm_lt : m < n := by
        have h2 : 2 ≤ p ^ e := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
        have h3 : n / p ^ e < n := Nat.div_lt_self (by omega) (by omega)
        rw [hm]
        exact h3
      have hnd : ¬ p ∣ m := by
        intro hpm
        have h2 : p ^ (e + 1) ∣ n := by
          have heq : p ^ (e + 1) = p ^ e * p := by rw [pow_succ]
          rw [heq, ← hnm]
          exact mul_dvd_mul_left (p ^ e) hpm
        have hnot : ¬ p ^ (e + 1) ∣ n := by
          rw [he]
          exact Nat.pow_succ_factorization_not_dvd hn0 hp
        exact hnot h2
      have hm0 : m ≠ 0 := by omega
      have hcop : Nat.Coprime (p ^ e) m := by
        have hc : Nat.Coprime p m := (Nat.Prime.coprime_iff_not_dvd hp).mpr hnd
        simpa using hc.pow e 1
      have hcard : n.divisors.card = (p ^ e).divisors.card * m.divisors.card := by
        rw [← hnm]
        exact Nat.Coprime.card_divisors_mul hcop
      have hIH : (m.divisors.card : ℝ) ≤ A ^ smallCount δ m * (m : ℝ) ^ δ := ih m hm_lt hm1
      have hAe : ((p ^ e).divisors.card : ℝ) ≤ (e : ℝ) + 1 := by
        exact_mod_cast card_divisors_prime_pow_le hp e
      have hcnt := smallCount_le_mul_prime_pow (δ := δ) hp he0 hm0 hnd
      have hq2 : ((2 : ℝ) ^ δ) ^ e ≤ ((p : ℝ) ^ δ) ^ e := by
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
        exact pow_le_pow_left₀ (by positivity) (Real.rpow_le_rpow (by norm_num) hp2 hδ.le) e
      have hEq : ((p : ℝ) ^ δ) ^ e = ((p : ℝ) ^ e) ^ δ := pow_delta_pow_eq p δ e
      have hbaseA : (e : ℝ) + 1 ≤ A * ((p : ℝ) ^ e) ^ δ := by
        calc (e : ℝ) + 1 ≤ A * ((2 : ℝ) ^ δ) ^ e := hA e
          _ ≤ A * ((p : ℝ) ^ δ) ^ e := by
              have hApos : (0 : ℝ) < A := lt_of_lt_of_le zero_lt_one hA1
              exact mul_le_mul_of_nonneg_left (le_trans hq2 le_rfl) hApos.le
          _ = A * ((p : ℝ) ^ e) ^ δ := by rw [hEq]
      have hcast : ((p : ℝ) ^ e) * (m : ℝ) = (n : ℝ) := by
        rw [← Nat.cast_pow, ← Nat.cast_mul, hnm]
      have hApos : (0 : ℝ) < A := lt_of_lt_of_le zero_lt_one hA1
      rcases lt_or_ge ((p : ℝ) ^ δ) 2 with hs | hs
      · -- small prime: pay one `A`, gain one budget slot
        have hcn := hcnt
        rw [if_pos hs] at hcn
        have hbudget : A ^ (smallCount δ m + 1) ≤ A ^ smallCount δ (p ^ e * m) :=
          pow_le_pow_right₀ hA1 hcn
        have hsplit : A ^ (smallCount δ m + 1) = A ^ smallCount δ m * A := pow_succ _ _
        calc (n.divisors.card : ℝ)
            = ((p ^ e).divisors.card : ℝ) * (m.divisors.card : ℝ) := by
              rw [hcard]; push_cast; ring
          _ ≤ (A * ((p : ℝ) ^ e) ^ δ) * (A ^ smallCount δ m * (m : ℝ) ^ δ) := by
              have h1' : (0 : ℝ) ≤ A * ((p : ℝ) ^ e) ^ δ := by positivity
              have h2' : (0 : ℝ) ≤ (m : ℝ) ^ δ := by positivity
              exact mul_le_mul (le_trans hAe hbaseA) hIH (by positivity) h1'
          _ = A ^ (smallCount δ m + 1) * (((p : ℝ) ^ e) * (m : ℝ)) ^ δ := by
              rw [Real.mul_rpow (by positivity) (by positivity), hsplit]
              ring
          _ ≤ A ^ smallCount δ (p ^ e * m) * (((p : ℝ) ^ e) * (m : ℝ)) ^ δ := by
              have h2' : (0 : ℝ) ≤ (((p : ℝ) ^ e) * (m : ℝ)) ^ δ := by positivity
              exact mul_le_mul_of_nonneg_right hbudget h2'
          _ = A ^ smallCount δ n * (n : ℝ) ^ δ := by rw [hcast, hnm]
      · -- large prime: pay nothing, budget unchanged
        have hs2 : (2 : ℝ) ≤ (p : ℝ) ^ δ := hs
        have h2e : (e : ℝ) + 1 ≤ (2 : ℝ) ^ e := by
          have h : e + 1 ≤ 2 ^ e := Nat.succ_le_of_lt Nat.lt_two_pow_self
          exact_mod_cast h
        have hstep2 : (2 : ℝ) ^ e ≤ ((p : ℝ) ^ e) ^ δ := by
          rw [← hEq]
          exact pow_le_pow_left₀ (by norm_num) hs2 e
        have hbase1 : (e : ℝ) + 1 ≤ ((p : ℝ) ^ e) ^ δ := le_trans h2e hstep2
        have hcn := hcnt
        rw [if_neg (by linarith : ¬ ((p : ℝ) ^ δ < 2)), Nat.add_zero] at hcn
        have hbudget : A ^ smallCount δ m ≤ A ^ smallCount δ (p ^ e * m) :=
          pow_le_pow_right₀ hA1 hcn
        calc (n.divisors.card : ℝ)
            = ((p ^ e).divisors.card : ℝ) * (m.divisors.card : ℝ) := by
              rw [hcard]; push_cast; ring
          _ ≤ (((p : ℝ) ^ e) ^ δ) * (A ^ smallCount δ m * (m : ℝ) ^ δ) := by
              have h1' : (0 : ℝ) ≤ ((p : ℝ) ^ e) ^ δ := by positivity
              have h2' : (0 : ℝ) ≤ (m : ℝ) ^ δ := by positivity
              exact mul_le_mul (le_trans hAe hbase1) hIH (by positivity) h1'
          _ = A ^ smallCount δ m * (((p : ℝ) ^ e) * (m : ℝ)) ^ δ := by
              rw [Real.mul_rpow (by positivity) (by positivity)]
              ring
          _ ≤ A ^ smallCount δ (p ^ e * m) * (((p : ℝ) ^ e) * (m : ℝ)) ^ δ := by
              have h2' : (0 : ℝ) ≤ (((p : ℝ) ^ e) * (m : ℝ)) ^ δ := by positivity
              exact mul_le_mul_of_nonneg_right hbudget h2'
          _ = A ^ smallCount δ n * (n : ℝ) ^ δ := by rw [hcast, hnm]

/-- Small primes are bounded: `p ^ δ < 2` forces `p ≤ ⌈2 ^ (1 / δ)⌉`. -/
lemma smallPrime_le_ceil (δ : ℝ) (hδ : 0 < δ) {p : ℕ} (hp : (p : ℝ) ^ δ < 2) :
    p ≤ ⌈(2 : ℝ) ^ (1 / δ)⌉₊ := by
  have h1δ : (0 : ℝ) < 1 / δ := by positivity
  have hpow : ((2 : ℝ) ^ (1 / δ)) ^ δ = 2 := by
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2) (1 / δ) δ]
    have hmul : (1 / δ) * δ = 1 := by
      field_simp
    rw [hmul, Real.rpow_one]
  have hlt : (p : ℝ) ^ δ < ((2 : ℝ) ^ (1 / δ)) ^ δ := by
    rw [hpow]
    exact hp
  have hp_lt : (p : ℝ) < (2 : ℝ) ^ (1 / δ) :=
    (Real.rpow_lt_rpow_iff (x := (p : ℝ)) (y := (2 : ℝ) ^ (1 / δ)) (z := δ)
      (by positivity) (by positivity) hδ).mp hlt
  have hle : (p : ℝ) ≤ (⌈(2 : ℝ) ^ (1 / δ)⌉₊ : ℝ) := le_trans hp_lt.le (Nat.le_ceil _)
  exact_mod_cast hle

/-- The number of small prime divisors is bounded independently of `n`. -/
lemma smallCount_le (δ : ℝ) (hδ : 0 < δ) (n : ℕ) :
    smallCount δ n ≤ ⌈(2 : ℝ) ^ (1 / δ)⌉₊ + 1 := by
  unfold smallCount
  have hsub : n.primeFactors.filter (fun p : ℕ => (p : ℝ) ^ δ < 2)
      ⊆ Finset.range (⌈(2 : ℝ) ^ (1 / δ)⌉₊ + 1) := by
    intro p hp
    rw [Finset.mem_filter] at hp
    rw [Finset.mem_range]
    have hle := smallPrime_le_ceil δ hδ hp.2
    omega
  calc (n.primeFactors.filter (fun p : ℕ => (p : ℝ) ^ δ < 2)).card
      ≤ (Finset.range (⌈(2 : ℝ) ^ (1 / δ)⌉₊ + 1)).card := Finset.card_le_card hsub
    _ = ⌈(2 : ℝ) ^ (1 / δ)⌉₊ + 1 := Finset.card_range _

/-- **Divisor growth**: for every `δ > 0` the divisor function satisfies `τ n ≪_δ n ^ δ`
with a constant valid for all `n ≥ 1`. -/
theorem tau_le_rpow (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ δ := by
  obtain ⟨A, hApos, hA⟩ :=
    exists_pow_dom (q := (2 : ℝ) ^ δ) (Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hδ)
  set A' : ℝ := max A 1 with hA'def
  have hA'1 : 1 ≤ A' := le_max_right _ _
  have hA'pos : 0 < A' := lt_of_lt_of_le zero_lt_one hA'1
  have hAle : A ≤ A' := le_max_left _ _
  have hA'bound : ∀ e : ℕ, (e : ℝ) + 1 ≤ A' * ((2 : ℝ) ^ δ) ^ e := by
    intro e
    refine le_trans (hA e) ?_
    exact mul_le_mul_of_nonneg_right hAle (pow_nonneg (by positivity) e)
  refine ⟨A' ^ (⌈(2 : ℝ) ^ (1 / δ)⌉₊ + 1), by positivity, fun n hn => ?_⟩
  have hbudget := tau_le_rpow_budget hδ hA'1 hA'bound n hn
  have hcount := smallCount_le δ hδ n
  have hpowle : A' ^ smallCount δ n ≤ A' ^ (⌈(2 : ℝ) ^ (1 / δ)⌉₊ + 1) :=
    pow_le_pow_right₀ hA'1 hcount
  calc (n.divisors.card : ℝ)
      ≤ A' ^ smallCount δ n * (n : ℝ) ^ δ := hbudget
    _ ≤ A' ^ (⌈(2 : ℝ) ^ (1 / δ)⌉₊ + 1) * (n : ℝ) ^ δ :=
        mul_le_mul_of_nonneg_right hpowle (by positivity)

open Zsqrtd

namespace R2

/-! ## The finite set of Gaussian integers of a given norm -/

noncomputable def gbox (n : ℕ) : Finset GaussianInt :=
  ((Finset.Icc (-(n : ℤ)) (n : ℤ)) ×ˢ (Finset.Icc (-(n : ℤ)) (n : ℤ))).image
    (fun q : ℤ × ℤ => (⟨q.1, q.2⟩ : GaussianInt))

noncomputable def gsol (n : ℕ) : Finset GaussianInt :=
  (gbox n).filter (fun z => z.norm = (n : ℤ))

noncomputable def f (n : ℕ) : ℕ := (gsol n).card

lemma mem_gbox {n : ℕ} {z : GaussianInt} :
    z ∈ gbox n ↔ (-(n:ℤ) ≤ z.re ∧ z.re ≤ (n:ℤ)) ∧ (-(n:ℤ) ≤ z.im ∧ z.im ≤ (n:ℤ)) := by
  constructor
  · intro h
    simp only [gbox, Finset.mem_image] at h
    obtain ⟨q, hq, rfl⟩ := h
    rw [Finset.mem_product] at hq
    obtain ⟨h1, h2⟩ := hq
    rw [Finset.mem_Icc] at h1 h2
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · simpa using h1.1
    · simpa using h1.2
    · simpa using h2.1
    · simpa using h2.2
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine Finset.mem_image.mpr ⟨(z.re, z.im), ?_, rfl⟩
    rw [Finset.mem_product]
    exact ⟨by rw [Finset.mem_Icc]; exact ⟨h1, h2⟩, by rw [Finset.mem_Icc]; exact ⟨h3, h4⟩⟩

lemma norm_add_sq (z : GaussianInt) : z.norm = z.re * z.re + z.im * z.im := by
  rw [Zsqrtd.norm_def]; ring

lemma abs_self_mul (k : ℤ) : |k| * |k| = k * k := by
  rw [← pow_two, ← pow_two, sq_abs]

lemma abs_le_of_sq_le {k : ℤ} {n : ℕ} (h : k * k ≤ (n : ℤ)) : |k| ≤ (n : ℤ) := by
  have hsq : |k| * |k| ≤ (n : ℤ) := by rw [abs_self_mul]; exact h
  have hk := abs_nonneg k
  rcases eq_or_lt_of_le hk with h0 | h0
  · rw [← h0]; simp
  · have h1 : (1:ℤ) ≤ |k| := by omega
    have h3 : |k| * 1 ≤ |k| * |k| := mul_le_mul_of_nonneg_left h1 hk
    linarith

lemma mem_gsol {n : ℕ} {z : GaussianInt} : z ∈ gsol n ↔ z.norm = (n:ℤ) := by
  rw [gsol, Finset.mem_filter]
  constructor
  · rintro ⟨-, h⟩; exact h
  · intro h
    refine ⟨?_, h⟩
    rw [mem_gbox]
    have h1 : z.re * z.re + z.im * z.im = (n:ℤ) := by
      rw [← norm_add_sq]; exact h
    have h2 : z.re * z.re ≤ (n:ℤ) := by linarith [mul_self_nonneg z.im]
    have h3 : z.im * z.im ≤ (n:ℤ) := by linarith [mul_self_nonneg z.re]
    have h4 : (-(n:ℤ)) ≤ z.re ∧ z.re ≤ (n:ℤ) := abs_le.mp (abs_le_of_sq_le h2)
    have h5 : (-(n:ℤ)) ≤ z.im ∧ z.im ≤ (n:ℤ) := abs_le.mp (abs_le_of_sq_le h3)
    exact ⟨h4, h5⟩

lemma f_zero_le : f 0 ≤ 4 := by
  have hsub : gsol 0 ⊆ ({0} : Finset GaussianInt) := by
    intro z hz
    rw [mem_gsol] at hz
    have hz0 : z = 0 := GaussianInt.norm_eq_zero.mp (by simpa using hz)
    simp [hz0]
  have h1 : (gsol 0).card ≤ ({0} : Finset GaussianInt).card := Finset.card_le_card hsub
  have h2 : ({0} : Finset GaussianInt).card = 1 := by simp
  have : f 0 ≤ 1 := by simpa [f, h2] using h1
  omega

/-! ## Small values -/

lemma norm_one_cases {z : GaussianInt} (h : z.norm = 1) :
    z = 1 ∨ z = -1 ∨ z = (⟨0,1⟩ : GaussianInt) ∨ z = (⟨0,-1⟩ : GaussianInt) := by
  have h1 : z.re * z.re + z.im * z.im = 1 := by rw [← norm_add_sq]; exact h
  rcases eq_or_ne z.im 0 with him | him
  · have hre : z.re * z.re = 1 := by rw [him] at h1; simpa using h1
    rcases mul_self_eq_one_iff.mp hre with hre' | hre'
    · left; ext <;> simp [him, hre']
    · right; left; ext <;> simp [him, hre']
  · have hpos1 : (1:ℤ) ≤ z.im * z.im := by
      have := mul_self_pos.mpr him; omega
    have hre0 : z.re * z.re = 0 := by
      have := mul_self_nonneg z.re; linarith
    have hre : z.re = 0 := mul_self_eq_zero.mp hre0
    have him1 : z.im * z.im = 1 := by rw [hre] at h1; simpa using h1
    rcases mul_self_eq_one_iff.mp him1 with h | h
    · right; right; left; ext <;> simp [hre, h]
    · right; right; right; ext <;> simp [hre, h]

lemma gsol_one_subset :
    gsol 1 ⊆ ({1, -1, (⟨0,1⟩ : GaussianInt), (⟨0,-1⟩ : GaussianInt)} : Finset GaussianInt) := by
  intro z hz
  rw [mem_gsol] at hz
  have h : z.norm = 1 := by simpa using hz
  rcases norm_one_cases h with rfl | rfl | rfl | rfl <;> simp

lemma f_one_le : f 1 ≤ 4 := by
  have h1 : (gsol 1).card ≤
      ({1, -1, (⟨0,1⟩ : GaussianInt), (⟨0,-1⟩ : GaussianInt)} : Finset GaussianInt).card :=
    Finset.card_le_card gsol_one_subset
  have h2 : ({1, -1, (⟨0,1⟩ : GaussianInt), (⟨0,-1⟩ : GaussianInt)} : Finset GaussianInt).card = 4 := by
    decide
  simpa [f, h2] using h1

/-! ## Elements of prime norm are prime -/

lemma irreducible_of_norm_prime {π : GaussianInt} {p : ℕ} (hp : p.Prime) (hπ : π.norm = (p:ℤ)) :
    Irreducible π := by
  have hp2 : (2:ℤ) ≤ (p:ℤ) := by exact_mod_cast hp.two_le
  rw [irreducible_iff]
  constructor
  · intro hu
    have h1 : IsUnit π.norm := (Zsqrtd.isUnit_iff_norm_isUnit π).mp hu
    rw [hπ] at h1
    rcases Int.isUnit_iff.mp h1 with h | h <;> omega
  · intro a b hab
    have hnorm : a.norm * b.norm = (p:ℤ) := by rw [← Zsqrtd.norm_mul, ← hab]; exact hπ
    have hnat : a.norm.natAbs * b.norm.natAbs = p := by
      have h2 := congrArg Int.natAbs hnorm
      simpa [Int.natAbs_mul] using h2
    have hdvd : a.norm.natAbs ∣ p := ⟨b.norm.natAbs, hnat.symm⟩
    rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | h1
    · exact Or.inl (Zsqrtd.norm_eq_one_iff.mp h1)
    · refine Or.inr (Zsqrtd.norm_eq_one_iff.mp ?_)
      rw [h1] at hnat
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < p) (by rw [mul_one]; exact hnat)

lemma prime_of_norm_prime {π : GaussianInt} {p : ℕ} (hp : p.Prime) (hπ : π.norm = (p:ℤ)) :
    Prime π :=
  irreducible_iff_prime.mp (irreducible_of_norm_prime hp hπ)

/-! ## Splitting a representation along a split prime -/

lemma key_split {π : GaussianInt} {p : ℕ} (hp : p.Prime)
    (hstar : π * star π = (p : GaussianInt)) (hnrm : π.norm = (p : ℤ)) :
    ∀ (k m : ℕ) (z : GaussianInt), z.norm = ((p ^ k * m : ℕ) : ℤ) →
      ∃ j : ℕ, j ≤ k ∧ ∃ w : GaussianInt, w.norm = (m : ℤ) ∧
        z = π ^ j * (star π) ^ (k - j) * w := by
  intro k
  induction k with
  | zero =>
    intro m z hz
    exact ⟨0, Nat.zero_le 0, z, by simpa using hz, by simp⟩
  | succ k ih =>
    intro m z hz
    have hzp : z.norm = (p:ℤ) * ((p ^ k * m : ℕ) : ℤ) := by
      rw [hz]; push_cast; rw [pow_succ]; ring
    have hpne : (p:ℤ) ≠ 0 := by
      have := hp.two_le; omega
    have hpdvd : (p : GaussianInt) ∣ z * star z := by
      refine ⟨(((p ^ k * m : ℕ) : ℤ) : GaussianInt), ?_⟩
      calc z * star z = ((z.norm : ℤ) : GaussianInt) := (Zsqrtd.norm_eq_mul_conj z).symm
        _ = (((p:ℤ) * ((p ^ k * m : ℕ) : ℤ) : ℤ) : GaussianInt) := by rw [hzp]
        _ = ((p:ℤ) : GaussianInt) * (((p ^ k * m : ℕ) : ℤ) : GaussianInt) := by push_cast; ring
    have hpidvd : π ∣ (p : GaussianInt) := ⟨star π, hstar.symm⟩
    have hpi : π ∣ z * star z := dvd_trans hpidvd hpdvd
    rcases (prime_of_norm_prime hp hnrm).dvd_or_dvd hpi with h | h
    · obtain ⟨u, hu⟩ := h
      have hunorm : u.norm = ((p ^ k * m : ℕ) : ℤ) := by
        have h1 : z.norm = π.norm * u.norm := by rw [← Zsqrtd.norm_mul, hu]
        rw [h1, hnrm] at hzp
        exact mul_left_cancel₀ hpne hzp
      obtain ⟨j, hj, w, hw, hzw⟩ := ih m u hunorm
      refine ⟨j + 1, by omega, w, hw, ?_⟩
      have hsub : k + 1 - (j + 1) = k - j := by omega
      rw [hsub, hu, hzw, pow_succ]
      ring
    · obtain ⟨c, hc⟩ := h
      have h2 : star π ∣ z := ⟨star c, by
        have hh := congrArg star hc
        simpa using hh⟩
      obtain ⟨u, hu⟩ := h2
      have hunorm : u.norm = ((p ^ k * m : ℕ) : ℤ) := by
        have h1 : z.norm = (star π).norm * u.norm := by rw [← Zsqrtd.norm_mul, hu]
        rw [h1] at hzp
        simp only [Zsqrtd.norm_conj, hnrm] at hzp
        exact mul_left_cancel₀ hpne hzp
      obtain ⟨j, hj, w, hw, hzw⟩ := ih m u hunorm
      refine ⟨j, by omega, w, hw, ?_⟩
      have hsub : k + 1 - j = (k - j) + 1 := by omega
      rw [hsub, hu, hzw, pow_succ]
      ring

/-! ## The counting bound at a split prime -/

lemma card_split {p : ℕ} (hp : p.Prime) (h4 : Nat.mod p 4 ≠ 3) (k m : ℕ) :
    f (p ^ k * m) ≤ (k + 1) * f m := by
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (p := p) h4
  let π : GaussianInt := ⟨(a : ℤ), (b : ℤ)⟩
  have hnrm : π.norm = (p : ℤ) := by
    have h2 : ((a ^ 2 + b ^ 2 : ℕ) : ℤ) = (p : ℤ) := by rw [hab]
    push_cast at h2
    rw [norm_add_sq]
    simp only [π]
    simpa [sq] using h2
  have hstar : π * star π = (p : GaussianInt) := by
    rw [← Zsqrtd.norm_eq_mul_conj, hnrm]
    push_cast
    ring
  have hsub : gsol (p ^ k * m) ⊆
      (Finset.range (k + 1)).biUnion
        (fun j => (gsol m).image (fun w => π ^ j * (star π) ^ (k - j) * w)) := by
    intro z hz
    rw [mem_gsol] at hz
    obtain ⟨j, hj, w, hw, hzw⟩ := key_split hp hstar hnrm k m z hz
    rw [Finset.mem_biUnion]
    exact ⟨j, by rw [Finset.mem_range]; omega,
      Finset.mem_image.mpr ⟨w, by rwa [mem_gsol], hzw.symm⟩⟩
  have h2 : ((Finset.range (k + 1)).biUnion
      (fun j => (gsol m).image (fun w => π ^ j * (star π) ^ (k - j) * w))).card
      ≤ (k + 1) * (gsol m).card := by
    have h3 := Finset.card_biUnion_le_card_mul (Finset.range (k + 1))
      (fun j => (gsol m).image (fun w => π ^ j * (star π) ^ (k - j) * w)) (gsol m).card
      (fun j _ => Finset.card_image_le)
    simpa [Finset.card_range] using h3
  calc f (p ^ k * m) = (gsol (p ^ k * m)).card := rfl
    _ ≤ ((Finset.range (k + 1)).biUnion
          (fun j => (gsol m).image (fun w => π ^ j * (star π) ^ (k - j) * w))).card :=
        Finset.card_le_card hsub
    _ ≤ (k + 1) * (gsol m).card := h2
    _ = (k + 1) * f m := rfl

/-! ## The counting bound at an inert prime -/

lemma inert_dvd {p : ℕ} (hp : p.Prime) (hp3 : Nat.mod p 4 = 3) {z : GaussianInt}
    (h : (p : ℤ) ∣ z.norm) : (p : GaussianInt) ∣ z := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hpprime : Prime (p : GaussianInt) :=
    GaussianInt.prime_of_nat_prime_of_mod_four_eq_three p hp3
  obtain ⟨t, ht⟩ := h
  have hpdvd : (p : GaussianInt) ∣ z * star z := by
    refine ⟨(t : GaussianInt), ?_⟩
    calc z * star z = ((z.norm : ℤ) : GaussianInt) := (Zsqrtd.norm_eq_mul_conj z).symm
      _ = (((p:ℤ) * t : ℤ) : GaussianInt) := by rw [ht]
      _ = ((p:ℤ) : GaussianInt) * (t : GaussianInt) := by push_cast; ring
  rcases hpprime.dvd_or_dvd hpdvd with hh | hh
  · exact hh
  · have h2 : star (p : GaussianInt) ∣ z := ⟨star hh.choose, by
      simpa using congrArg star hh.choose_spec⟩
    rwa [show star (p : GaussianInt) = (p : GaussianInt) from by simp] at h2

lemma inert_step {p : ℕ} (hp : p.Prime) (hp3 : Nat.mod p 4 = 3) (c : ℕ) {z : GaussianInt}
    (hz : z.norm = ((p ^ 2 * c : ℕ) : ℤ)) :
    ∃ u : GaussianInt, u.norm = (c : ℤ) ∧ z = (p : GaussianInt) * u := by
  have hp2ne : (p : ℤ) ≠ 0 := by have := hp.two_le; omega
  have hzp : z.norm = (p : ℤ) * ((p * c : ℕ) : ℤ) := by
    rw [hz]; push_cast; ring
  obtain ⟨u, hu⟩ := inert_dvd hp hp3 (z := z) ⟨((p * c : ℕ) : ℤ), hzp⟩
  refine ⟨u, ?_, hu⟩
  have h1 : z.norm = (p : GaussianInt).norm * u.norm := by rw [← Zsqrtd.norm_mul, hu]
  have h2 : (p : GaussianInt).norm = (p : ℤ) * (p : ℤ) := by
    simp [Zsqrtd.norm_natCast]
  rw [h2] at h1
  have h3 : (p : ℤ) * (p : ℤ) * u.norm = (p : ℤ) * (p : ℤ) * (c : ℤ) := by
    rw [← h1, hz]; push_cast; ring
  exact mul_left_cancel₀ (mul_ne_zero hp2ne hp2ne) h3

lemma card_inert {p : ℕ} (hp : p.Prime) (hp3 : Nat.mod p 4 = 3) {m : ℕ} (hm : ¬ p ∣ m) :
    ∀ k : ℕ, f (p ^ k * m) ≤ f m := by
  have hp2ne : (p : ℤ) ≠ 0 := by have := hp.two_le; omega
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  rcases k with _ | _ | k
  · exact le_of_eq (by simp only [pow_zero, one_mul])
  · have hcard0 : (gsol (p ^ 1 * m)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro z hz
      rw [mem_gsol] at hz
      have hz1 : z.norm = (p : ℤ) * (m : ℤ) := by
        rw [hz]; push_cast; ring
      obtain ⟨u, hu⟩ := inert_dvd hp hp3 (z := z) ⟨(m : ℤ), hz1⟩
      have h1 : z.norm = (p : GaussianInt).norm * u.norm := by rw [← Zsqrtd.norm_mul, hu]
      have h2 : (p : GaussianInt).norm = (p : ℤ) * (p : ℤ) := by simp [Zsqrtd.norm_natCast]
      rw [h2] at h1
      rw [hz1] at h1
      have h3 : (m : ℤ) = (p : ℤ) * u.norm := by
        rw [mul_assoc] at h1
        exact mul_left_cancel₀ hp2ne h1
      have h4 : p ∣ m := by
        have h6 : (p : ℤ) ∣ (m : ℤ) := ⟨u.norm, h3⟩
        exact_mod_cast h6
      exact hm h4
    show (gsol (p ^ 1 * m)).card ≤ f m
    rw [hcard0]
    exact Nat.zero_le _
  · have hsub : gsol (p ^ (k + 2) * m) ⊆ (gsol (p ^ k * m)).image
        (fun u => (p : GaussianInt) * u) := by
      intro z hz
      rw [mem_gsol] at hz
      have hz' : z.norm = ((p ^ 2 * (p ^ k * m) : ℕ) : ℤ) := by
        have hexp : p ^ (k + 2) * m = p ^ 2 * (p ^ k * m) := by
          rw [show k + 2 = 2 + k by omega, pow_add]; ring
        rw [hz, hexp]
      obtain ⟨u, hu, hzu⟩ := inert_step hp hp3 (p ^ k * m) hz'
      exact Finset.mem_image.mpr ⟨u, by rwa [mem_gsol], hzu.symm⟩
    have hcard : (gsol (p ^ (k + 2) * m)).card ≤ (gsol (p ^ k * m)).card := by
      calc (gsol (p ^ (k + 2) * m)).card
          ≤ ((gsol (p ^ k * m)).image (fun u => (p : GaussianInt) * u)).card :=
            Finset.card_le_card hsub
        _ ≤ (gsol (p ^ k * m)).card := Finset.card_image_le
    exact le_trans hcard (ih k (by omega))

/-! ## The counting bound at the prime two -/

lemma two_dvd {z : GaussianInt} (h : (2 : ℤ) ∣ z.norm) : (⟨1, 1⟩ : GaussianInt) ∣ z := by
  have hπ : (⟨1, 1⟩ : GaussianInt).norm = (2 : ℤ) := by rw [norm_add_sq]; norm_num
  have hprime : Prime (⟨1, 1⟩ : GaussianInt) := prime_of_norm_prime (by norm_num) hπ
  have hπ2 : (⟨1, 1⟩ : GaussianInt) ∣ (2 : GaussianInt) :=
    ⟨star (⟨1, 1⟩ : GaussianInt), by rw [← Zsqrtd.norm_eq_mul_conj, hπ]; push_cast; ring⟩
  obtain ⟨t, ht⟩ := h
  have hpdvd : (2 : GaussianInt) ∣ z * star z := by
    refine ⟨(t : GaussianInt), ?_⟩
    calc z * star z = ((z.norm : ℤ) : GaussianInt) := (Zsqrtd.norm_eq_mul_conj z).symm
      _ = (((2:ℤ) * t : ℤ) : GaussianInt) := by rw [ht]
      _ = ((2:ℤ) : GaussianInt) * (t : GaussianInt) := by push_cast; ring
  have hpi : (⟨1, 1⟩ : GaussianInt) ∣ z * star z := dvd_trans hπ2 hpdvd
  rcases hprime.dvd_or_dvd hpi with hh | hh
  · exact hh
  · have h2 : star (⟨1, 1⟩ : GaussianInt) ∣ z := ⟨star hh.choose, by
      simpa using congrArg star hh.choose_spec⟩
    have hassoc : star (⟨1, 1⟩ : GaussianInt) = (-Zsqrtd.sqrtd) * (⟨1, 1⟩ : GaussianInt) := by
      ext <;> simp [Zsqrtd.star_mk]
    rw [hassoc] at h2
    obtain ⟨w, hw⟩ := h2
    exact ⟨(-Zsqrtd.sqrtd) * w, by rw [hw]; ring⟩

lemma card_two (m : ℕ) : ∀ k : ℕ, f (2 ^ k * m) ≤ f m := by
  have hπ : (⟨1, 1⟩ : GaussianInt).norm = (2 : ℤ) := by rw [norm_add_sq]; norm_num
  intro k
  induction k with
  | zero => exact le_of_eq (by simp only [pow_zero, one_mul])
  | succ k ih =>
    have hsub : gsol (2 ^ (k + 1) * m) ⊆ (gsol (2 ^ k * m)).image
        (fun u => (⟨1, 1⟩ : GaussianInt) * u) := by
      intro z hz
      rw [mem_gsol] at hz
      have hz' : (2 : ℤ) ∣ z.norm := by
        rw [hz]
        have : ((2 ^ (k + 1) * m : ℕ) : ℤ) = 2 * ((2 ^ k * m : ℕ) : ℤ) := by
          push_cast; rw [pow_succ]; ring
        rw [this]
        exact dvd_mul_right 2 _
      obtain ⟨u, hu⟩ := two_dvd hz'
      refine Finset.mem_image.mpr ⟨u, ?_, hu.symm⟩
      rw [mem_gsol]
      have h1 : z.norm = (⟨1, 1⟩ : GaussianInt).norm * u.norm := by rw [← Zsqrtd.norm_mul, hu]
      rw [hπ] at h1
      rw [hz] at h1
      have hcast : ((2 ^ (k + 1) * m : ℕ) : ℤ) = 2 * ((2 ^ k * m : ℕ) : ℤ) := by
        push_cast; rw [pow_succ]; ring
      rw [hcast] at h1
      exact mul_left_cancel₀ (by norm_num : (2:ℤ) ≠ 0) h1.symm
    have hcard : (gsol (2 ^ (k + 1) * m)).card ≤ (gsol (2 ^ k * m)).card := by
      calc (gsol (2 ^ (k + 1) * m)).card
          ≤ ((gsol (2 ^ k * m)).image (fun u => (⟨1, 1⟩ : GaussianInt) * u)).card :=
            Finset.card_le_card hsub
        _ ≤ (gsol (2 ^ k * m)).card := Finset.card_image_le
    exact le_trans hcard ih

/-! ## Divisor estimates -/

lemma le_two_pow (n : ℕ) : n ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h : 0 < 2 ^ k := Nat.two_pow_pos k
    calc k + 1 ≤ 2 ^ k + 2 ^ k := by omega
      _ = 2 ^ (k + 1) := by rw [pow_succ]; ring

lemma divisors_card_le_of_dvd {m n : ℕ} (hn : n ≠ 0) (h : m ∣ n) :
    m.divisors.card ≤ n.divisors.card :=
  Finset.card_le_card (Nat.divisors_subset_of_dvd hn h)

lemma pow_mul_eq_pow_mul {p : ℕ} (hp : p.Prime) {a b u v : ℕ}
    (hu : ¬ p ∣ u) (hv : ¬ p ∣ v) (h : p ^ a * u = p ^ b * v) : a = b ∧ u = v := by
  have hp0 : 0 < p := hp.pos
  rcases le_total a b with hab | hba
  · have h2 : p ^ b * v = p ^ a * (p ^ (b - a) * v) := by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hab]
    rw [← h] at h2
    have h3 : u = p ^ (b - a) * v := Nat.mul_left_cancel (pow_pos hp0 a) h2
    have h4 : b - a = 0 := by
      rcases Nat.eq_zero_or_pos (b - a) with h0 | hpos
      · exact h0
      · exfalso
        have hdvd : p ∣ p ^ (b - a) * v := by
          have h1 : p ∣ p ^ (b - a) := by
            simpa using pow_dvd_pow p (show 1 ≤ b - a by omega)
          exact h1.mul_right v
        rw [← h3] at hdvd
        exact hu hdvd
    refine ⟨by omega, ?_⟩
    rw [h4] at h3
    simpa using h3
  · have h2 : p ^ b * (p ^ (a - b) * u) = p ^ b * v := by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hba]
      exact h
    have h3 : p ^ (a - b) * u = v := Nat.mul_left_cancel (pow_pos hp0 b) h2
    have h4 : a - b = 0 := by
      rcases Nat.eq_zero_or_pos (a - b) with h0 | hpos
      · exact h0
      · exfalso
        have hdvd : p ∣ p ^ (a - b) * u := by
          have h1 : p ∣ p ^ (a - b) := by
            simpa using pow_dvd_pow p (show 1 ≤ a - b by omega)
          exact h1.mul_right u
        rw [h3] at hdvd
        exact hv hdvd
    refine ⟨by omega, ?_⟩
    rw [h4] at h3
    simpa using h3

lemma card_divisors_prime_pow_mul {p : ℕ} (hp : p.Prime) {m : ℕ} (hm : ¬ p ∣ m) (e : ℕ) :
    (e + 1) * m.divisors.card ≤ (p ^ e * m).divisors.card := by
  have hm0 : m ≠ 0 := by rintro rfl; exact hm (dvd_zero p)
  have hpm0 : p ^ e * m ≠ 0 := mul_ne_zero (pow_ne_zero e hp.ne_zero) hm0
  have hprod : ((Finset.range (e + 1)) ×ˢ m.divisors).card = (e + 1) * m.divisors.card := by
    rw [Finset.card_product, Finset.card_range]
  rw [← hprod]
  refine Finset.card_le_card_of_injOn (fun x : ℕ × ℕ => p ^ x.1 * x.2) ?_ ?_
  · rintro ⟨i, d⟩ hx
    rw [Finset.mem_coe, Finset.mem_product] at hx
    obtain ⟨hi, hd⟩ := hx
    rw [Finset.mem_range] at hi
    rw [Nat.mem_divisors] at hd
    rw [Finset.mem_coe, Nat.mem_divisors]
    exact ⟨mul_dvd_mul (pow_dvd_pow p (by omega)) hd.1, hpm0⟩
  · rintro ⟨i, d⟩ hx ⟨i', d'⟩ hy heq
    rw [Finset.mem_coe, Finset.mem_product] at hx hy
    obtain ⟨hi, hd⟩ := hx
    obtain ⟨hi', hd'⟩ := hy
    rw [Finset.mem_range] at hi hi'
    rw [Nat.mem_divisors] at hd hd'
    have hnd : ¬ p ∣ d := fun hpd => hm (dvd_trans hpd hd.1)
    have hnd' : ¬ p ∣ d' := fun hpd => hm (dvd_trans hpd hd'.1)
    obtain ⟨h1, h2⟩ := pow_mul_eq_pow_mul hp hnd hnd' heq
    exact Prod.ext h1 h2

/-! ## The main counting bound -/

lemma main_bound (n : ℕ) (hn : n ≠ 0) : f n ≤ 4 * n.divisors.card := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr hn) with h1 | h2
  · rw [← h1, Nat.divisors_one]
    simpa using f_one_le
  · have hn0 : n ≠ 0 := hn
    set p := n.minFac with hpdef
    have hpprime : p.Prime := Nat.minFac_prime (by omega)
    have hpdvd : p ∣ n := Nat.minFac_dvd n
    set e := Nat.findGreatest (fun e => p ^ e ∣ n) n with hedef
    have hep : p ^ e ∣ n :=
      Nat.findGreatest_spec (P := fun k => p ^ k ∣ n) (show 0 ≤ n by omega) (one_dvd n)
    have hepos : 0 < e := by
      have h1e : p ^ 1 ∣ n := by simpa using hpdvd
      have h2e : 1 ≤ Nat.findGreatest (fun k => p ^ k ∣ n) n :=
        Nat.le_findGreatest (P := fun k => p ^ k ∣ n) (show 1 ≤ n by omega) h1e
      omega
    set m := n / p ^ e with hmdef
    have hnm : n = p ^ e * m := (Nat.mul_div_cancel' hep).symm
    have hebound : ∀ k : ℕ, p ^ k ∣ n → k ≤ n := by
      intro k hk
      have h1 : p ^ k ≤ n := Nat.le_of_dvd (by omega) hk
      have h2 : k ≤ p ^ k := by
        calc k ≤ 2 ^ k := le_two_pow k
          _ ≤ p ^ k := Nat.pow_le_pow_left hpprime.two_le k
      omega
    have hpdvdm : ¬ p ∣ m := by
      intro hpm
      have hpe1 : p ^ (e + 1) ∣ n := by
        rw [hnm, pow_succ]
        exact mul_dvd_mul_left (p ^ e) hpm
      have hle : e + 1 ≤ n := hebound (e + 1) hpe1
      exact (Nat.findGreatest_is_greatest (P := fun k => p ^ k ∣ n)
        (show e < e + 1 by omega) hle) hpe1
    have hmpos : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · rw [h, mul_zero] at hnm
        omega
      · exact h
    have hmlt : m < n := by
      rw [hnm]
      have h2e : 1 < p ^ e := by
        have hp2 : 2 ≤ p := hpprime.two_le
        calc 1 < 2 := by norm_num
          _ ≤ p := hp2
          _ ≤ p ^ e := by
              calc p ≤ p ^ 1 := by simp
                _ ≤ p ^ e := Nat.pow_le_pow_right (by omega : 0 < p) hepos
      exact lt_mul_of_one_lt_left hmpos h2e
    by_cases h4 : Nat.mod p 4 = 3
    · have hstep : f n ≤ f m := by
        rw [hnm]
        exact card_inert hpprime h4 hpdvdm e
      have him := ih m hmlt (by omega)
      have htau : m.divisors.card ≤ n.divisors.card :=
        divisors_card_le_of_dvd hn0 (Nat.div_dvd_of_dvd hep)
      calc f n ≤ f m := hstep
        _ ≤ 4 * m.divisors.card := him
        _ ≤ 4 * n.divisors.card := Nat.mul_le_mul_left 4 htau
    · have hstep : f n ≤ (e + 1) * f m := by
        rw [hnm]
        exact card_split hpprime h4 e m
      have him := ih m hmlt (by omega)
      have htau : (e + 1) * m.divisors.card ≤ n.divisors.card := by
        rw [hnm]
        exact card_divisors_prime_pow_mul hpprime hpdvdm e
      calc f n ≤ (e + 1) * f m := hstep
        _ ≤ (e + 1) * (4 * m.divisors.card) := Nat.mul_le_mul_left (e + 1) him
        _ = 4 * ((e + 1) * m.divisors.card) := by ring
        _ ≤ 4 * n.divisors.card := Nat.mul_le_mul_left 4 htau

lemma bound_all (n : ℕ) : f n ≤ 4 * n.divisors.card + 4 := by
  rcases eq_or_ne n 0 with h | h
  · rw [h]
    have h0 : (0:ℕ).divisors.card = 0 := by rw [Nat.divisors_zero]; rfl
    rw [h0]
    simpa using f_zero_le
  · have := main_bound n h
    omega

end R2

open R2

/-- `r₂(R) ≤ 4 τ(|R|) + 4`: a set of lattice points on the circle `x² + y² = R` has at most
`4 * (|R|).divisors.card + 4` elements. -/
theorem sumSqBound : ∀ (T : Finset (ℤ × ℤ)) (R : ℤ),
    (∀ p ∈ T, p.1 ^ 2 + p.2 ^ 2 = R) → T.card ≤ 4 * R.natAbs.divisors.card + 4 := by
  intro T R hT
  rcases lt_or_ge R 0 with hR | hR
  · have hT0 : T = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro q hq
      have h1 := hT q hq
      have h2 : (0:ℤ) ≤ q.1 ^ 2 + q.2 ^ 2 := by
        have h3 := sq_nonneg q.1
        have h4 := sq_nonneg q.2
        linarith
      omega
    rw [hT0, Finset.card_empty]
    exact Nat.zero_le _
  · have hNcast : ((R.natAbs : ℕ) : ℤ) = R := Int.natAbs_of_nonneg hR
    have hsub : Set.MapsTo (fun q : ℤ × ℤ => (⟨q.1, q.2⟩ : GaussianInt))
        (T : Set (ℤ × ℤ)) (gsol R.natAbs : Set GaussianInt) := by
      intro q hq
      rw [Finset.mem_coe] at hq ⊢
      rw [mem_gsol]
      have h1 := hT q hq
      have h2 : (⟨q.1, q.2⟩ : GaussianInt).norm = q.1 ^ 2 + q.2 ^ 2 := by
        rw [norm_add_sq]; ring
      rw [h2, h1, hNcast]
    have hinj : (T : Set (ℤ × ℤ)).InjOn (fun q : ℤ × ℤ => (⟨q.1, q.2⟩ : GaussianInt)) := by
      intro a _ b _ hab
      have h1 : a.1 = b.1 := by
        have h := congrArg Zsqrtd.re hab
        simpa using h
      have h2 : a.2 = b.2 := by
        have h := congrArg Zsqrtd.im hab
        simpa using h
      exact Prod.ext h1 h2
    have hcard := Finset.card_le_card_of_injOn
      (fun q : ℤ × ℤ => (⟨q.1, q.2⟩ : GaussianInt)) hsub hinj
    have hbound := bound_all R.natAbs
    calc T.card ≤ (gsol R.natAbs).card := hcard
      _ ≤ 4 * R.natAbs.divisors.card + 4 := hbound

namespace CubicSupport

/-- With `s = a + b` fixed, `a^2 - a*b + b^2` is a nondegenerate quadratic in `a`. -/
lemma quad_eq (a b : ℤ) :
    a ^ 2 - a * b + b ^ 2 = 3 * a ^ 2 - 3 * (a + b) * a + (a + b) ^ 2 := by
  ring

/-- Two integer pairs with the same sum and the same `a^2 - a*b + b^2` agree up to swap. -/
lemma fiber_le_two {s t a b a' b' : ℤ}
    (h1 : a + b = s) (h2 : a' + b' = s)
    (h3 : a ^ 2 - a * b + b ^ 2 = t) (h4 : a' ^ 2 - a' * b' + b' ^ 2 = t) :
    (a = a' ∧ b = b') ∨ (a = b' ∧ b = a') := by
  have hq1 : 3 * a ^ 2 - 3 * s * a + s ^ 2 = t := by
    have h := quad_eq a b
    rw [h1] at h
    linarith [h, h3]
  have hq2 : 3 * a' ^ 2 - 3 * s * a' + s ^ 2 = t := by
    have h := quad_eq a' b'
    rw [h2] at h
    linarith [h, h4]
  have e1 : 3 * a ^ 2 - 3 * s * a = t - s ^ 2 := by linarith [hq1]
  have e2 : 3 * a' ^ 2 - 3 * s * a' = t - s ^ 2 := by linarith [hq2]
  have hkey : (3 * (a - a')) * (a + a' - s) = 0 := by
    have hid : (3 * (a - a')) * (a + a' - s)
        = (3 * a ^ 2 - 3 * s * a) - (3 * a' ^ 2 - 3 * s * a') := by ring
    rw [hid, e1, e2]
    ring
  rcases mul_eq_zero.mp hkey with h | h
  · have haa : a = a' := by linarith [h]
    exact Or.inl ⟨haa, by linarith [h1, h2, haa]⟩
  · have hsum : a + a' = s := by linarith [h]
    have hb : b = a' := by linarith [h1, hsum]
    have hb' : b' = a := by linarith [h2, hsum]
    exact Or.inr ⟨hb'.symm, hb⟩

/-- `a^3 + b^3` factors through the pair `(a+b, a^2 - a*b + b^2)`. -/
lemma cube_sum_factor (a b : ℤ) :
    a ^ 3 + b ^ 3 = (a + b) * (a ^ 2 - a * b + b ^ 2) := by
  ring

noncomputable def theta (k : ℤ) (θ : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * θ * (k : ℝ)) : ℝ) * Complex.I)

lemma theta_zero (θ : ℝ) : theta 0 θ = 1 := by
  unfold theta
  simp

lemma theta_add (k l : ℤ) (θ : ℝ) : theta k θ * theta l θ = theta (k + l) θ := by
  unfold theta
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma theta_conj (k : ℤ) (θ : ℝ) : star (theta k θ) = theta (-k) θ := by
  unfold theta
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

lemma norm_theta (k : ℤ) (θ : ℝ) : ‖theta k θ‖ = 1 := by
  unfold theta
  rw [Complex.norm_exp_ofReal_mul_I]

lemma continuous_theta (k : ℤ) : Continuous (fun θ : ℝ => theta k θ) := by
  unfold theta
  fun_prop

theorem integral_theta (k : ℤ) :
    ∫ θ in (0 : ℝ)..1, theta k θ = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp [theta_zero]
  · have htwo : (2 * Real.pi : ℂ) ≠ 0 := by
      refine mul_ne_zero (by norm_num) ?_
      exact_mod_cast Real.pi_ne_zero
    have hne : ((k : ℂ) * (2 * Real.pi * Complex.I)) ≠ 0 := by
      refine mul_ne_zero (by exact_mod_cast hk) ?_
      exact mul_ne_zero htwo Complex.I_ne_zero
    have hpt : ∀ θ : ℝ, theta k θ
        = Complex.exp (((k : ℂ) * (2 * Real.pi * Complex.I)) * (θ : ℂ)) := by
      intro θ
      unfold theta
      congr 1
      push_cast
      ring
    simp only [hpt, if_neg hk]
    rw [integral_exp_mul_complex (c := (k : ℂ) * (2 * Real.pi * Complex.I)) hne]
    have hexp : Complex.exp ((k : ℂ) * (2 * Real.pi * Complex.I)) = 1 := by
      rw [Complex.exp_eq_one_iff]
      exact ⟨k, by push_cast; ring⟩
    simp [hexp]

noncomputable def T {ι : Type*} (A : Finset ι) (f : ι → ℤ) (θ : ℝ) : ℂ :=
  ∑ a ∈ A, theta (f a) θ

lemma continuous_theta_sum {ι : Type*} (A : Finset ι) (g : ι → ℤ) :
    Continuous (fun θ : ℝ => ∑ j ∈ A, theta (g j) θ) := by
  unfold theta
  fun_prop

lemma continuous_T {ι : Type*} (A : Finset ι) (f : ι → ℤ) : Continuous (fun θ : ℝ => T A f θ) := by
  unfold T theta
  fun_prop

lemma norm_T_le {ι : Type*} (A : Finset ι) (f : ι → ℤ) (θ : ℝ) : ‖T A f θ‖ ≤ (A.card : ℝ) := by
  calc ‖T A f θ‖ ≤ ∑ a ∈ A, ‖theta (f a) θ‖ := norm_sum_le _ _
    _ = ∑ a ∈ A, (1 : ℝ) := Finset.sum_congr rfl fun a _ => norm_theta _ _
    _ = (A.card : ℝ) := by simp

lemma conj_T {ι : Type*} (A : Finset ι) (f : ι → ℤ) (θ : ℝ) :
    star (T A f θ) = ∑ b ∈ A, theta (-(f b)) θ := by
  unfold T
  rw [star_sum]
  exact Finset.sum_congr rfl fun b _ => theta_conj (f b) θ

lemma normSq_T {ι : Type*} (A : Finset ι) (f : ι → ℤ) (θ : ℝ) :
    ((‖T A f θ‖ ^ 2 : ℝ) : ℂ) = ∑ i ∈ A, ∑ j ∈ A, theta (f i - f j) θ := by
  have hlift : ((‖T A f θ‖ ^ 2 : ℝ) : ℂ) = T A f θ * star (T A f θ) := by
    have h1 : T A f θ * star (T A f θ) = (Complex.normSq (T A f θ) : ℂ) := by
      rw [Complex.star_def]
      exact Complex.mul_conj _
    rw [h1, Complex.normSq_eq_norm_sq]
  rw [hlift, conj_T]
  unfold T
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [theta_add, show f a + -(f b) = f a - f b from by ring]

theorem parseval {ι : Type*} (A : Finset ι) (f : ι → ℤ) :
    ∫ θ in (0 : ℝ)..1, ‖T A f θ‖ ^ 2
      = ((∑ i ∈ A, (A.filter (fun j => f j = f i)).card : ℕ) : ℝ) := by
  have hnat : ∀ i ∈ A, (∑ j ∈ A, (if f i = f j then (1 : ℕ) else 0))
      = (A.filter (fun j => f j = f i)).card := by
    intro i _
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : f j = f i
    · rw [if_pos h.symm, if_pos h]
    · have h' : ¬ (f i = f j) := fun hh => h hh.symm
      rw [if_neg h', if_neg h]
  have hcomplex : ∫ θ in (0 : ℝ)..1, ((‖T A f θ‖ ^ 2 : ℝ) : ℂ)
      = ((∑ i ∈ A, (A.filter (fun j => f j = f i)).card : ℕ) : ℂ) := by
    have hstep : ∀ θ : ℝ, ((‖T A f θ‖ ^ 2 : ℝ) : ℂ)
        = ∑ i ∈ A, ∑ j ∈ A, theta (f i - f j) θ := normSq_T A f
    simp only [hstep]
    rw [intervalIntegral.integral_finsetSum]
    · rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [intervalIntegral.integral_finsetSum]
      · rw [← hnat i hi, Nat.cast_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [integral_theta]
        push_cast
        by_cases h : f j = f i
        · have hk : f i - f j = 0 := by
            rw [sub_eq_zero]
            exact h.symm
          rw [if_pos hk, if_pos h.symm]
        · have hk : f i - f j ≠ 0 := by
            intro hh
            rw [sub_eq_zero] at hh
            exact h hh.symm
          have h' : ¬ (f i = f j) := fun hh => h hh.symm
          rw [if_neg hk, if_neg h']
      · intro j _
        exact (continuous_theta (f i - f j)).intervalIntegrable 0 1
    · intro i _
      exact (continuous_theta_sum A fun j => f i - f j).intervalIntegrable 0 1
  have hreal : ((∫ θ in (0 : ℝ)..1, ‖T A f θ‖ ^ 2 : ℝ) : ℂ)
      = ∫ θ in (0 : ℝ)..1, ((‖T A f θ‖ ^ 2 : ℝ) : ℂ) :=
    (intervalIntegral.integral_ofReal).symm
  rw [← Complex.ofReal_inj, hreal, hcomplex]
  simp only [Complex.ofReal_natCast]

/-! ### Layer C: Hadamard coordinates and the exact moment identities

For a quadruple `(a,b,c,d)` the Hadamard coordinates linearise `Q = ∑ x²` and
`T = ∑ x³`; these are the two identities on which the `12 τ` fibre bound of
discussion #5737 rests. -/

/-- Sum coordinate. -/
def hS (a b c d : ℤ) : ℤ := a + b + c + d

/-- First difference coordinate. -/
def hU (a b c d : ℤ) : ℤ := a - b + c - d

/-- Second difference coordinate. -/
def hV (a b c d : ℤ) : ℤ := a + b - c - d

/-- Third difference coordinate. -/
def hW (a b c d : ℤ) : ℤ := a - b - c + d

/-- `4 ∑ x² = S² + U² + V² + W²`. -/
lemma hadamard_sq (a b c d : ℤ) :
    4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2)
      = hS a b c d ^ 2 + hU a b c d ^ 2 + hV a b c d ^ 2 + hW a b c d ^ 2 := by
  unfold hS hU hV hW
  ring

/-- `16 ∑ x³ = S³ + 3 S (U² + V² + W²) + 6 U V W`. -/
lemma hadamard_cube (a b c d : ℤ) :
    16 * (a ^ 3 + b ^ 3 + c ^ 3 + d ^ 3)
      = hS a b c d ^ 3
        + 3 * hS a b c d * (hU a b c d ^ 2 + hV a b c d ^ 2 + hW a b c d ^ 2)
        + 6 * hU a b c d * hV a b c d * hW a b c d := by
  unfold hS hU hV hW
  ring

/-- 2-vs-2 defect carried by one half: the discriminant factors through the two `x`-values. -/
lemma defect_factor_x (x1 x2 y1 y2 : ℤ) :
    (x1 + x2 - y1 - y2) ^ 4
        + 3 * (x1 ^ 2 + x2 ^ 2 - y1 ^ 2 - y2 ^ 2) ^ 2
        - 4 * (x1 + x2 - y1 - y2) * (x1 ^ 3 + x2 ^ 3 - y1 ^ 3 - y2 ^ 3)
      = 3 * (2 * (x1 + x2 - y1 - y2) * x1 - (x1 + x2 - y1 - y2) ^ 2
              - (x1 ^ 2 + x2 ^ 2 - y1 ^ 2 - y2 ^ 2))
            * (2 * (x1 + x2 - y1 - y2) * x2 - (x1 + x2 - y1 - y2) ^ 2
              - (x1 ^ 2 + x2 ^ 2 - y1 ^ 2 - y2 ^ 2)) := by
  ring

/-- The same discriminant factored through the two `y`-values. -/
lemma defect_factor_y (x1 x2 y1 y2 : ℤ) :
    (x1 + x2 - y1 - y2) ^ 4
        + 3 * (x1 ^ 2 + x2 ^ 2 - y1 ^ 2 - y2 ^ 2) ^ 2
        - 4 * (x1 + x2 - y1 - y2) * (x1 ^ 3 + x2 ^ 3 - y1 ^ 3 - y2 ^ 3)
      = 3 * (2 * (x1 + x2 - y1 - y2) * y1 + (x1 + x2 - y1 - y2) ^ 2
              - (x1 ^ 2 + x2 ^ 2 - y1 ^ 2 - y2 ^ 2))
            * (2 * (x1 + x2 - y1 - y2) * y2 + (x1 + x2 - y1 - y2) ^ 2
              - (x1 ^ 2 + x2 ^ 2 - y1 ^ 2 - y2 ^ 2)) := by
  ring

/-- Vanishing of the defect forces one of the two `x`'s onto the linear equation. -/
lemma defect_zero_imp (x1 x2 y1 y2 : ℤ)
    (hD : (x1 + x2 - y1 - y2) ^ 4
        + 3 * (x1 ^ 2 + x2 ^ 2 - y1 ^ 2 - y2 ^ 2) ^ 2
        - 4 * (x1 + x2 - y1 - y2) * (x1 ^ 3 + x2 ^ 3 - y1 ^ 3 - y2 ^ 3) = 0) :
    (2 * (x1 + x2 - y1 - y2) * x1
        = (x1 + x2 - y1 - y2) ^ 2 + (x1 ^ 2 + x2 ^ 2 - y1 ^ 2 - y2 ^ 2))
      ∨ (2 * (x1 + x2 - y1 - y2) * x2
        = (x1 + x2 - y1 - y2) ^ 2 + (x1 ^ 2 + x2 ^ 2 - y1 ^ 2 - y2 ^ 2)) := by
  have hf := defect_factor_x x1 x2 y1 y2
  have hz : 3 * (2 * (x1 + x2 - y1 - y2) * x1 - (x1 + x2 - y1 - y2) ^ 2
        - (x1 ^ 2 + x2 ^ 2 - y1 ^ 2 - y2 ^ 2))
      * (2 * (x1 + x2 - y1 - y2) * x2 - (x1 + x2 - y1 - y2) ^ 2
        - (x1 ^ 2 + x2 ^ 2 - y1 ^ 2 - y2 ^ 2)) = 0 := by
    rw [← hf]
    exact hD
  rcases mul_eq_zero.mp hz with h | h
  · rcases mul_eq_zero.mp h with h3 | hA
    · exact absurd h3 (by norm_num)
    · left
      linarith
  · right
    linarith

/-- For `h ≠ 0` the linear equation has at most one solution. -/
lemma defect_value_unique {h k a b : ℤ} (hh : h ≠ 0)
    (ha : 2 * h * a = h ^ 2 + k) (hb : 2 * h * b = h ^ 2 + k) : a = b := by
  have h0 : 2 * h * (a - b) = 0 := by linarith
  rcases mul_eq_zero.mp h0 with h' | h'
  · rcases mul_eq_zero.mp h' with h2 | h2
    · norm_num at h2
    · exact absurd h2 hh
  · linarith

/-- Equal sum and equal square sum determine an unordered pair. -/
lemma pair_eq_of_sum_sq_eq {x1 x2 y1 y2 : ℤ}
    (h1 : x1 + x2 = y1 + y2) (h2 : x1 ^ 2 + x2 ^ 2 = y1 ^ 2 + y2 ^ 2) :
    (x1 = y1 ∧ x2 = y2) ∨ (x1 = y2 ∧ x2 = y1) := by
  have hP : x1 * x2 = y1 * y2 := by
    have e1 : (x1 + x2) ^ 2 = x1 ^ 2 + 2 * (x1 * x2) + x2 ^ 2 := by ring
    have e2 : (y1 + y2) ^ 2 = y1 ^ 2 + 2 * (y1 * y2) + y2 ^ 2 := by ring
    have e3 : (x1 + x2) ^ 2 = (y1 + y2) ^ 2 := by rw [h1]
    nlinarith [e1, e2, e3, h2]
  have hfac : ∀ t : ℤ, (t - x1) * (t - x2) = (t - y1) * (t - y2) := by
    intro t
    have e1 : (t - x1) * (t - x2) = t ^ 2 - (x1 + x2) * t + x1 * x2 := by ring
    have e2 : (t - y1) * (t - y2) = t ^ 2 - (y1 + y2) * t + y1 * y2 := by ring
    rw [e1, e2, h1, hP]
  have hx1 : x1 = y1 ∨ x1 = y2 := by
    have hz : (x1 - x1) * (x1 - x2) = (x1 - y1) * (x1 - y2) := hfac x1
    rw [show (x1 - x1) * (x1 - x2) = 0 from by ring] at hz
    rcases mul_eq_zero.mp hz.symm with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  rcases hx1 with h | h
  · exact Or.inl ⟨h, by linarith⟩
  · exact Or.inr ⟨h, by linarith⟩

/-- The three power sums determine the monic cubic with those roots (over `ℚ`). -/
lemma triple_powsum_poly {x1 x2 x3 y1 y2 y3 : ℚ}
    (h1 : x1 + x2 + x3 = y1 + y2 + y3)
    (h2 : x1 ^ 2 + x2 ^ 2 + x3 ^ 2 = y1 ^ 2 + y2 ^ 2 + y3 ^ 2)
    (h3 : x1 ^ 3 + x2 ^ 3 + x3 ^ 3 = y1 ^ 3 + y2 ^ 3 + y3 ^ 3) :
    ∀ t : ℚ, (t - x1) * (t - x2) * (t - x3) = (t - y1) * (t - y2) * (t - y3) := by
  have key : ∀ a b c t : ℚ, (t - a) * (t - b) * (t - c)
      = t ^ 3 - (a + b + c) * t ^ 2
        + (((a + b + c) ^ 2 - (a ^ 2 + b ^ 2 + c ^ 2)) / 2) * t
        - (((a + b + c) ^ 3 - 3 * (a + b + c) * (a ^ 2 + b ^ 2 + c ^ 2)
              + 2 * (a ^ 3 + b ^ 3 + c ^ 3)) / 6) := by
    intro a b c t
    ring
  intro t
  rw [key x1 x2 x3 t, key y1 y2 y3 t, h1, h2, h3]

/-- For fixed sum and fixed square sum at most two ordered pairs survive in `A × A`.
This is the counting form of `pair_eq_of_sum_sq_eq`. -/
lemma pair_fibre_le_two (A : Finset ℤ) (S K : ℤ) :
    ((A.product A).filter
        (fun p : ℤ × ℤ => p.1 + p.2 = S ∧ p.1 ^ 2 + p.2 ^ 2 = K)).card ≤ 2 := by
  set P : Finset (ℤ × ℤ) :=
    (A.product A).filter (fun p : ℤ × ℤ => p.1 + p.2 = S ∧ p.1 ^ 2 + p.2 ^ 2 = K) with hP
  rcases P.eq_empty_or_nonempty with hem | ⟨y, hy⟩
  · rw [hem]
    simp
  · have hsub : P ⊆ ({(y.1, y.2), (y.2, y.1)} : Finset (ℤ × ℤ)) := by
      intro z hz
      obtain ⟨-, hzS, hzK⟩ := Finset.mem_filter.mp hz
      obtain ⟨-, hyS, hyK⟩ := Finset.mem_filter.mp hy
      have h1 : z.1 + z.2 = y.1 + y.2 := by linarith
      have h2 : z.1 ^ 2 + z.2 ^ 2 = y.1 ^ 2 + y.2 ^ 2 := by linarith
      rw [Finset.mem_insert, Finset.mem_singleton]
      rcases pair_eq_of_sum_sq_eq h1 h2 with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact Or.inl (Prod.ext e1 e2)
      · exact Or.inr (Prod.ext e1 e2)
    have hle : P.card ≤ ({(y.1, y.2), (y.2, y.1)} : Finset (ℤ × ℤ)).card :=
      Finset.card_le_card hsub
    have hsmall : ({(y.1, y.2), (y.2, y.1)} : Finset (ℤ × ℤ)).card ≤ 2 := by
      refine le_trans (Finset.card_insert_le _ _) ?_
      simp
    omega

/-- Contrapositive form used to feed the task's exclusion hypotheses: two pairs with a
different sum or a different square sum are different unordered pairs. -/
lemma pairs_ne_of_excl {u1 u2 v1 v2 : ℤ}
    (hs : u1 + u2 ≠ v1 + v2) (hq : u1 ^ 2 + u2 ^ 2 ≠ v1 ^ 2 + v2 ^ 2) :
    ¬ (u1 = v1 ∧ u2 = v2) ∧ ¬ (u1 = v2 ∧ u2 = v1) := by
  constructor
  · rintro ⟨e1, e2⟩
    exact hs (by rw [e1, e2])
  · rintro ⟨e1, e2⟩
    exact hq (by rw [e1, e2]; ring)

/-- Double counting: a filtered product is the sum of the fibre sizes. -/
lemma card_product_filter_eq {α : Type*} [DecidableEq α] (s : Finset α) (g : α → ℤ) :
    ((s.product s).filter (fun q : α × α => g q.2 = g q.1)).card
      = ∑ u ∈ s, (s.filter (fun v => g v = g u)).card := by
  rw [Finset.card_filter]
  refine (Finset.sum_product s s
    (fun i : α × α => if g i.2 = g i.1 then (1 : ℕ) else 0)).trans ?_
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.card_filter]

/-- The fourfold exponential sum over `A⁴`; its square modulus is what `E₈` integrates. -/
noncomputable def K4 (A : Finset ℕ) (f : ℕ → ℤ) (θ : ℝ) : ℂ :=
  T (Fintype.piFinset (fun _ : Fin 4 => A)) (fun u : Fin 4 → ℕ => ∑ i, f (u i)) θ

/-- The eighth moment as a collision count (equation (2.2) of discussion #5542). -/
theorem E8_eq_parseval (A : Finset ℕ) (f : ℕ → ℤ) :
    ∫ θ in (0 : ℝ)..1, ‖K4 A f θ‖ ^ 2
      = ((((Fintype.piFinset (fun _ : Fin 4 => A)).product
            (Fintype.piFinset (fun _ : Fin 4 => A))).filter
          (fun p : (Fin 4 → ℕ) × (Fin 4 → ℕ) =>
            (∑ i, f (p.2 i)) = (∑ i, f (p.1 i)))).card : ℝ) := by
  unfold K4
  rw [parseval]
  congr 1
  exact (card_product_filter_eq (Fintype.piFinset (fun _ : Fin 4 => A))
    (fun u : Fin 4 → ℕ => ∑ i, f (u i))).symm

/-- The full collision set of the fourfold sum with index function `u ↦ Σ f (u i)`. -/
noncomputable def collisions (A : Finset ℕ) (f : ℕ → ℤ) :
    Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ)) :=
  ((Fintype.piFinset (fun _ : Fin 4 => A)).product
    (Fintype.piFinset (fun _ : Fin 4 => A))).filter
    (fun p => (∑ i, f (p.2 i)) = (∑ i, f (p.1 i)))

/-- `E₈` as the cardinality of the collision set. -/
theorem E8_eq_collisions (A : Finset ℕ) (f : ℕ → ℤ) :
    ∫ θ in (0 : ℝ)..1, ‖K4 A f θ‖ ^ 2 = ((collisions A f).card : ℝ) := by
  rw [E8_eq_parseval]
  simp only [collisions]

/-- **Bridge.** Any sub-family of the collision set - in particular the one cut out by
the extra exclusion hypotheses of the task - is bounded by the eighth moment. -/
theorem card_le_moment (A : Finset ℕ) (f : ℕ → ℤ)
    (S : Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ))) (hS : S ⊆ collisions A f) :
    (S.card : ℝ) ≤ ∫ θ in (0 : ℝ)..1, ‖K4 A f θ‖ ^ 2 := by
  have h := Finset.card_le_card hS
  rw [E8_eq_collisions]
  exact_mod_cast h

/-- The family cut out by the task's two structural conditions (equal value, eight
distinct entries) sits inside the collision set, in the exact `piFinset` shape of the
frozen statement. -/
lemma taskFamily_subset_collisions (A : Finset ℕ) (g : ℕ → ℤ) :
    (((Fintype.piFinset (fun _ : Fin 4 => A)).product
        (Fintype.piFinset (fun _ : Fin 4 => A))).filter
        (fun p : (Fin 4 → ℕ) × (Fin 4 → ℕ) =>
          (∑ i, g (p.1 i)) = (∑ i, g (p.2 i))
            ∧ (∀ a : Fin 4 × Fin 4, p.1 a.1 ≠ p.2 a.2)))
      ⊆ collisions A g := by
  intro p hp
  obtain ⟨hmem, he, -⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨hmem, he.symm⟩

/-- Consequently the task-shaped family is bounded by the eighth moment. -/
theorem taskFamily_card_le_moment (A : Finset ℕ) (g : ℕ → ℤ) :
    ((((Fintype.piFinset (fun _ : Fin 4 => A)).product
        (Fintype.piFinset (fun _ : Fin 4 => A))).filter
        (fun p : (Fin 4 → ℕ) × (Fin 4 → ℕ) =>
          (∑ i, g (p.1 i)) = (∑ i, g (p.2 i))
            ∧ (∀ a : Fin 4 × Fin 4, p.1 a.1 ≠ p.2 a.2))).card : ℝ)
      ≤ ∫ θ in (0 : ℝ)..1, ‖K4 A g θ‖ ^ 2 :=
  card_le_moment A g _ (taskFamily_subset_collisions A g)



/-- Difference of a cubic factorises through `x - y`. -/
lemma cubic_difference (a3 a2 a1 a0 x y : ℤ) :
    (a3 * x ^ 3 + a2 * x ^ 2 + a1 * x + a0) - (a3 * y ^ 3 + a2 * y ^ 2 + a1 * y + a0)
      = (x - y) * (a3 * (x ^ 2 + x * y + y ^ 2) + a2 * (x + y) + a1) := by
  ring

/-- A nondegenerate quadratic has at most two integer roots. -/
lemma quad_roots_card_le_two {a b c : ℤ} (ha : a ≠ 0) (S : Finset ℤ)
    (hS : ∀ y ∈ S, a * y ^ 2 + b * y + c = 0) : S.card ≤ 2 := by
  rcases Nat.lt_or_ge S.card 2 with hlt | hge
  · omega
  · obtain ⟨y0, hy0, y1, hy1, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    have hsub : S ⊆ ({y0, y1} : Finset ℤ) := by
      intro y hy
      have ey := hS y hy
      have e0 := hS y0 hy0
      have e1 := hS y1 hy1
      have fy1 : a * (y1 + y0) + b = 0 := by
        have hprod : (y1 - y0) * (a * (y1 + y0) + b) = 0 := by
          linear_combination e1 - e0
        rcases mul_eq_zero.mp hprod with h | h
        · exact absurd (by linarith) hne
        · exact h
      have fy0 : (y - y0) * (a * (y + y0) + b) = 0 := by
        linear_combination ey - e0
      rw [Finset.mem_insert, Finset.mem_singleton]
      rcases mul_eq_zero.mp fy0 with h | h
      · left
        linarith
      · right
        have : a * (y - y1) = 0 := by linarith
        rcases mul_eq_zero.mp this with hh | hh
        · exact absurd hh ha
        · linarith
    calc S.card ≤ ({y0, y1} : Finset ℤ).card := Finset.card_le_card hsub
      _ ≤ 2 := Finset.card_le_two

/-- The integer divisors of a positive `n`, up to sign, fit in a set of size `2 τ(n)`. -/
lemma int_dvd_le (n : ℕ) (hn : 0 < n) :
    ∃ S : Finset ℤ, S.card ≤ 2 * n.divisors.card ∧ ∀ u : ℤ, u ∣ (n : ℤ) → u ∈ S := by
  refine ⟨(n.divisors.image (fun d : ℕ => (d : ℤ))) ∪ (n.divisors.image (fun d : ℕ => -((d : ℤ)))),
    ?_, ?_⟩
  · have h1 : ((n.divisors.image (fun d : ℕ => (d : ℤ)))
        ∪ (n.divisors.image (fun d : ℕ => -((d : ℤ))))).card
        ≤ (n.divisors.image (fun d : ℕ => (d : ℤ))).card
          + (n.divisors.image (fun d : ℕ => -((d : ℤ)))).card := Finset.card_union_le _ _
    have h2 : (n.divisors.image (fun d : ℕ => (d : ℤ))).card ≤ n.divisors.card := Finset.card_image_le
    have h3 : (n.divisors.image (fun d : ℕ => -((d : ℤ)))).card ≤ n.divisors.card :=
      Finset.card_image_le
    omega
  · intro u hu
    have hu0 : u ≠ 0 := by
      intro h0
      rw [h0] at hu
      simp only [Int.zero_dvd] at hu
      omega
    have hnat : Int.natAbs u ∣ n := by
      have h := Int.natAbs_dvd_natAbs.mpr hu
      simpa using h
    have hmem : Int.natAbs u ∈ n.divisors := Nat.mem_divisors.mpr ⟨hnat, by omega⟩
    rcases Int.natAbs_eq u with h | h
    · rw [Finset.mem_union]
      left
      exact Finset.mem_image.mpr ⟨Int.natAbs u, hmem, by rw [← h]⟩
    · rw [Finset.mem_union]
      right
      exact Finset.mem_image.mpr ⟨Int.natAbs u, hmem, by rw [← h]⟩

/-- **Difference count.** For a cubic with `a₃ ≠ 0`, the number of pairs in `A × A` whose
values differ by a fixed nonzero `h` is at most `4 τ(|h|)`. -/
theorem diff_count_le (a3 a2 a1 a0 : ℤ) (ha3 : a3 ≠ 0) (A : Finset ℤ) (h : ℤ) (hh : h ≠ 0) :
    ((A.product A).filter (fun p : ℤ × ℤ =>
        (a3 * p.1 ^ 3 + a2 * p.1 ^ 2 + a1 * p.1 + a0)
          - (a3 * p.2 ^ 3 + a2 * p.2 ^ 2 + a1 * p.2 + a0) = h)).card
      ≤ 4 * h.natAbs.divisors.card := by
  have hpos : 0 < h.natAbs := Int.natAbs_pos.mpr hh
  obtain ⟨S, hScard, hSmem⟩ := int_dvd_le h.natAbs hpos
  set P : Finset (ℤ × ℤ) := (A.product A).filter (fun p : ℤ × ℤ =>
      (a3 * p.1 ^ 3 + a2 * p.1 ^ 2 + a1 * p.1 + a0)
        - (a3 * p.2 ^ 3 + a2 * p.2 ^ 2 + a1 * p.2 + a0) = h) with hP
  have hmaps : ∀ p ∈ P, p.1 - p.2 ∈ S := by
    intro p hp
    obtain ⟨-, hpeq⟩ := Finset.mem_filter.mp hp
    have hfac := cubic_difference a3 a2 a1 a0 p.1 p.2
    have hdvd : p.1 - p.2 ∣ h :=
      ⟨a3 * (p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2) + a2 * (p.1 + p.2) + a1, by
        rw [← hpeq]
        exact hfac⟩
    have hdvd2 : p.1 - p.2 ∣ ((h.natAbs : ℕ) : ℤ) := by
      have hcases : h = ((h.natAbs : ℕ) : ℤ) ∨ h = -((h.natAbs : ℕ) : ℤ) := by
        rcases Int.natAbs_eq h with h1 | h1
        · exact Or.inl h1
        · exact Or.inr h1
      rcases hcases with h1 | h1
      · rw [h1] at hdvd
        exact hdvd
      · rw [h1] at hdvd
        exact dvd_neg.mp hdvd
    exact hSmem _ hdvd2
  have hfib : ∀ b ∈ S, (P.filter (fun p : ℤ × ℤ => p.1 - p.2 = b)).card ≤ 2 := by
    intro b hbS
    set F : Finset (ℤ × ℤ) := P.filter (fun p : ℤ × ℤ => p.1 - p.2 = b) with hF
    by_cases hb0 : b = 0
    · have hsub : F ⊆ (∅ : Finset (ℤ × ℤ)) := by
        intro p hp
        obtain ⟨hpP, hpd⟩ := Finset.mem_filter.mp hp
        obtain ⟨-, hpeq⟩ := Finset.mem_filter.mp hpP
        rw [hb0] at hpd
        have hzero : p.1 - p.2 = 0 := hpd
        have hpp : p.1 = p.2 := by linarith
        rw [hpp] at hpeq
        simp at hpeq
        omega
      have hle := Finset.card_le_card hsub
      simp only [Finset.card_empty] at hle
      exact le_trans hle (by norm_num)
    · set Y : Finset ℤ := F.image (fun p : ℤ × ℤ => p.2) with hY
      have hYroots : ∀ y ∈ Y, (3 * a3 * b) * y ^ 2 + (b * (3 * a3 * b + 2 * a2)) * y
          + (b * (a3 * b ^ 2 + a2 * b + a1) - h) = 0 := by
        intro y hy
        obtain ⟨p, hpF, hp2⟩ := Finset.mem_image.mp hy
        obtain ⟨hpP, hpd⟩ := Finset.mem_filter.mp hpF
        obtain ⟨-, hpeq⟩ := Finset.mem_filter.mp hpP
        have hfac := cubic_difference a3 a2 a1 a0 p.1 p.2
        have hkey0 : (p.1 - p.2)
            * (a3 * (p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2) + a2 * (p.1 + p.2) + a1) = h :=
          hfac.symm.trans hpeq
        rw [hpd] at hkey0
        rw [hp2] at hkey0
        have hx : p.1 = y + b := by linarith
        rw [hx] at hkey0
        linear_combination hkey0
      have hYcard : Y.card ≤ 2 :=
        quad_roots_card_le_two (a := 3 * a3 * b) (b := b * (3 * a3 * b + 2 * a2))
          (c := b * (a3 * b ^ 2 + a2 * b + a1) - h)
          (mul_ne_zero (mul_ne_zero (by norm_num) ha3) hb0) Y hYroots
      have hFcard : F.card ≤ Y.card := by
        refine Finset.card_le_card_of_injOn (fun p : ℤ × ℤ => p.2) ?_ ?_
        · intro p hp
          exact Finset.mem_image.mpr ⟨p, hp, rfl⟩
        · intro p hp q hq hpq
          obtain ⟨-, hpdb⟩ := Finset.mem_filter.mp hp
          obtain ⟨-, hqdb⟩ := Finset.mem_filter.mp hq
          have hpq' : p.2 = q.2 := by simpa using hpq
          have h3 : p.1 = q.1 := by linarith
          exact Prod.ext h3 hpq'
      omega
  have hmain := Finset.card_le_mul_card_image_of_maps_to (f := fun p : ℤ × ℤ => p.1 - p.2)
    (s := P) (t := S) hmaps 2 hfib
  omega

/-- **Fourth-moment reduction.** If every difference fibre has at most `n` elements, then
the number of quadruples with `F a + F b = F c + F d` is at most `n * |A|²`. -/
theorem fourth_count_le (F : ℤ → ℤ) (A : Finset ℤ) (n : ℕ)
    (hn : ∀ h : ℤ, ((A.product A).filter (fun p : ℤ × ℤ => F p.1 - F p.2 = h)).card ≤ n) :
    ((((A.product A).product (A.product A)).filter
      (fun q : (ℤ × ℤ) × (ℤ × ℤ) => F q.1.1 + F q.2.1 = F q.1.2 + F q.2.2))).card
      ≤ n * A.card ^ 2 := by
  set Q : Finset ((ℤ × ℤ) × (ℤ × ℤ)) := ((A.product A).product (A.product A)).filter
    (fun q : (ℤ × ℤ) × (ℤ × ℤ) => F q.1.1 + F q.2.1 = F q.1.2 + F q.2.2) with hQ
  have hmaps : ∀ q ∈ Q, q.1 ∈ A.product A := by
    intro q hq
    have := (Finset.mem_filter.mp hq).1
    exact (Finset.mem_product.mp this).1
  have hfib : ∀ b ∈ A.product A, (Q.filter (fun q : (ℤ × ℤ) × (ℤ × ℤ) => q.1 = b)).card ≤ n := by
    intro b hb
    have hsub : Q.filter (fun q : (ℤ × ℤ) × (ℤ × ℤ) => q.1 = b)
        ⊆ (A.product A).image (fun r : ℤ × ℤ => (b, r)) ∧
        ∀ q ∈ Q.filter (fun q : (ℤ × ℤ) × (ℤ × ℤ) => q.1 = b),
          F q.2.1 - F q.2.2 = F b.2 - F b.1 := by
      constructor
      · intro q hq
        obtain ⟨hqQ, hqb⟩ := Finset.mem_filter.mp hq
        obtain ⟨-, hsum⟩ := Finset.mem_filter.mp hqQ
        have hq2 : q.2 ∈ A.product A := by
          have h := (Finset.mem_filter.mp hqQ).1
          exact (Finset.mem_product.mp h).2
        exact Finset.mem_image.mpr ⟨q.2, hq2, by rw [← hqb]⟩
      · intro q hq
        obtain ⟨hqQ, hqb⟩ := Finset.mem_filter.mp hq
        obtain ⟨-, hsum⟩ := Finset.mem_filter.mp hqQ
        rw [hqb] at hsum
        linarith
    -- injectivity of `q ↦ q.2` on the fibre, then compare with the difference fibre at `b`
    have hinj : ∀ q ∈ Q.filter (fun q : (ℤ × ℤ) × (ℤ × ℤ) => q.1 = b),
        ∀ r ∈ Q.filter (fun q : (ℤ × ℤ) × (ℤ × ℤ) => q.1 = b), q.2 = r.2 → q = r := by
      intro q hq r hr hqr
      obtain ⟨-, hqb⟩ := Finset.mem_filter.mp hq
      obtain ⟨-, hrb⟩ := Finset.mem_filter.mp hr
      have h1 : q.1 = r.1 := by rw [hqb, hrb]
      exact Prod.ext h1 hqr
    have hcard_eq : (Q.filter (fun q : (ℤ × ℤ) × (ℤ × ℤ) => q.1 = b)).card
        = ((Q.filter (fun q : (ℤ × ℤ) × (ℤ × ℤ) => q.1 = b)).image
            (fun q : (ℤ × ℤ) × (ℤ × ℤ) => q.2)).card := by
      rw [Finset.card_image_of_injOn]
      intro q hq r hr hqr
      exact hinj q hq r hr hqr
    have hsub2 : ((Q.filter (fun q : (ℤ × ℤ) × (ℤ × ℤ) => q.1 = b)).image
          (fun q : (ℤ × ℤ) × (ℤ × ℤ) => q.2))
        ⊆ (A.product A).filter (fun p : ℤ × ℤ => F p.1 - F p.2 = F b.2 - F b.1) := by
      intro r hr
      obtain ⟨q, hq, hqr⟩ := Finset.mem_image.mp hr
      obtain ⟨hqQ, hqb⟩ := Finset.mem_filter.mp hq
      obtain ⟨-, hsum⟩ := Finset.mem_filter.mp hqQ
      have hq2 : q.2 ∈ A.product A := by
        have h := (Finset.mem_filter.mp hqQ).1
        exact (Finset.mem_product.mp h).2
      rw [← hqr]
      refine Finset.mem_filter.mpr ⟨hq2, ?_⟩
      rw [hqb] at hsum
      linarith
    calc (Q.filter (fun q : (ℤ × ℤ) × (ℤ × ℤ) => q.1 = b)).card
        = ((Q.filter (fun q : (ℤ × ℤ) × (ℤ × ℤ) => q.1 = b)).image
            (fun q : (ℤ × ℤ) × (ℤ × ℤ) => q.2)).card := hcard_eq
      _ ≤ ((A.product A).filter (fun p : ℤ × ℤ => F p.1 - F p.2 = F b.2 - F b.1)).card :=
          Finset.card_le_card hsub2
      _ ≤ n := hn _
  have hmain := Finset.card_le_mul_card_image_of_maps_to (f := fun q : (ℤ × ℤ) × (ℤ × ℤ) => q.1)
    (s := Q) (t := A.product A) hmaps n hfib
  have himg : (Q.image (fun q : (ℤ × ℤ) × (ℤ × ℤ) => q.1)).card ≤ (A.product A).card :=
    Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)
  have hprod : (A.product A).card = A.card ^ 2 := by
    simp [Finset.card_product, pow_two]
  have hprod' : (A.product A).card = A.card ^ 2 := hprod
  calc Q.card ≤ n * (A.product A).card := hmain
    _ = n * A.card ^ 2 := by rw [hprod']

/-- **Diagonal fibre.** For a cubic with `a₃ ≠ 0`, the pairs with equal values number at
most `3 |A|`: each `x` pairs with `y = x` plus at most the two roots of one quadratic. -/
theorem zero_fibre_le_three (a3 a2 a1 : ℤ) (ha3 : a3 ≠ 0) (A : Finset ℤ) :
    ((A.product A).filter (fun p : ℤ × ℤ =>
        (a3 * p.1 ^ 3 + a2 * p.1 ^ 2 + a1 * p.1)
          - (a3 * p.2 ^ 3 + a2 * p.2 ^ 2 + a1 * p.2) = 0)).card ≤ 3 * A.card := by
  set Q : Finset (ℤ × ℤ) := (A.product A).filter (fun p : ℤ × ℤ =>
      (a3 * p.1 ^ 3 + a2 * p.1 ^ 2 + a1 * p.1)
        - (a3 * p.2 ^ 3 + a2 * p.2 ^ 2 + a1 * p.2) = 0) with hQ
  set Qq : Finset (ℤ × ℤ) := Q.filter (fun p : ℤ × ℤ =>
      a3 * (p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2) + a2 * (p.1 * 1 + p.2) + a1 = 0) with hQq
  have hsplit : Q ⊆ (A.image (fun x : ℤ => (x, x))) ∪ Qq := by
    intro p hp
    obtain ⟨hpmem, hpeq⟩ := Finset.mem_filter.mp hp
    have hfac := cubic_difference a3 a2 a1 0 p.1 p.2
    have hprod : (p.1 - p.2)
        * (a3 * (p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2) + a2 * (p.1 + p.2) + a1) = 0 := by
      rw [← hfac]
      simpa using hpeq
    rw [Finset.mem_union]
    rcases mul_eq_zero.mp hprod with h | h
    · left
      refine Finset.mem_image.mpr ⟨p.1, (Finset.mem_product.mp hpmem).1, ?_⟩
      exact Prod.ext rfl (by linarith)
    · right
      refine Finset.mem_filter.mpr ⟨hp, ?_⟩
      linear_combination h
  have hmaps : ∀ p ∈ Qq, p.1 ∈ A := by
    intro p hp
    have hpQ : p ∈ Q := (Finset.mem_filter.mp hp).1
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hpQ).1).1
  have hfib : ∀ x ∈ A, (Qq.filter (fun p : ℤ × ℤ => p.1 = x)).card ≤ 2 := by
    intro x hx
    set F : Finset (ℤ × ℤ) := Qq.filter (fun p : ℤ × ℤ => p.1 = x) with hF
    set Y : Finset ℤ := F.image (fun p : ℤ × ℤ => p.2) with hY
    have hYroots : ∀ y ∈ Y,
        a3 * y ^ 2 + (a3 * x + a2) * y + (a3 * x ^ 2 + a2 * x + a1) = 0 := by
      intro y hy
      obtain ⟨p, hpF, hpy⟩ := Finset.mem_image.mp hy
      obtain ⟨hpQq, hpx⟩ := Finset.mem_filter.mp hpF
      obtain ⟨-, hpq⟩ := Finset.mem_filter.mp hpQq
      have hp2 : p.2 = y := hpy
      rw [hpx, hp2] at hpq
      linear_combination hpq
    have hYcard : Y.card ≤ 2 := quad_roots_card_le_two ha3 Y hYroots
    have hFY : F.card ≤ Y.card := by
      refine Finset.card_le_card_of_injOn (fun p : ℤ × ℤ => p.2) ?_ ?_
      · intro p hp
        exact Finset.mem_image.mpr ⟨p, hp, rfl⟩
      · intro p hp q hq hpq
        obtain ⟨-, hpx⟩ := Finset.mem_filter.mp hp
        obtain ⟨-, hqx⟩ := Finset.mem_filter.mp hq
        have h1 : p.1 = q.1 := by rw [hpx, hqx]
        have h2 : p.2 = q.2 := by simpa using hpq
        exact Prod.ext h1 h2
    exact le_trans hFY hYcard
  have hQq : Qq.card ≤ 2 * A.card :=
    Finset.card_le_mul_card_image_of_maps_to (f := fun p : ℤ × ℤ => p.1)
      (s := Qq) (t := A) hmaps 2 hfib
  have hdiag : (A.image (fun x : ℤ => (x, x))).card ≤ A.card := Finset.card_image_le
  calc Q.card ≤ ((A.image (fun x : ℤ => (x, x))) ∪ Qq).card := Finset.card_le_card hsplit
    _ ≤ (A.image (fun x : ℤ => (x, x))).card + Qq.card := Finset.card_union_le _ _
    _ ≤ A.card + 2 * A.card := Nat.add_le_add hdiag hQq
    _ = 3 * A.card := by ring

/-- **Fourth moment, combinatorial closure.** Off-diagonal fibres bounded by `n₁` and the
diagonal fibre bounded by `3 |A|` together give `(9 + n₁) |A|²` quadruples. -/
theorem fourth_count_split (F : ℤ → ℤ) (A : Finset ℤ) (n1 : ℕ)
    (hfib : ∀ h : ℤ, h ≠ 0 → ((A.product A).filter (fun p : ℤ × ℤ => F p.1 - F p.2 = h)).card ≤ n1)
    (hzero : ((A.product A).filter (fun p : ℤ × ℤ => F p.1 - F p.2 = 0)).card ≤ 3 * A.card) :
    ((((A.product A).product (A.product A)).filter
      (fun q : (ℤ × ℤ) × (ℤ × ℤ) => F q.1.1 + F q.2.1 = F q.1.2 + F q.2.2))).card
      ≤ (9 + n1) * A.card ^ 2 := by
  set Q : Finset ((ℤ × ℤ) × (ℤ × ℤ)) := ((A.product A).product (A.product A)).filter
    (fun q : (ℤ × ℤ) × (ℤ × ℤ) => F q.1.1 + F q.2.1 = F q.1.2 + F q.2.2) with hQ
  set SA : Finset (ℤ × ℤ) := (A.product A).filter (fun p : ℤ × ℤ => F p.1 - F p.2 = 0) with hSA
  set Q0 : Finset ((ℤ × ℤ) × (ℤ × ℤ)) := Q.filter
    (fun q : (ℤ × ℤ) × (ℤ × ℤ) => F q.1.1 - F q.1.2 = 0) with hQ0
  set Qn : Finset ((ℤ × ℤ) × (ℤ × ℤ)) := Q.filter
    (fun q : (ℤ × ℤ) × (ℤ × ℤ) => ¬ (F q.1.1 - F q.1.2 = 0)) with hQn
  have hcover : Q.card ≤ Q0.card + Qn.card := by
    have : Q = Q0 ∪ Qn := by
      ext q
      simp only [hQ0, hQn, Finset.mem_union, Finset.mem_filter]
      tauto
    rw [this]
    exact Finset.card_union_le _ _
  -- diagonal part
  have hQ0le : Q0.card ≤ (3 * A.card) ^ 2 := by
    have hsub : Q0 ⊆ SA.product SA := by
      intro q hq
      obtain ⟨hqQ, hq0⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqmem, hqsum⟩ := Finset.mem_filter.mp hqQ
      have h1 : q.1 ∈ A.product A := (Finset.mem_product.mp hqmem).1
      have h2 : q.2 ∈ A.product A := (Finset.mem_product.mp hqmem).2
      refine Finset.mem_product.mpr ⟨?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨h1, hq0⟩
      · refine Finset.mem_filter.mpr ⟨h2, ?_⟩
        linarith
    calc Q0.card ≤ (SA.product SA).card := Finset.card_le_card hsub
      _ = SA.card * SA.card := Finset.card_product SA SA
      _ ≤ (3 * A.card) * (3 * A.card) := Nat.mul_le_mul hzero hzero
      _ = (3 * A.card) ^ 2 := by ring
  -- off-diagonal part
  have hQnle : Qn.card ≤ n1 * A.card ^ 2 := by
    have hmaps : ∀ q ∈ Qn, q.1 ∈ A.product A := by
      intro q hq
      have hqQ : q ∈ Q := (Finset.mem_filter.mp hq).1
      exact (Finset.mem_product.mp (Finset.mem_filter.mp hqQ).1).1
    have hfib' : ∀ b ∈ A.product A, (Qn.filter (fun q : (ℤ × ℤ) × (ℤ × ℤ) => q.1 = b)).card
        ≤ n1 := by
      intro b hb
      have hsub : (Qn.filter (fun q : (ℤ × ℤ) × (ℤ × ℤ) => q.1 = b)).image
          (fun q : (ℤ × ℤ) × (ℤ × ℤ) => q.2)
          ⊆ (A.product A).filter (fun p : ℤ × ℤ => F p.1 - F p.2 = F b.2 - F b.1) := by
        intro r hr
        obtain ⟨q, hq, hqr⟩ := Finset.mem_image.mp hr
        obtain ⟨hqQ, hqb⟩ := Finset.mem_filter.mp hq
        obtain ⟨hqQ0, hqne⟩ := Finset.mem_filter.mp hqQ
        obtain ⟨hqmem, hqsum⟩ := Finset.mem_filter.mp hqQ0
        have hq2 : q.2 ∈ A.product A := (Finset.mem_product.mp hqmem).2
        have hne : F b.2 - F b.1 ≠ 0 := by
          rw [hqb] at hqne
          intro h0
          exact hqne (by linarith)
        rw [← hqr]
        refine Finset.mem_filter.mpr ⟨hq2, ?_⟩
        rw [hqb] at hqsum
        linarith
      have hinj : ∀ q ∈ Qn.filter (fun q : (ℤ × ℤ) × (ℤ × ℤ) => q.1 = b),
          ∀ r ∈ Qn.filter (fun q : (ℤ × ℤ) × (ℤ × ℤ) => q.1 = b),
          (fun q : (ℤ × ℤ) × (ℤ × ℤ) => q.2) q = (fun q : (ℤ × ℤ) × (ℤ × ℤ) => q.2) r → q = r := by
        intro q hq r hr hqr
        obtain ⟨-, hqb⟩ := Finset.mem_filter.mp hq
        obtain ⟨-, hrb⟩ := Finset.mem_filter.mp hr
        have h1 : q.1 = r.1 := by rw [hqb, hrb]
        exact Prod.ext h1 hqr
      have hcard_eq : (Qn.filter (fun q : (ℤ × ℤ) × (ℤ × ℤ) => q.1 = b)).card
          = ((Qn.filter (fun q : (ℤ × ℤ) × (ℤ × ℤ) => q.1 = b)).image
              (fun q : (ℤ × ℤ) × (ℤ × ℤ) => q.2)).card := by
        rw [Finset.card_image_of_injOn hinj]
      rcases eq_or_ne (F b.2 - F b.1) 0 with hbz | hbne
      · have hsub0 : (Qn.filter (fun q : (ℤ × ℤ) × (ℤ × ℤ) => q.1 = b))
            ⊆ (∅ : Finset ((ℤ × ℤ) × (ℤ × ℤ))) := by
          intro q hq
          obtain ⟨hqQ, hqb⟩ := Finset.mem_filter.mp hq
          obtain ⟨hqQ0, hqne⟩ := Finset.mem_filter.mp hqQ
          obtain ⟨-, hqsum⟩ := Finset.mem_filter.mp hqQ0
          rw [hqb] at hqsum hqne
          exact absurd (by linarith : F b.1 - F b.2 = 0) hqne
        have hle0 := Finset.card_le_card hsub0
        simp only [Finset.card_empty] at hle0
        omega
      · calc (Qn.filter (fun q : (ℤ × ℤ) × (ℤ × ℤ) => q.1 = b)).card
            = ((Qn.filter (fun q : (ℤ × ℤ) × (ℤ × ℤ) => q.1 = b)).image
                (fun q : (ℤ × ℤ) × (ℤ × ℤ) => q.2)).card := hcard_eq
          _ ≤ ((A.product A).filter (fun p : ℤ × ℤ => F p.1 - F p.2 = F b.2 - F b.1)).card :=
              Finset.card_le_card hsub
          _ ≤ n1 := hfib _ hbne
    have hmain := Finset.card_le_mul_card_image_of_maps_to
      (f := fun q : (ℤ × ℤ) × (ℤ × ℤ) => q.1) (s := Qn) (t := A.product A) hmaps n1 hfib'
    calc Qn.card ≤ n1 * (A.product A).card := hmain
      _ = n1 * A.card ^ 2 := by
        rw [show (A.product A).card = A.card * A.card from Finset.card_product A A]
        ring
  calc Q.card ≤ Q0.card + Qn.card := hcover
    _ ≤ (3 * A.card) ^ 2 + n1 * A.card ^ 2 := Nat.add_le_add hQ0le hQnle
    _ = (9 + n1) * A.card ^ 2 := by ring

/-- **Value bound.** A cubic evaluated at `|x| ≤ M` is at most `S · M³`. -/
lemma cubval_le (a3 a2 a1 : ℤ) (M : ℕ) (hM : 1 ≤ M) (x : ℤ) (hx : |(x : ℝ)| ≤ (M : ℝ)) :
    |(a3 : ℝ) * (x : ℝ) ^ 3 + (a2 : ℝ) * (x : ℝ) ^ 2 + (a1 : ℝ) * (x : ℝ)|
      ≤ (|(a3 : ℝ)| + |(a2 : ℝ)| + |(a1 : ℝ)|) * (M : ℝ) ^ 3 := by
  have hx0 : (0 : ℝ) ≤ |(x : ℝ)| := abs_nonneg _
  have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have h2 : |(x : ℝ)| ^ 2 ≤ (M : ℝ) ^ 2 := by nlinarith
  have h3 : |(x : ℝ)| ^ 3 ≤ (M : ℝ) ^ 3 := by nlinarith
  have e1 : |(a3 : ℝ) * (x : ℝ) ^ 3| = |(a3 : ℝ)| * |(x : ℝ)| ^ 3 := by
    rw [abs_mul, abs_pow]
  have e2 : |(a2 : ℝ) * (x : ℝ) ^ 2| = |(a2 : ℝ)| * |(x : ℝ)| ^ 2 := by
    rw [abs_mul, abs_pow]
  have e3 : |(a1 : ℝ) * (x : ℝ)| = |(a1 : ℝ)| * |(x : ℝ)| := abs_mul _ _
  have hsum : |(a3 : ℝ) * (x : ℝ) ^ 3 + (a2 : ℝ) * (x : ℝ) ^ 2 + (a1 : ℝ) * (x : ℝ)|
      ≤ |(a3 : ℝ) * (x : ℝ) ^ 3| + |(a2 : ℝ) * (x : ℝ) ^ 2| + |(a1 : ℝ) * (x : ℝ)| := by
    have ht1 := abs_add_le ((a3 : ℝ) * (x : ℝ) ^ 3 + (a2 : ℝ) * (x : ℝ) ^ 2)
      ((a1 : ℝ) * (x : ℝ))
    have ht2 := abs_add_le ((a3 : ℝ) * (x : ℝ) ^ 3) ((a2 : ℝ) * (x : ℝ) ^ 2)
    linarith
  have hb1 : |(a1 : ℝ)| * |(x : ℝ)| ≤ |(a1 : ℝ)| * (M : ℝ) :=
    mul_le_mul_of_nonneg_left hx (abs_nonneg _)
  have hb2 : |(a2 : ℝ)| * |(x : ℝ)| ^ 2 ≤ |(a2 : ℝ)| * (M : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
  have hb3 : |(a3 : ℝ)| * |(x : ℝ)| ^ 3 ≤ |(a3 : ℝ)| * (M : ℝ) ^ 3 :=
    mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
  have hM2 : (M : ℝ) ^ 2 ≤ (M : ℝ) ^ 3 := by nlinarith
  have hM3 : (M : ℝ) ≤ (M : ℝ) ^ 3 := by nlinarith
  calc |(a3 : ℝ) * (x : ℝ) ^ 3 + (a2 : ℝ) * (x : ℝ) ^ 2 + (a1 : ℝ) * (x : ℝ)|
      ≤ |(a3 : ℝ) * (x : ℝ) ^ 3| + |(a2 : ℝ) * (x : ℝ) ^ 2| + |(a1 : ℝ) * (x : ℝ)| := hsum
    _ = |(a3 : ℝ)| * |(x : ℝ)| ^ 3 + |(a2 : ℝ)| * |(x : ℝ)| ^ 2 + |(a1 : ℝ)| * |(x : ℝ)| := by
        rw [e1, e2, e3]
    _ ≤ |(a3 : ℝ)| * (M : ℝ) ^ 3 + |(a2 : ℝ)| * (M : ℝ) ^ 3 + |(a1 : ℝ)| * (M : ℝ) ^ 3 := by
        have h1' : |(a1 : ℝ)| * (M : ℝ) ≤ |(a1 : ℝ)| * (M : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_left hM3 (abs_nonneg _)
        have h2' : |(a2 : ℝ)| * (M : ℝ) ^ 2 ≤ |(a2 : ℝ)| * (M : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_left hM2 (abs_nonneg _)
        linarith [hb1, hb2, hb3, h1', h2']
    _ = (|(a3 : ℝ)| + |(a2 : ℝ)| + |(a1 : ℝ)|) * (M : ℝ) ^ 3 := by ring

/-- `((h.natAbs : ℕ) : ℝ) = |(h : ℝ)|`. -/
lemma natAbs_cast_real (h : ℤ) : ((h.natAbs : ℕ) : ℝ) = |(h : ℝ)| := by
  simp

/-- The fourth-moment configuration set: `F a + F b = F c + F d` for
`F x = a₃x³ + a₂x² + a₁x`. -/
noncomputable def quadSet (a3 a2 a1 : ℤ) (A : Finset ℤ) : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
  ((A.product A).product (A.product A)).filter
    (fun q : (ℤ × ℤ) × (ℤ × ℤ) =>
      (a3 * q.1.1 ^ 3 + a2 * q.1.1 ^ 2 + a1 * q.1.1)
        + (a3 * q.2.1 ^ 3 + a2 * q.2.1 ^ 2 + a1 * q.2.1)
      = (a3 * q.1.2 ^ 3 + a2 * q.1.2 ^ 2 + a1 * q.1.2)
        + (a3 * q.2.2 ^ 3 + a2 * q.2.2 ^ 2 + a1 * q.2.2))

/-- **Fourth moment for cubics.** `E₄ ≪ M^ε |A|²`. -/
theorem fourth_moment_le (a3 a2 a1 : ℤ) (ha3 : a3 ≠ 0) (A : Finset ℤ) (M : ℕ)
    (hM : 1 ≤ M) (hA : ∀ a ∈ A, |(a : ℝ)| ≤ (M : ℝ)) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ((quadSet a3 a2 a1 A).card : ℝ) ≤ C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 2 := by
  set F : ℤ → ℤ := fun x => a3 * x ^ 3 + a2 * x ^ 2 + a1 * x with hF
  set Sn : ℕ := a3.natAbs + a2.natAbs + a1.natAbs with hSn
  set Sm : ℝ := (Sn : ℝ) with hSm
  have hSmeq : Sm = |(a3 : ℝ)| + |(a2 : ℝ)| + |(a1 : ℝ)| := by
    rw [hSm, hSn]
    push_cast
    rw [← natAbs_cast_real a3, ← natAbs_cast_real a2, ← natAbs_cast_real a1]
    try ring
  set Hn : ℕ := 2 * Sn * M ^ 3 + 1 with hHn
  set δ : ℝ := ε / 3 with hδdef
  have hδ : 0 < δ := by
    rw [hδdef]; positivity
  have hδε : 3 * δ = ε := by
    rw [hδdef]; ring
  obtain ⟨Cτ, hCτpos, hCτ⟩ := DivisorBound.tau_le_rpow δ hδ
  set n1 : ℕ := Nat.ceil (4 * Cτ * (Hn : ℝ) ^ δ) with hn1
  have hval : ∀ x ∈ A, ∀ y ∈ A, abs ((F x : ℝ) - (F y : ℝ)) ≤ 2 * Sm * (M : ℝ) ^ 3 := by
    intro x hx y hy
    have h1 : |(a3 : ℝ) * (x : ℝ) ^ 3 + (a2 : ℝ) * (x : ℝ) ^ 2 + (a1 : ℝ) * (x : ℝ)|
        ≤ Sm * (M : ℝ) ^ 3 := by
      rw [hSmeq]
      exact cubval_le a3 a2 a1 M hM x (hA x hx)
    have h2 : |(a3 : ℝ) * (y : ℝ) ^ 3 + (a2 : ℝ) * (y : ℝ) ^ 2 + (a1 : ℝ) * (y : ℝ)|
        ≤ Sm * (M : ℝ) ^ 3 := by
      rw [hSmeq]
      exact cubval_le a3 a2 a1 M hM y (hA y hy)
    have hcast : (F x : ℝ) - (F y : ℝ)
        = ((a3 : ℝ) * (x : ℝ) ^ 3 + (a2 : ℝ) * (x : ℝ) ^ 2 + (a1 : ℝ) * (x : ℝ))
          - ((a3 : ℝ) * (y : ℝ) ^ 3 + (a2 : ℝ) * (y : ℝ) ^ 2 + (a1 : ℝ) * (y : ℝ)) := by
      simp only [hF]; push_cast; ring
    rw [hcast]
    have h3 : |((a3 : ℝ) * (x : ℝ) ^ 3 + (a2 : ℝ) * (x : ℝ) ^ 2 + (a1 : ℝ) * (x : ℝ))
        - ((a3 : ℝ) * (y : ℝ) ^ 3 + (a2 : ℝ) * (y : ℝ) ^ 2 + (a1 : ℝ) * (y : ℝ))|
        ≤ |(a3 : ℝ) * (x : ℝ) ^ 3 + (a2 : ℝ) * (x : ℝ) ^ 2 + (a1 : ℝ) * (x : ℝ)|
          + |(a3 : ℝ) * (y : ℝ) ^ 3 + (a2 : ℝ) * (y : ℝ) ^ 2 + (a1 : ℝ) * (y : ℝ)| := by
      have h := abs_add_le ((a3 : ℝ) * (x : ℝ) ^ 3 + (a2 : ℝ) * (x : ℝ) ^ 2 + (a1 : ℝ) * (x : ℝ))
        (-((a3 : ℝ) * (y : ℝ) ^ 3 + (a2 : ℝ) * (y : ℝ) ^ 2 + (a1 : ℝ) * (y : ℝ)))
      rw [abs_neg] at h
      calc |((a3 : ℝ) * (x : ℝ) ^ 3 + (a2 : ℝ) * (x : ℝ) ^ 2 + (a1 : ℝ) * (x : ℝ))
            - ((a3 : ℝ) * (y : ℝ) ^ 3 + (a2 : ℝ) * (y : ℝ) ^ 2 + (a1 : ℝ) * (y : ℝ))|
          = |((a3 : ℝ) * (x : ℝ) ^ 3 + (a2 : ℝ) * (x : ℝ) ^ 2 + (a1 : ℝ) * (x : ℝ))
            + -((a3 : ℝ) * (y : ℝ) ^ 3 + (a2 : ℝ) * (y : ℝ) ^ 2 + (a1 : ℝ) * (y : ℝ))| := by
              rw [sub_eq_add_neg]
        _ ≤ |(a3 : ℝ) * (x : ℝ) ^ 3 + (a2 : ℝ) * (x : ℝ) ^ 2 + (a1 : ℝ) * (x : ℝ)|
            + |(a3 : ℝ) * (y : ℝ) ^ 3 + (a2 : ℝ) * (y : ℝ) ^ 2 + (a1 : ℝ) * (y : ℝ)| := h
    linarith
  have hfib : ∀ h : ℤ, h ≠ 0 →
      ((A.product A).filter (fun p : ℤ × ℤ => F p.1 - F p.2 = h)).card ≤ n1 := by
    intro h hh
    set P := (A.product A).filter (fun p : ℤ × ℤ => F p.1 - F p.2 = h) with hP
    rcases P.eq_empty_or_nonempty with hem | ⟨p, hp⟩
    · rw [hem]; simp
    · obtain ⟨hpmem, hpeq⟩ := Finset.mem_filter.mp hp
      have hp1 : p.1 ∈ A := (Finset.mem_product.mp hpmem).1
      have hp2 : p.2 ∈ A := (Finset.mem_product.mp hpmem).2
      have hbnd := hval p.1 hp1 p.2 hp2
      have hhabs : ((h.natAbs : ℕ) : ℝ) ≤ 2 * Sm * (M : ℝ) ^ 3 := by
        rw [natAbs_cast_real]
        have hcast2 : (h : ℝ) = (F p.1 : ℝ) - (F p.2 : ℝ) := by
          rw [← hpeq]; push_cast; ring
        rw [hcast2]
        exact hbnd
      have hHle : 2 * Sm * (M : ℝ) ^ 3 ≤ (Hn : ℝ) := by
        rw [hHn, hSm]
        push_cast
        nlinarith [Nat.cast_nonneg (α := ℝ) Sn, Nat.cast_nonneg (α := ℝ) M]
      have hle1 : (P.card : ℝ) ≤ 4 * (h.natAbs.divisors.card : ℝ) := by
        have hdc := diff_count_le a3 a2 a1 0 ha3 A h hh
        have hPc : P.card ≤ 4 * h.natAbs.divisors.card := by
          simpa [hP, hF] using hdc
        exact_mod_cast hPc
      have hle2 : (h.natAbs.divisors.card : ℝ) ≤ Cτ * ((h.natAbs : ℕ) : ℝ) ^ δ :=
        hCτ h.natAbs (by
          have : 0 < h.natAbs := Int.natAbs_pos.mpr hh
          omega)
      have hle3 : ((h.natAbs : ℕ) : ℝ) ^ δ ≤ (Hn : ℝ) ^ δ :=
        Real.rpow_le_rpow (by positivity) (le_trans hhabs hHle) hδ.le
      have hmain : (P.card : ℝ) ≤ 4 * Cτ * (Hn : ℝ) ^ δ := by
        have h4 : (0 : ℝ) < 4 * Cτ := by positivity
        calc (P.card : ℝ) ≤ 4 * (h.natAbs.divisors.card : ℝ) := hle1
          _ ≤ 4 * (Cτ * ((h.natAbs : ℕ) : ℝ) ^ δ) := by linarith
          _ ≤ 4 * Cτ * (Hn : ℝ) ^ δ := by
              have := mul_le_mul_of_nonneg_left hle3 h4.le
              linarith
      have hceil : (P.card : ℝ) ≤ (n1 : ℝ) := by
        have hc : 4 * Cτ * (Hn : ℝ) ^ δ ≤ (n1 : ℝ) := by
          rw [hn1]; exact Nat.le_ceil _
        linarith
      exact_mod_cast hceil
  have hzero : ((A.product A).filter (fun p : ℤ × ℤ => F p.1 - F p.2 = 0)).card ≤ 3 * A.card := by
    simpa [hF] using zero_fibre_le_three a3 a2 a1 ha3 A
  have hQ := fourth_count_split F A n1 hfib hzero
  have hQsimp : (quadSet a3 a2 a1 A).card ≤ (9 + n1) * A.card ^ 2 := by
    simpa [quadSet, hF] using hQ
  have hMeps : (1 : ℝ) ≤ (M : ℝ) ^ ε := Real.one_le_rpow (by exact_mod_cast hM) hε.le
  have hHn_bound : (Hn : ℝ) ^ δ ≤ ((2 * Sn + 1 : ℕ) : ℝ) ^ δ * (M : ℝ) ^ ε := by
    have hHn2 : Hn ≤ (2 * Sn + 1) * M ^ 3 := by
      rw [hHn]
      have h1 : 1 ≤ M ^ 3 := Nat.one_le_pow 3 M (by omega)
      nlinarith
    have hstep1 : (Hn : ℝ) ≤ ((2 * Sn + 1 : ℕ) : ℝ) * (M : ℝ) ^ 3 := by
      have hc : (Hn : ℝ) ≤ (((2 * Sn + 1) * M ^ 3 : ℕ) : ℝ) := by exact_mod_cast hHn2
      calc (Hn : ℝ) ≤ (((2 * Sn + 1) * M ^ 3 : ℕ) : ℝ) := hc
        _ = ((2 * Sn + 1 : ℕ) : ℝ) * (M : ℝ) ^ 3 := by push_cast; ring
    calc (Hn : ℝ) ^ δ ≤ (((2 * Sn + 1 : ℕ) : ℝ) * (M : ℝ) ^ 3) ^ δ :=
          Real.rpow_le_rpow (by positivity) hstep1 hδ.le
      _ = ((2 * Sn + 1 : ℕ) : ℝ) ^ δ * ((M : ℝ) ^ 3) ^ δ :=
          Real.mul_rpow (by positivity) (by positivity)
      _ = ((2 * Sn + 1 : ℕ) : ℝ) ^ δ * (M : ℝ) ^ ε := by
          rw [← Real.rpow_natCast (x := (M : ℝ)) (n := 3)]
          rw [← Real.rpow_mul (by positivity)]
          have h3d : ((3 : ℕ) : ℝ) * δ = ε := by
            have h3 : ((3 : ℕ) : ℝ) = (3 : ℝ) := by norm_num
            rw [h3]
            exact hδε
          rw [h3d]
  refine ⟨10 + 4 * Cτ * ((2 * Sn + 1 : ℕ) : ℝ) ^ δ, by positivity, ?_⟩
  have h9n : ((9 + n1 : ℕ) : ℝ) ≤ (10 + 4 * Cτ * ((2 * Sn + 1 : ℕ) : ℝ) ^ δ) * (M : ℝ) ^ ε := by
    have hc : (n1 : ℝ) ≤ 4 * Cτ * (Hn : ℝ) ^ δ + 1 := by
      have hge : ((Nat.ceil (4 * Cτ * (Hn : ℝ) ^ δ) : ℕ) : ℝ) ≤ 4 * Cτ * (Hn : ℝ) ^ δ + 1 := by
        have hlt := Nat.ceil_lt_add_one (show (0:ℝ) ≤ 4 * Cτ * (Hn : ℝ) ^ δ by positivity)
        linarith
      simpa [hn1] using hge
    have s1 : ((9 + n1 : ℕ) : ℝ) ≤ 10 + 4 * Cτ * (Hn : ℝ) ^ δ := by
      push_cast
      linarith
    have s2 : 4 * Cτ * (Hn : ℝ) ^ δ
        ≤ 4 * Cτ * ((2 * Sn + 1 : ℕ) : ℝ) ^ δ * (M : ℝ) ^ ε := by
      calc 4 * Cτ * (Hn : ℝ) ^ δ
          ≤ 4 * Cτ * (((2 * Sn + 1 : ℕ) : ℝ) ^ δ * (M : ℝ) ^ ε) :=
            mul_le_mul_of_nonneg_left hHn_bound (by positivity)
        _ = 4 * Cτ * ((2 * Sn + 1 : ℕ) : ℝ) ^ δ * (M : ℝ) ^ ε := by ring
    have s3 : 4 * Cτ * ((2 * Sn + 1 : ℕ) : ℝ) ^ δ
        ≤ 4 * Cτ * ((2 * Sn + 1 : ℕ) : ℝ) ^ δ * (M : ℝ) ^ ε := by
      calc 4 * Cτ * ((2 * Sn + 1 : ℕ) : ℝ) ^ δ
          = 4 * Cτ * ((2 * Sn + 1 : ℕ) : ℝ) ^ δ * 1 := by ring
        _ ≤ 4 * Cτ * ((2 * Sn + 1 : ℕ) : ℝ) ^ δ * (M : ℝ) ^ ε :=
            mul_le_mul_of_nonneg_left hMeps (by positivity)
    have s4 : ((9 + n1 : ℕ) : ℝ)
        ≤ 10 + 4 * Cτ * ((2 * Sn + 1 : ℕ) : ℝ) ^ δ * (M : ℝ) ^ ε := by linarith
    calc ((9 + n1 : ℕ) : ℝ)
        ≤ 10 + 4 * Cτ * ((2 * Sn + 1 : ℕ) : ℝ) ^ δ * (M : ℝ) ^ ε := s4
      _ ≤ (10 + 4 * Cτ * ((2 * Sn + 1 : ℕ) : ℝ) ^ δ) * (M : ℝ) ^ ε := by
          have hA : (0:ℝ) ≤ 4 * Cτ * ((2 * Sn + 1 : ℕ) : ℝ) ^ δ := by positivity
          nlinarith [hMeps, hA]
  have hcast : ((quadSet a3 a2 a1 A).card : ℝ)
      ≤ ((9 + n1 : ℕ) : ℝ) * (A.card : ℝ) ^ 2 := by
    have h1 : ((((9 + n1) * A.card ^ 2 : ℕ)) : ℝ) = ((9 + n1 : ℕ) : ℝ) * (A.card : ℝ) ^ 2 := by
      push_cast; ring
    rw [← h1]
    exact_mod_cast hQsimp
  calc ((quadSet a3 a2 a1 A).card : ℝ)
      ≤ ((9 + n1 : ℕ) : ℝ) * (A.card : ℝ) ^ 2 := hcast
    _ ≤ ((10 + 4 * Cτ * ((2 * Sn + 1 : ℕ) : ℝ) ^ δ) * (M : ℝ) ^ ε) * (A.card : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right h9n (by positivity)
    _ = (10 + 4 * Cτ * ((2 * Sn + 1 : ℕ) : ℝ) ^ δ) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 2 := by ring

/-- **Hadamard injectivity.** A quadruple is determined by its sum and its three
difference coordinates; the proof uses the quadratic Hadamard identity applied to the
difference, so no division by `4` is needed. -/
lemma hadamard_inj {a b c d a' b' c' d' : ℤ}
    (hSsum : a + b + c + d = a' + b' + c' + d')
    (hSS : hS a b c d = hS a' b' c' d')
    (hUU : hU a b c d = hU a' b' c' d')
    (hVV : hV a b c d = hV a' b' c' d')
    (hWW : hW a b c d = hW a' b' c' d') :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  have hSS' : a + b + c + d = a' + b' + c' + d' := hSS
  have hUU' : a - b + c - d = a' - b' + c' - d' := hUU
  have hVV' : a + b - c - d = a' + b' - c' - d' := hVV
  have hWW' : a - b - c + d = a' - b' - c' + d' := hWW
  have hS0 : hS (a - a') (b - b') (c - c') (d - d') = 0 := by
    show (a - a') + (b - b') + (c - c') + (d - d') = 0
    linarith
  have hU0 : hU (a - a') (b - b') (c - c') (d - d') = 0 := by
    show (a - a') - (b - b') + (c - c') - (d - d') = 0
    linarith
  have hV0 : hV (a - a') (b - b') (c - c') (d - d') = 0 := by
    show (a - a') + (b - b') - (c - c') - (d - d') = 0
    linarith
  have hW0 : hW (a - a') (b - b') (c - c') (d - d') = 0 := by
    show (a - a') - (b - b') - (c - c') + (d - d') = 0
    linarith
  have hsq := hadamard_sq (a - a') (b - b') (c - c') (d - d')
  rw [hS0, hU0, hV0, hW0] at hsq
  have hzero : (a - a') ^ 2 + (b - b') ^ 2 + (c - c') ^ 2 + (d - d') ^ 2 = 0 := by linarith
  have p1 := sq_nonneg (a - a')
  have p2 := sq_nonneg (b - b')
  have p3 := sq_nonneg (c - c')
  have p4 := sq_nonneg (d - d')
  have s1 : (a - a') ^ 2 = 0 := by linarith
  have s2 : (b - b') ^ 2 = 0 := by linarith
  have s3 : (c - c') ^ 2 = 0 := by linarith
  have s4 : (d - d') ^ 2 = 0 := by linarith
  have e1 : a - a' = 0 := (pow_eq_zero_iff (by norm_num : (2:ℕ) ≠ 0)).mp s1
  have e2 : b - b' = 0 := (pow_eq_zero_iff (by norm_num : (2:ℕ) ≠ 0)).mp s2
  have e3 : c - c' = 0 := (pow_eq_zero_iff (by norm_num : (2:ℕ) ≠ 0)).mp s3
  have e4 : d - d' = 0 := (pow_eq_zero_iff (by norm_num : (2:ℕ) ≠ 0)).mp s4
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- With `S = ∑ x`, `Q = ∑ x²` and `U,V,W` the Hadamard differences:
`U² + V² + W² = 4Q - S²`. -/
lemma hadamard_quad (a b c d : ℤ) :
    hU a b c d ^ 2 + hV a b c d ^ 2 + hW a b c d ^ 2
      = 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) - hS a b c d ^ 2 := by
  have := hadamard_sq a b c d
  linarith

/-- With `S = ∑ x`, `Q = ∑ x²`, `T = ∑ x³` and `U,V,W` the Hadamard differences:
`3 * U * V * W = 8T - 6 S Q + S³`. Both sides are polynomial in the four entries, so
this is pure algebra once the Hadamard coordinates are unfolded. -/
lemma hadamard_cubic (a b c d : ℤ) :
    3 * (hU a b c d * hV a b c d * hW a b c d)
      = 8 * (a ^ 3 + b ^ 3 + c ^ 3 + d ^ 3)
        - 6 * hS a b c d * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) + hS a b c d ^ 3 := by
  show 3 * ((a - b + c - d) * (a + b - c - d) * (a - b - c + d))
      = 8 * (a ^ 3 + b ^ 3 + c ^ 3 + d ^ 3)
        - 6 * (a + b + c + d) * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) + (a + b + c + d) ^ 3
  ring

/-- The Hadamard triple `(U,V,W)` of a quadruple. -/
def hadTriple (a b c d : ℤ) : ℤ × ℤ × ℤ := (hU a b c d, hV a b c d, hW a b c d)

/-- The Hadamard triple is injective on quadruples of fixed sum. -/
lemma hadTriple_inj {a b c d a' b' c' d' : ℤ}
    (hSsum : a + b + c + d = a' + b' + c' + d')
    (htriple : hadTriple a b c d = hadTriple a' b' c' d') :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  have hUe : hU a b c d = hU a' b' c' d' := by
    have := congrArg Prod.fst htriple
    simpa [hadTriple] using this
  have hVe : hV a b c d = hV a' b' c' d' := by
    have := congrArg (fun p : ℤ × ℤ × ℤ => p.2.1) htriple
    simpa [hadTriple] using this
  have hWe : hW a b c d = hW a' b' c' d' := by
    have := congrArg (fun p : ℤ × ℤ × ℤ => p.2.2) htriple
    simpa [hadTriple] using this
  exact hadamard_inj hSsum hSsum hUe hVe hWe

/-- **Step 4 (fibre → Hadamard triples).** Quadruples with prescribed `(S,Q,T)` inject into
any finite set of Hadamard triples that contains their `(U,V,W)`. -/
theorem fibre_card_le_of_forall_mem (A : Finset ℤ) (S Q T : ℤ) (D : Finset (ℤ × ℤ × ℤ))
    (hD : ∀ x : Fin 4 → ℤ, x ∈ Fintype.piFinset (fun _ : Fin 4 => A) →
        x 0 + x 1 + x 2 + x 3 = S →
        (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2 = Q →
        (x 0) ^ 3 + (x 1) ^ 3 + (x 2) ^ 3 + (x 3) ^ 3 = T →
        hadTriple (x 0) (x 1) (x 2) (x 3) ∈ D) :
    ((Fintype.piFinset (fun _ : Fin 4 => A)).filter (fun x : Fin 4 → ℤ =>
        x 0 + x 1 + x 2 + x 3 = S
        ∧ (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2 = Q
        ∧ (x 0) ^ 3 + (x 1) ^ 3 + (x 2) ^ 3 + (x 3) ^ 3 = T)).card ≤ D.card := by
  set F := (Fintype.piFinset (fun _ : Fin 4 => A)).filter (fun x : Fin 4 → ℤ =>
      x 0 + x 1 + x 2 + x 3 = S
      ∧ (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2 = Q
      ∧ (x 0) ^ 3 + (x 1) ^ 3 + (x 2) ^ 3 + (x 3) ^ 3 = T) with hF
  have hinj : ∀ x ∈ F, ∀ y ∈ F,
      hadTriple (x 0) (x 1) (x 2) (x 3) = hadTriple (y 0) (y 1) (y 2) (y 3) → x = y := by
    intro x hx y hy hxy
    obtain ⟨-, hxS, -, -⟩ := Finset.mem_filter.mp hx
    obtain ⟨-, hyS, -, -⟩ := Finset.mem_filter.mp hy
    obtain ⟨e0, e1, e2, e3⟩ := hadTriple_inj (by linarith : x 0 + x 1 + x 2 + x 3
      = y 0 + y 1 + y 2 + y 3) hxy
    funext i
    fin_cases i
    · exact e0
    · exact e1
    · exact e2
    · exact e3
  have himg : F.image (fun x : Fin 4 → ℤ => hadTriple (x 0) (x 1) (x 2) (x 3)) ⊆ D := by
    intro uvw huvw
    obtain ⟨x, hxF, rfl⟩ := Finset.mem_image.mp huvw
    obtain ⟨hxmem, hxS, hxQ, hxT⟩ := Finset.mem_filter.mp hxF
    exact hD x hxmem hxS hxQ hxT
  calc F.card = (F.image (fun x : Fin 4 → ℤ => hadTriple (x 0) (x 1) (x 2) (x 3))).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ D.card := Finset.card_le_card himg

/-- **Step 5 ingredients.** In a solution of `3UVW = K` the last coordinate divides `K`. -/
lemma uvw_W_dvd (U V W K : ℤ) (h : 3 * (U * V * W) = K) : W ∣ K :=
  ⟨3 * (U * V), by rw [← h]; ring⟩

/-- **Step 5 ingredients.** With `W ≠ 0` fixed, the product `UV` is determined. -/
lemma uvw_prod_eq (U V U' V' W K : ℤ) (hW : W ≠ 0)
    (h : 3 * (U * V * W) = K) (h' : 3 * (U' * V' * W) = K) : U * V = U' * V' := by
  have h3W : (3 : ℤ) * W ≠ 0 := mul_ne_zero (by norm_num) hW
  have key : (3 * W) * (U * V) = (3 * W) * (U' * V') := by
    have e1 : (3 * W) * (U * V) = 3 * (U * V * W) := by ring
    have e2 : (3 * W) * (U' * V') = 3 * (U' * V' * W) := by ring
    rw [e1, e2, h, h']
  exact mul_left_cancel₀ h3W key

/-- **Step 5 ingredients.** With `W ≠ 0` and `K ≠ 0`, every `U` in a solution is nonzero. -/
lemma uvw_U_ne_zero (U V W K : ℤ) (hW : W ≠ 0) (hK : K ≠ 0)
    (h : 3 * (U * V * W) = K) : U ≠ 0 := by
  rintro rfl
  apply hK
  rw [← h]
  ring

/-- **Step 5, non-degenerate branch.** With `K ≠ 0`, the triples satisfying
`U²+V²+W² = R` and `3UVW = K` number at most `8 τ(|K|)`:
`W` divides `K`; on a `W`-fibre `UV` is constant and `U ≠ 0`, so `U` determines the point;
and `U²` is a root of the fixed quadratic `y² - (R-W²) y + (UV)² = 0`. -/
theorem uvw_card_le_of_ne_zero (D : Finset (ℤ × ℤ × ℤ)) (R K : ℤ) (hK : K ≠ 0)
    (hD : ∀ uvw ∈ D, uvw.1 ^ 2 + uvw.2.1 ^ 2 + uvw.2.2 ^ 2 = R
      ∧ 3 * (uvw.1 * uvw.2.1 * uvw.2.2) = K) :
    D.card ≤ 8 * K.natAbs.divisors.card := by
  obtain ⟨SD, hSDcard, hSDmem⟩ := int_dvd_le K.natAbs (Int.natAbs_pos.mpr hK)
  have hWmem : ∀ p ∈ D, p.2.2 ∈ SD := by
    intro p hp
    obtain ⟨-, hpK⟩ := hD p hp
    have hdvd : p.2.2 ∣ K := uvw_W_dvd p.1 p.2.1 p.2.2 K hpK
    have hdvd' : p.2.2 ∣ (K.natAbs : ℤ) := by
      obtain h1 | h1 := Int.natAbs_eq K
      · have h2 : (K.natAbs : ℤ) = K := h1.symm
        rw [h2]; exact hdvd
      · have h2 : (K.natAbs : ℤ) = -K := by linarith [h1]
        rw [h2]; exact dvd_neg.mpr hdvd
    exact hSDmem _ hdvd'
  have hfib : ∀ W ∈ SD, (D.filter (fun p : ℤ × ℤ × ℤ => p.2.2 = W)).card ≤ 4 := by
    intro W hW
    set F := D.filter (fun p : ℤ × ℤ × ℤ => p.2.2 = W) with hF
    rcases F.eq_empty_or_nonempty with hem | ⟨p0, hp0⟩
    · rw [hem]; simp
    · have hWne : W ≠ 0 := by
        rintro rfl
        obtain ⟨hp0D, hp0W⟩ := Finset.mem_filter.mp hp0
        obtain ⟨-, hp0K⟩ := hD p0 hp0D
        rw [hp0W] at hp0K
        exact hK (by rw [← hp0K]; ring)
      have hUVc : ∀ p ∈ F, ∀ q ∈ F, p.1 * p.2.1 = q.1 * q.2.1 := by
        intro p hp q hq
        obtain ⟨hpD, hpW⟩ := Finset.mem_filter.mp hp
        obtain ⟨hqD, hqW⟩ := Finset.mem_filter.mp hq
        obtain ⟨-, hpK⟩ := hD p hpD
        obtain ⟨-, hqK⟩ := hD q hqD
        rw [hpW] at hpK
        rw [hqW] at hqK
        exact uvw_prod_eq p.1 p.2.1 q.1 q.2.1 W K hWne hpK hqK
      have hUne : ∀ p ∈ F, p.1 ≠ 0 := by
        intro p hp
        obtain ⟨hpD, hpW⟩ := Finset.mem_filter.mp hp
        obtain ⟨-, hpK⟩ := hD p hpD
        rw [hpW] at hpK
        exact uvw_U_ne_zero p.1 p.2.1 W K hWne hK hpK
      have hUinj : ∀ p ∈ F, ∀ q ∈ F, p.1 = q.1 → p = q := by
        intro p hp q hq hpq
        obtain ⟨-, hpW⟩ := Finset.mem_filter.mp hp
        obtain ⟨-, hqW⟩ := Finset.mem_filter.mp hq
        have hUV := hUVc p hp q hq
        rw [hpq] at hUV
        have hV : p.2.1 = q.2.1 := mul_left_cancel₀ (hUne q hq) hUV
        refine Prod.ext hpq ?_
        refine Prod.ext hV ?_
        rw [hpW, hqW]
      set S := F.image (fun p : ℤ × ℤ × ℤ => p.1) with hSdef
      have hcard1 : F.card = S.card := (Finset.card_image_of_injOn hUinj).symm
      set c : ℤ := p0.1 * p0.2.1 with hcdef
      set d : ℤ := R - W ^ 2 with hddef
      have hUVp0 : ∀ p ∈ F, p.1 * p.2.1 = c := by
        intro p hp
        exact hUVc p hp p0 hp0
      have hSQ : ∀ p ∈ F, p.1 ^ 2 + p.2.1 ^ 2 = d := by
        intro p hp
        obtain ⟨hpD, hpW⟩ := Finset.mem_filter.mp hp
        obtain ⟨hpQ, -⟩ := hD p hpD
        rw [hpW] at hpQ
        rw [hddef]
        linarith
      have hroot : ∀ u ∈ S, u ^ 2 * u ^ 2 + (-d) * (u ^ 2) + c ^ 2 = 0 := by
        intro u hu
        obtain ⟨p, hpF, hpu⟩ := Finset.mem_image.mp hu
        have h1 := hUVp0 p hpF
        have h2 := hSQ p hpF
        rw [hpu] at h1 h2
        have key : u ^ 2 * (u ^ 2 + p.2.1 ^ 2) = (u * p.2.1) ^ 2 + u ^ 4 := by ring
        rw [h2, h1] at key
        linarith [key]
      set Y := S.image (fun u : ℤ => u ^ 2) with hYdef
      have hYcard : Y.card ≤ 2 := by
        refine quad_roots_card_le_two (a := 1) (b := -d) (c := c ^ 2) (by norm_num) Y ?_
        intro y hy
        obtain ⟨u, huS, hyu⟩ := Finset.mem_image.mp hy
        rw [← hyu]
        simpa [pow_two] using hroot u huS
      have hfib2 : ∀ y ∈ Y, (S.filter (fun u : ℤ => u ^ 2 = y)).card ≤ 2 := by
        intro y hy
        set T := S.filter (fun u : ℤ => u ^ 2 = y) with hT
        rcases T.eq_empty_or_nonempty with hem | ⟨u0, hu0⟩
        · rw [hem]; simp
        · have hsub : T ⊆ ({u0, -u0} : Finset ℤ) := by
            intro u hu
            obtain ⟨-, hu2⟩ := Finset.mem_filter.mp hu
            obtain ⟨-, hu02⟩ := Finset.mem_filter.mp hu0
            have hsq : u ^ 2 = u0 ^ 2 := by rw [hu2, hu02]
            have hfac : (u - u0) * (u + u0) = 0 := by nlinarith [hsq]
            rcases mul_eq_zero.mp hfac with h1 | h1
            · rw [Finset.mem_insert, Finset.mem_singleton]
              left; linarith
            · rw [Finset.mem_insert, Finset.mem_singleton]
              right; linarith
          calc T.card ≤ ({u0, -u0} : Finset ℤ).card := Finset.card_le_card hsub
            _ ≤ 2 := by
                have hle := Finset.card_insert_le u0 ({-u0} : Finset ℤ)
                simp only [Finset.card_singleton] at hle
                omega
      have hmaps : ∀ u ∈ S, u ^ 2 ∈ Y := by
        intro u hu
        exact Finset.mem_image.mpr ⟨u, hu, rfl⟩
      have hScard : S.card ≤ 2 * Y.card :=
        Finset.card_le_mul_card_image_of_maps_to hmaps 2 hfib2
      omega
  have hmain := Finset.card_le_mul_card_image_of_maps_to
    (f := fun p : ℤ × ℤ × ℤ => p.2.2) (s := D) (t := SD) hWmem 4 hfib
  calc D.card ≤ 4 * SD.card := hmain
    _ ≤ 4 * (2 * K.natAbs.divisors.card) := Nat.mul_le_mul_left 4 hSDcard
    _ = 8 * K.natAbs.divisors.card := by ring

/-- **Interface hypothesis.** Any finite set of representations of `R` as a sum of two
squares has at most `4 τ(|R|) + 4` elements (the classical `r₂` bound). -/
def SumSqBound : Prop :=
  ∀ (T : Finset (ℤ × ℤ)) (R : ℤ), (∀ p ∈ T, p.1 ^ 2 + p.2 ^ 2 = R) →
    T.card ≤ 4 * R.natAbs.divisors.card + 4

/-- The two-square counting interface is discharged by `sumSqBound`. -/
theorem sumSqBound_holds : SumSqBound := sumSqBound

/-- **Step 5, degenerate branch.** With `K = 0`, one of `U,V,W` vanishes, so the count is at
most three two-square representation counts. -/
theorem uvw_card_le_of_eq_zero (D : Finset (ℤ × ℤ × ℤ)) (R : ℤ)
    (hD : ∀ uvw ∈ D, uvw.1 ^ 2 + uvw.2.1 ^ 2 + uvw.2.2 ^ 2 = R
      ∧ 3 * (uvw.1 * uvw.2.1 * uvw.2.2) = 0) :
    D.card ≤ 3 * (4 * R.natAbs.divisors.card + 4) := by
  set D3 := D.filter (fun p : ℤ × ℤ × ℤ => p.2.2 = 0) with hD3
  set D1 := D.filter (fun p : ℤ × ℤ × ℤ => p.1 = 0) with hD1
  set D2 := D.filter (fun p : ℤ × ℤ × ℤ => p.2.1 = 0) with hD2
  have hcover : D ⊆ D3 ∪ (D1 ∪ D2) := by
    intro p hp
    obtain ⟨-, hpK⟩ := hD p hp
    have hzero : p.1 * p.2.1 * p.2.2 = 0 := by linarith [hpK]
    rcases mul_eq_zero.mp hzero with h | h
    · rcases mul_eq_zero.mp h with h1 | h1
      · rw [Finset.mem_union, Finset.mem_union]
        right; left
        exact Finset.mem_filter.mpr ⟨hp, h1⟩
      · rw [Finset.mem_union, Finset.mem_union]
        right; right
        exact Finset.mem_filter.mpr ⟨hp, h1⟩
    · rw [Finset.mem_union]
      left
      exact Finset.mem_filter.mpr ⟨hp, h⟩
  -- the three pieces
  have h3 : D3.card ≤ 4 * R.natAbs.divisors.card + 4 := by
    have hinj : ∀ p ∈ D3, ∀ q ∈ D3, (p.1, p.2.1) = (q.1, q.2.1) → p = q := by
      intro p hp q hq hpq
      obtain ⟨-, hpW⟩ := Finset.mem_filter.mp hp
      obtain ⟨-, hqW⟩ := Finset.mem_filter.mp hq
      obtain ⟨h1, h2⟩ := Prod.ext_iff.mp hpq
      refine Prod.ext h1 ?_
      refine Prod.ext h2 ?_
      rw [hpW, hqW]
    have himg : (D3.image (fun p : ℤ × ℤ × ℤ => (p.1, p.2.1))).card
        ≤ 4 * R.natAbs.divisors.card + 4 := by
      refine sumSqBound_holds _ R ?_
      intro q hq
      obtain ⟨p, hp, hpq⟩ := Finset.mem_image.mp hq
      obtain ⟨hpD, hpW⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpQ, -⟩ := hD p hpD
      rw [hpW] at hpQ
      rw [← hpq]
      linarith
    calc D3.card = (D3.image (fun p : ℤ × ℤ × ℤ => (p.1, p.2.1))).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ 4 * R.natAbs.divisors.card + 4 := himg
  have h1 : D1.card ≤ 4 * R.natAbs.divisors.card + 4 := by
    have hinj : ∀ p ∈ D1, ∀ q ∈ D1, (p.2.1, p.2.2) = (q.2.1, q.2.2) → p = q := by
      intro p hp q hq hpq
      obtain ⟨-, hpU⟩ := Finset.mem_filter.mp hp
      obtain ⟨-, hqU⟩ := Finset.mem_filter.mp hq
      obtain ⟨h1, h2⟩ := Prod.ext_iff.mp hpq
      refine Prod.ext ?_ (Prod.ext h1 h2)
      rw [hpU, hqU]
    have himg : (D1.image (fun p : ℤ × ℤ × ℤ => (p.2.1, p.2.2))).card
        ≤ 4 * R.natAbs.divisors.card + 4 := by
      refine sumSqBound_holds _ R ?_
      intro q hq
      obtain ⟨p, hp, hpq⟩ := Finset.mem_image.mp hq
      obtain ⟨hpD, hpU⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpQ, -⟩ := hD p hpD
      rw [hpU] at hpQ
      rw [← hpq]
      linarith
    calc D1.card = (D1.image (fun p : ℤ × ℤ × ℤ => (p.2.1, p.2.2))).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ 4 * R.natAbs.divisors.card + 4 := himg
  have h2 : D2.card ≤ 4 * R.natAbs.divisors.card + 4 := by
    have hinj : ∀ p ∈ D2, ∀ q ∈ D2, (p.1, p.2.2) = (q.1, q.2.2) → p = q := by
      intro p hp q hq hpq
      obtain ⟨-, hpV⟩ := Finset.mem_filter.mp hp
      obtain ⟨-, hqV⟩ := Finset.mem_filter.mp hq
      obtain ⟨h1, h2⟩ := Prod.ext_iff.mp hpq
      refine Prod.ext h1 (Prod.ext ?_ h2)
      rw [hpV, hqV]
    have himg : (D2.image (fun p : ℤ × ℤ × ℤ => (p.1, p.2.2))).card
        ≤ 4 * R.natAbs.divisors.card + 4 := by
      refine sumSqBound_holds _ R ?_
      intro q hq
      obtain ⟨p, hp, hpq⟩ := Finset.mem_image.mp hq
      obtain ⟨hpD, hpV⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpQ, -⟩ := hD p hpD
      rw [hpV] at hpQ
      rw [← hpq]
      linarith
    calc D2.card = (D2.image (fun p : ℤ × ℤ × ℤ => (p.1, p.2.2))).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ 4 * R.natAbs.divisors.card + 4 := himg
  calc D.card ≤ (D3 ∪ (D1 ∪ D2)).card := Finset.card_le_card hcover
    _ ≤ D3.card + (D1.card + D2.card) := by
        have hA := Finset.card_union_le D3 (D1 ∪ D2)
        have hB := Finset.card_union_le D1 D2
        omega
    _ ≤ 3 * (4 * R.natAbs.divisors.card + 4) := by omega

/-- **Step 5 (assembled).** Triples with `U²+V²+W² = R` and `3UVW = K` number at most
`12 (τ(|K|) + τ(|R|) + 1)`. The degenerate branch `K = 0` consumes the classical two-square
representation bound through the interface `SumSqBound`; the branch `K ≠ 0` is unconditional. -/
theorem uvw_card_le (D : Finset (ℤ × ℤ × ℤ)) (R K : ℤ)
    (hD : ∀ uvw ∈ D, uvw.1 ^ 2 + uvw.2.1 ^ 2 + uvw.2.2 ^ 2 = R
      ∧ 3 * (uvw.1 * uvw.2.1 * uvw.2.2) = K) :
    D.card ≤ 12 * (K.natAbs.divisors.card + R.natAbs.divisors.card + 1) := by
  rcases eq_or_ne K 0 with hK0 | hK
  · subst hK0
    have hdeg := uvw_card_le_of_eq_zero D R hD
    simp only [Int.natAbs_zero, Nat.divisors_zero, Nat.zero_add] at hdeg ⊢
    omega
  · have hnd := uvw_card_le_of_ne_zero D R K hK hD
    have hbound : 8 * K.natAbs.divisors.card
        ≤ 12 * (K.natAbs.divisors.card + R.natAbs.divisors.card + 1) := by
      have hR : 0 ≤ R.natAbs.divisors.card := Nat.zero_le _
      nlinarith
    omega

/-- **`R₄(S,Q,T)` bound.** Quadruples with prescribed sum, square sum and cube sum number at
most `12 (τ(|K|) + τ(|R|) + 1)`, where `R = 4Q - S²` and `K = 8T - 6SQ + S³`. -/
theorem fourth_fibre_card_le (A : Finset ℤ) (S Q T : ℤ) :
    ((Fintype.piFinset (fun _ : Fin 4 => A)).filter (fun x : Fin 4 → ℤ =>
        x 0 + x 1 + x 2 + x 3 = S
        ∧ (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2 = Q
        ∧ (x 0) ^ 3 + (x 1) ^ 3 + (x 2) ^ 3 + (x 3) ^ 3 = T)).card
      ≤ 12 * ((8 * T - 6 * S * Q + S ^ 3).natAbs.divisors.card
              + (4 * Q - S ^ 2).natAbs.divisors.card + 1) := by
  set F := (Fintype.piFinset (fun _ : Fin 4 => A)).filter (fun x : Fin 4 → ℤ =>
      x 0 + x 1 + x 2 + x 3 = S
      ∧ (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2 = Q
      ∧ (x 0) ^ 3 + (x 1) ^ 3 + (x 2) ^ 3 + (x 3) ^ 3 = T) with hF
  set D := F.image (fun x : Fin 4 → ℤ => hadTriple (x 0) (x 1) (x 2) (x 3)) with hDdef
  have hsurf : ∀ uvw ∈ D, uvw.1 ^ 2 + uvw.2.1 ^ 2 + uvw.2.2 ^ 2 = 4 * Q - S ^ 2
      ∧ 3 * (uvw.1 * uvw.2.1 * uvw.2.2) = 8 * T - 6 * S * Q + S ^ 3 := by
    intro uvw huvw
    obtain ⟨x, hxF, rfl⟩ := Finset.mem_image.mp huvw
    obtain ⟨-, hxS, hxQ, hxT⟩ := Finset.mem_filter.mp hxF
    have hSe : hS (x 0) (x 1) (x 2) (x 3) = S := by
      show x 0 + x 1 + x 2 + x 3 = S
      exact hxS
    constructor
    · have h := hadamard_quad (x 0) (x 1) (x 2) (x 3)
      rw [hSe, hxQ] at h
      simpa [hadTriple] using h
    · have h := hadamard_cubic (x 0) (x 1) (x 2) (x 3)
      rw [hSe, hxQ, hxT] at h
      simpa [hadTriple] using h
  have hbound : D.card ≤ 12 * ((8 * T - 6 * S * Q + S ^ 3).natAbs.divisors.card
              + (4 * Q - S ^ 2).natAbs.divisors.card + 1) :=
    uvw_card_le D (4 * Q - S ^ 2) (8 * T - 6 * S * Q + S ^ 3) hsurf
  have hstep : F.card ≤ D.card := by
    refine fibre_card_le_of_forall_mem A S Q T D ?_
    intro x hx hxS hxQ hxT
    exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hxS, hxQ, hxT⟩, rfl⟩
  exact le_trans hstep hbound

/-- **Uniform `M^ε` form of the `R₄` bound.** The number of quadruples in `A⁴` with
prescribed sum, square sum and cube sum is `≪_ε M^ε`, uniformly in `(S,Q,T)`. -/
theorem fourth_fibre_card_le_rpow (A : Finset ℤ) (M : ℕ) (hM : 1 ≤ M)
    (hA : ∀ a ∈ A, |(a : ℝ)| ≤ (M : ℝ)) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ S Q T : ℤ,
      ((((Fintype.piFinset (fun _ : Fin 4 => A)).filter (fun x : Fin 4 → ℤ =>
          x 0 + x 1 + x 2 + x 3 = S
          ∧ (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2 = Q
          ∧ (x 0) ^ 3 + (x 1) ^ 3 + (x 2) ^ 3 + (x 3) ^ 3 = T)).card : ℝ))
      ≤ C * (M : ℝ) ^ ε := by
  set δ : ℝ := ε / 3 with hδdef
  have hδ : 0 < δ := by rw [hδdef]; positivity
  have h3δ : 3 * δ = ε := by rw [hδdef]; ring
  have h2δ : 2 * δ ≤ ε := by rw [hδdef]; nlinarith
  obtain ⟨Cτ, hCτpos, hCτ⟩ := DivisorBound.tau_le_rpow δ hδ
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hM0 : (0 : ℝ) ≤ (M : ℝ) := hMpos.le
  have hMeps : (1 : ℝ) ≤ (M : ℝ) ^ ε := Real.one_le_rpow hM1 hε.le
  have hMeps_pos : (0 : ℝ) < (M : ℝ) ^ ε := Real.rpow_pos_of_pos hMpos ε
  have hM2 : (0 : ℝ) ≤ (M : ℝ) ^ 2 := by positivity
  have hM3 : (0 : ℝ) ≤ (M : ℝ) ^ 3 := by positivity
  refine ⟨12 * (Cτ * (200 : ℝ) ^ δ + Cτ * (40 : ℝ) ^ δ + 1), by positivity, ?_⟩
  intro S Q T
  set K : ℤ := 8 * T - 6 * S * Q + S ^ 3 with hKdef
  set R2 : ℤ := 4 * Q - S ^ 2 with hRdef
  set F := (Fintype.piFinset (fun _ : Fin 4 => A)).filter (fun x : Fin 4 → ℤ =>
      x 0 + x 1 + x 2 + x 3 = S
      ∧ (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2 = Q
      ∧ (x 0) ^ 3 + (x 1) ^ 3 + (x 2) ^ 3 + (x 3) ^ 3 = T) with hF
  rcases eq_or_ne F.card 0 with hzero | hne
  · rw [hzero]
    push_cast
    have hpos : (0:ℝ) < 12 * (Cτ * (200 : ℝ) ^ δ + Cτ * (40 : ℝ) ^ δ + 1) := by positivity
    have h2 := mul_pos hpos hMeps_pos
    linarith
  · obtain ⟨x, hx⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
    obtain ⟨hxmem, hxS, hxQ, hxT⟩ := Finset.mem_filter.mp hx
    have hb : ∀ i : Fin 4, |((x i : ℤ) : ℝ)| ≤ (M : ℝ) := by
      intro i
      have hmem : x i ∈ A := by
        have := Fintype.mem_piFinset.mp hxmem i
        simpa using this
      exact hA _ hmem
    -- bounds on S, Q, T from the witness
    have hS2 : |(S : ℝ)| ≤ 4 * (M : ℝ) := by
      have hSe : (S : ℝ) = ∑ i : Fin 4, ((x i : ℤ) : ℝ) := by
        rw [← hxS]; push_cast; simp [Fin.sum_univ_four]
      rw [hSe]
      calc |∑ i : Fin 4, ((x i : ℤ) : ℝ)| ≤ ∑ i : Fin 4, |((x i : ℤ) : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin 4, (M : ℝ) := Finset.sum_le_sum (fun i _ => hb i)
        _ = 4 * (M : ℝ) := by simp [Fin.sum_univ_four]
    have hQ2 : |(Q : ℝ)| ≤ 4 * (M : ℝ) ^ 2 := by
      have hQe : (Q : ℝ) = ∑ i : Fin 4, ((x i : ℤ) : ℝ) ^ 2 := by
        rw [← hxQ]; push_cast; simp [Fin.sum_univ_four]
      rw [hQe]
      have hsq2 : ∀ i : Fin 4, |((x i : ℤ) : ℝ) ^ 2| ≤ (M : ℝ) ^ 2 := by
        intro i
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hb i) 2
      calc |∑ i : Fin 4, ((x i : ℤ) : ℝ) ^ 2| ≤ ∑ i : Fin 4, |((x i : ℤ) : ℝ) ^ 2| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin 4, (M : ℝ) ^ 2 := Finset.sum_le_sum (fun i _ => hsq2 i)
        _ = 4 * (M : ℝ) ^ 2 := by simp [Fin.sum_univ_four]
    have hT2 : |(T : ℝ)| ≤ 4 * (M : ℝ) ^ 3 := by
      have hTe : (T : ℝ) = ∑ i : Fin 4, ((x i : ℤ) : ℝ) ^ 3 := by
        rw [← hxT]; push_cast; simp [Fin.sum_univ_four]
      rw [hTe]
      have hcb : ∀ i : Fin 4, |((x i : ℤ) : ℝ) ^ 3| ≤ (M : ℝ) ^ 3 := by
        intro i
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hb i) 3
      calc |∑ i : Fin 4, ((x i : ℤ) : ℝ) ^ 3| ≤ ∑ i : Fin 4, |((x i : ℤ) : ℝ) ^ 3| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin 4, (M : ℝ) ^ 3 := Finset.sum_le_sum (fun i _ => hcb i)
        _ = 4 * (M : ℝ) ^ 3 := by simp [Fin.sum_univ_four]
    -- component-wise bounds for `R` and `K`
    have hSsq : (S : ℝ) ^ 2 ≤ 16 * (M : ℝ) ^ 2 := by
      have h1 := abs_le.mp hS2
      nlinarith [h1.1, h1.2, hM0, sq_nonneg ((M : ℝ))]
    have h4Q : |4 * (Q : ℝ)| ≤ 16 * (M : ℝ) ^ 2 := by
      have h2 := abs_le.mp hQ2
      have h4 : |4 * (Q : ℝ)| = 4 * |(Q : ℝ)| := by rw [abs_mul]; norm_num
      rw [h4]
      nlinarith [h2.1, h2.2, abs_nonneg (Q : ℝ), sq_nonneg ((M : ℝ))]
    have h8T : |8 * (T : ℝ)| ≤ 32 * (M : ℝ) ^ 3 := by
      have h8 : |8 * (T : ℝ)| = 8 * |(T : ℝ)| := by rw [abs_mul]; norm_num
      rw [h8]
      nlinarith [hT2, sq_nonneg ((M : ℝ))]
    have hS3' : |(S : ℝ)| ^ 3 ≤ 64 * (M : ℝ) ^ 3 := by
      have h3 := pow_le_pow_left₀ (abs_nonneg _) hS2 3
      calc |(S : ℝ)| ^ 3 ≤ (4 * (M : ℝ)) ^ 3 := h3
        _ = 64 * (M : ℝ) ^ 3 := by ring
    have h6SQ : |6 * ((S : ℝ) * (Q : ℝ))| ≤ 96 * (M : ℝ) ^ 3 := by
      have h6 : |6 * ((S : ℝ) * (Q : ℝ))| = 6 * (|(S : ℝ)| * |(Q : ℝ)|) := by
        rw [abs_mul, abs_mul]; norm_num
      rw [h6]
      have hprod : |(S : ℝ)| * |(Q : ℝ)| ≤ (4 * (M : ℝ)) * (4 * (M : ℝ) ^ 2) :=
        mul_le_mul hS2 hQ2 (abs_nonneg _) (by positivity)
      calc 6 * (|(S : ℝ)| * |(Q : ℝ)|) ≤ 6 * ((4 * (M : ℝ)) * (4 * (M : ℝ) ^ 2)) := by
            have : (0:ℝ) < 6 := by norm_num
            exact mul_le_mul_of_nonneg_left hprod this.le
        _ = 96 * (M : ℝ) ^ 3 := by ring
    have hR3 : |(R2 : ℝ)| ≤ 32 * (M : ℝ) ^ 2 := by
      have hcast : (R2 : ℝ) = 4 * (Q : ℝ) - (S : ℝ) ^ 2 := by
        rw [hRdef]; push_cast; ring
      rw [hcast, sub_eq_add_neg]
      have htri : |4 * (Q : ℝ) + -((S : ℝ) ^ 2)| ≤ |4 * (Q : ℝ)| + |-((S : ℝ) ^ 2)| :=
        abs_add_le _ _
      have h2 : |((S : ℝ) ^ 2)| = (S : ℝ) ^ 2 := abs_of_nonneg (by positivity)
      rw [abs_neg, h2] at htri
      linarith [htri, h4Q, hSsq]
    have hK3 : |(K : ℝ)| ≤ 200 * (M : ℝ) ^ 3 := by
      have hcast : (K : ℝ) = 8 * (T : ℝ) - 6 * ((S : ℝ) * (Q : ℝ)) + (S : ℝ) ^ 3 := by
        rw [hKdef]; push_cast; ring
      rw [hcast, sub_eq_add_neg]
      have htri : |8 * (T : ℝ) + -(6 * ((S : ℝ) * (Q : ℝ))) + (S : ℝ) ^ 3|
          ≤ |8 * (T : ℝ) + -(6 * ((S : ℝ) * (Q : ℝ)))| + |(S : ℝ) ^ 3| := abs_add_le _ _
      have htri2 : |8 * (T : ℝ) + -(6 * ((S : ℝ) * (Q : ℝ)))|
          ≤ |8 * (T : ℝ)| + |6 * ((S : ℝ) * (Q : ℝ))| := by
        have h := abs_add_le (8 * (T : ℝ)) (-(6 * ((S : ℝ) * (Q : ℝ))))
        rw [abs_neg] at h
        exact h
      have habs3 : |((S : ℝ) ^ 3)| ≤ 64 * (M : ℝ) ^ 3 := by
        rw [abs_pow]; exact hS3'
      rw [abs_pow] at htri
      linarith [htri, htri2, h8T, h6SQ, habs3, hM3]
    -- divisor bounds
    have hτK : (K.natAbs.divisors.card : ℝ) ≤ Cτ * ((200 : ℝ) ^ δ * (M : ℝ) ^ ε) := by
      rcases eq_or_ne K 0 with h0 | h0
      · rw [h0]
        simp only [Int.natAbs_zero, Nat.divisors_zero, Nat.cast_zero]
        exact le_of_lt (by positivity : (0:ℝ) < Cτ * ((200 : ℝ) ^ δ * (M : ℝ) ^ ε))
      · have hge : 1 ≤ K.natAbs := by
          have hp := Int.natAbs_pos.mpr h0
          omega
        have h1 := hCτ K.natAbs hge
        have h2 : (K.natAbs : ℝ) ≤ 200 * (M : ℝ) ^ 3 := by
          rw [natAbs_cast_real]; exact hK3
        have h3 : (K.natAbs : ℝ) ^ δ ≤ (200 * (M : ℝ) ^ 3) ^ δ :=
          Real.rpow_le_rpow (by positivity) h2 hδ.le
        have h4 : (200 * (M : ℝ) ^ 3) ^ δ = (200 : ℝ) ^ δ * (M : ℝ) ^ ε := by
          rw [Real.mul_rpow (by norm_num) (by positivity)]
          congr 1
          rw [← Real.rpow_natCast (x := (M : ℝ)) (n := 3), ← Real.rpow_mul hM0]
          have h3n : ((3 : ℕ) : ℝ) = (3 : ℝ) := by norm_num
          rw [h3n, h3δ]
        calc (K.natAbs.divisors.card : ℝ) ≤ Cτ * (K.natAbs : ℝ) ^ δ := h1
          _ ≤ Cτ * (200 * (M : ℝ) ^ 3) ^ δ := mul_le_mul_of_nonneg_left h3 hCτpos.le
          _ = Cτ * ((200 : ℝ) ^ δ * (M : ℝ) ^ ε) := by rw [h4]
    have hτR : (R2.natAbs.divisors.card : ℝ) ≤ Cτ * ((40 : ℝ) ^ δ * (M : ℝ) ^ ε) := by
      rcases eq_or_ne R2 0 with h0 | h0
      · rw [h0]
        simp only [Int.natAbs_zero, Nat.divisors_zero, Nat.cast_zero]
        exact le_of_lt (by positivity : (0:ℝ) < Cτ * ((40 : ℝ) ^ δ * (M : ℝ) ^ ε))
      · have hge : 1 ≤ R2.natAbs := by
          have hp := Int.natAbs_pos.mpr h0
          omega
        have h1 := hCτ R2.natAbs hge
        have h2 : (R2.natAbs : ℝ) ≤ 40 * (M : ℝ) ^ 2 := by
          rw [natAbs_cast_real]; linarith [hR3, hM2]
        have h3 : (R2.natAbs : ℝ) ^ δ ≤ (40 * (M : ℝ) ^ 2) ^ δ :=
          Real.rpow_le_rpow (by positivity) h2 hδ.le
        have h4 : (40 * (M : ℝ) ^ 2) ^ δ = (40 : ℝ) ^ δ * (M : ℝ) ^ (2 * δ) := by
          rw [Real.mul_rpow (by norm_num) (by positivity)]
          congr 1
          rw [← Real.rpow_natCast (x := (M : ℝ)) (n := 2), ← Real.rpow_mul hM0]
          have h2n : ((2 : ℕ) : ℝ) = (2 : ℝ) := by norm_num
          rw [h2n]
        have h5 : (M : ℝ) ^ (2 * δ) ≤ (M : ℝ) ^ ε :=
          Real.rpow_le_rpow_of_exponent_le hM1 h2δ
        have h6 : (40 : ℝ) ^ δ * (M : ℝ) ^ (2 * δ) ≤ (40 : ℝ) ^ δ * (M : ℝ) ^ ε := by
          have hp : (0:ℝ) ≤ (40 : ℝ) ^ δ := by positivity
          exact mul_le_mul_of_nonneg_left h5 hp
        calc (R2.natAbs.divisors.card : ℝ) ≤ Cτ * (R2.natAbs : ℝ) ^ δ := h1
          _ ≤ Cτ * (40 * (M : ℝ) ^ 2) ^ δ := mul_le_mul_of_nonneg_left h3 hCτpos.le
          _ = Cτ * ((40 : ℝ) ^ δ * (M : ℝ) ^ (2 * δ)) := by rw [h4]
          _ ≤ Cτ * ((40 : ℝ) ^ δ * (M : ℝ) ^ ε) := mul_le_mul_of_nonneg_left h6 hCτpos.le
    -- assemble
    have hnat : F.card ≤ 12 * (K.natAbs.divisors.card + R2.natAbs.divisors.card + 1) :=
      fourth_fibre_card_le A S Q T
    have hcast : ((F.card : ℕ) : ℝ)
        ≤ 12 * ((K.natAbs.divisors.card : ℝ)
          + (R2.natAbs.divisors.card : ℝ) + 1) := by
      have hc : ((12 * (K.natAbs.divisors.card + R2.natAbs.divisors.card + 1) : ℕ) : ℝ)
          = 12 * ((K.natAbs.divisors.card : ℝ)
            + (R2.natAbs.divisors.card : ℝ) + 1) := by push_cast; ring
      calc ((F.card : ℕ) : ℝ)
          ≤ ((12 * (K.natAbs.divisors.card + R2.natAbs.divisors.card + 1) : ℕ) : ℝ) :=
            Nat.cast_le.mpr hnat
        _ = 12 * ((K.natAbs.divisors.card : ℝ)
            + (R2.natAbs.divisors.card : ℝ) + 1) := hc
    have hmid : 12 * ((K.natAbs.divisors.card : ℝ)
          + (R2.natAbs.divisors.card : ℝ) + 1)
        ≤ 12 * (Cτ * ((200 : ℝ) ^ δ * (M : ℝ) ^ ε)
          + Cτ * ((40 : ℝ) ^ δ * (M : ℝ) ^ ε) + 1) := by
      linarith [hτK, hτR]
    have hfin : 12 * (Cτ * ((200 : ℝ) ^ δ * (M : ℝ) ^ ε)
          + Cτ * ((40 : ℝ) ^ δ * (M : ℝ) ^ ε) + 1)
        ≤ 12 * (Cτ * (200 : ℝ) ^ δ + Cτ * (40 : ℝ) ^ δ + 1) * (M : ℝ) ^ ε := by
      have hA : (0:ℝ) ≤ Cτ * (200 : ℝ) ^ δ := by positivity
      have hB : (0:ℝ) ≤ Cτ * (40 : ℝ) ^ δ := by positivity
      have hMe : (1:ℝ) ≤ (M : ℝ) ^ ε := hMeps
      nlinarith [hA, hB, hMe]
    exact le_trans hcast (le_trans hmid hfin)

/-! ### 6-difference rectangles (#5737 §2) -/

/-- The set `V = {x³ - y³ : x, y ∈ A, x ≠ y}` of nontrivial differences of cubes. -/
def cubeDiffs (A : Finset ℤ) : Finset ℤ :=
  ((A.product A).filter (fun p : ℤ × ℤ => p.1 ≠ p.2)).image (fun p : ℤ × ℤ => p.1 ^ 3 - p.2 ^ 3)

/-- The 6-difference rectangle set
`{(z,h,k) ∈ V³ : z - h ∈ V, z + k ∈ V, z - h + k ∈ V}`. -/
def rectSet (V : Finset ℤ) : Finset ((ℤ × ℤ) × ℤ) :=
  ((V ×ˢ V) ×ˢ V).filter (fun q : (ℤ × ℤ) × ℤ =>
      (q.1.1 - q.1.2) ∈ V ∧ (q.1.1 + q.2) ∈ V ∧ (q.1.1 - q.1.2 + q.2) ∈ V)

/-- The 6-difference rectangle count `𝒬(V)`. -/
def rectCount (V : Finset ℤ) : ℕ := (rectSet V).card

/-- Membership in the rectangle set, unfolded. -/
theorem mem_rectSet {V : Finset ℤ} {q : (ℤ × ℤ) × ℤ} :
    q ∈ rectSet V ↔
      (q.1.1 ∈ V ∧ q.1.2 ∈ V ∧ q.2 ∈ V
        ∧ (q.1.1 - q.1.2) ∈ V ∧ (q.1.1 + q.2) ∈ V ∧ (q.1.1 - q.1.2 + q.2) ∈ V) := by
  unfold rectSet
  simp only [Finset.mem_filter, Finset.mem_product]
  tauto

/-- Every element of `V` is a difference of two cubes with distinct entries of `A`. -/
theorem mem_cubeDiffs {A : Finset ℤ} {v : ℤ} (hv : v ∈ cubeDiffs A) :
    ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ a ^ 3 - b ^ 3 = v := by
  unfold cubeDiffs at hv
  obtain ⟨p, hp, hpe⟩ := Finset.mem_image.mp hv
  obtain ⟨hpmem, hpne⟩ := Finset.mem_filter.mp hp
  exact ⟨p.1, (Finset.mem_product.mp hpmem).1, p.2, (Finset.mem_product.mp hpmem).2,
    hpne, hpe⟩

/-- `V` has at most `|A|²` elements. -/
theorem cubeDiffs_card_le (A : Finset ℤ) : (cubeDiffs A).card ≤ A.card ^ 2 := by
  unfold cubeDiffs
  calc (((A.product A).filter (fun p : ℤ × ℤ => p.1 ≠ p.2)).image
        (fun p : ℤ × ℤ => p.1 ^ 3 - p.2 ^ 3)).card
      ≤ ((A.product A).filter (fun p : ℤ × ℤ => p.1 ≠ p.2)).card := Finset.card_image_le
    _ ≤ (A.product A).card := Finset.card_filter_le _ _
    _ = A.card ^ 2 := by
        rw [show (A.product A).card = A.card * A.card from Finset.card_product A A]
        ring

/-- Trivial bound `𝒬(V) ≤ |V|³`. -/
theorem rectCount_le_cube (V : Finset ℤ) : rectCount V ≤ V.card ^ 3 := by
  unfold rectCount rectSet
  refine le_trans (Finset.card_filter_le _ _) ?_
  rw [show ((V ×ˢ V) ×ˢ V).card = (V ×ˢ V).card * V.card
        from Finset.card_product _ _,
      show (V ×ˢ V).card = V.card * V.card from Finset.card_product V V]
  exact Nat.le_of_eq (by ring)

/-- The value `x³ - y³` of a chord `(x, y)`. -/
def chordVal (c : ℤ × ℤ) : ℤ := c.1 ^ 3 - c.2 ^ 3

/-- A canonical chord representing a member of `V`. -/
noncomputable def chordAt (A : Finset ℤ) (v : ℤ) (hv : v ∈ cubeDiffs A) : ℤ × ℤ :=
  ((mem_cubeDiffs hv).choose, (mem_cubeDiffs hv).choose_spec.2.choose)

/-- The canonical chord uses distinct entries of `A`. -/
theorem chordAt_ne (A : Finset ℤ) (v : ℤ) (hv : v ∈ cubeDiffs A) :
    (chordAt A v hv).1 ≠ (chordAt A v hv).2 :=
  (mem_cubeDiffs hv).choose_spec.2.choose_spec.2.1

/-- The canonical chord realises its value. -/
theorem chordAt_val (A : Finset ℤ) (v : ℤ) (hv : v ∈ cubeDiffs A) :
    chordVal (chordAt A v hv) = v :=
  (mem_cubeDiffs hv).choose_spec.2.choose_spec.2.2

/-- The canonical chord lies in `A × A` (with distinct entries). -/
theorem chordAt_mem (A : Finset ℤ) (v : ℤ) (hv : v ∈ cubeDiffs A) :
    chordAt A v hv ∈ (A.product A).filter (fun p : ℤ × ℤ => p.1 ≠ p.2) := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, chordAt_ne A v hv⟩
  · exact (mem_cubeDiffs hv).choose_spec.1
  · exact (mem_cubeDiffs hv).choose_spec.2.choose_spec.1

/-- Six chord witnesses satisfying the three rectangle relations. -/
noncomputable def witnessSet (A : Finset ℤ) : Finset (Fin 6 → ℤ × ℤ) :=
  (Fintype.piFinset (fun _ : Fin 6 => (A.product A).filter (fun p : ℤ × ℤ => p.1 ≠ p.2))).filter
    (fun c => chordVal (c 3) = chordVal (c 0) - chordVal (c 1)
      ∧ chordVal (c 4) = chordVal (c 0) + chordVal (c 2)
      ∧ chordVal (c 5) = chordVal (c 0) - chordVal (c 1) + chordVal (c 2))

/-- The six chords attached to a rectangle triple. -/
noncomputable def rectWitness (A : Finset ℤ) (q : (ℤ × ℤ) × ℤ) : Fin 6 → ℤ × ℤ :=
  if h : q.1.1 ∈ cubeDiffs A ∧ q.1.2 ∈ cubeDiffs A ∧ q.2 ∈ cubeDiffs A
      ∧ (q.1.1 - q.1.2) ∈ cubeDiffs A ∧ (q.1.1 + q.2) ∈ cubeDiffs A
      ∧ (q.1.1 - q.1.2 + q.2) ∈ cubeDiffs A then
    ![chordAt A q.1.1 h.1, chordAt A q.1.2 h.2.1, chordAt A q.2 h.2.2.1,
      chordAt A (q.1.1 - q.1.2) h.2.2.2.1, chordAt A (q.1.1 + q.2) h.2.2.2.2.1,
      chordAt A (q.1.1 - q.1.2 + q.2) h.2.2.2.2.2]
  else ![((0, 0) : ℤ × ℤ), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

/-- **Witness lifting.** Every rectangle triple with all six values in `V` yields a member of
`witnessSet`; the assignment is injective because the chords determine the values. -/
theorem rectCount_le_witness (A : Finset ℤ) :
    rectCount (cubeDiffs A) ≤ (witnessSet A).card := by
  have hval : ∀ (q : (ℤ × ℤ) × ℤ) (h1 : q.1.1 ∈ cubeDiffs A) (h2 : q.1.2 ∈ cubeDiffs A)
      (h3 : q.2 ∈ cubeDiffs A) (h4 : (q.1.1 - q.1.2) ∈ cubeDiffs A)
      (h5 : (q.1.1 + q.2) ∈ cubeDiffs A) (h6 : (q.1.1 - q.1.2 + q.2) ∈ cubeDiffs A),
      rectWitness A q
        = ![chordAt A q.1.1 h1, chordAt A q.1.2 h2, chordAt A q.2 h3,
            chordAt A (q.1.1 - q.1.2) h4, chordAt A (q.1.1 + q.2) h5,
            chordAt A (q.1.1 - q.1.2 + q.2) h6] := by
    intro q h1 h2 h3 h4 h5 h6
    unfold rectWitness
    exact dif_pos ⟨h1, h2, h3, h4, h5, h6⟩
  have hmaps : ∀ q ∈ rectSet (cubeDiffs A), rectWitness A q ∈ witnessSet A := by
    intro q hq
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := mem_rectSet.mp hq
    rw [hval q h1 h2 h3 h4 h5 h6]
    refine Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩
    · refine Fintype.mem_piFinset.mpr ?_
      intro i
      fin_cases i
      · exact chordAt_mem A q.1.1 h1
      · exact chordAt_mem A q.1.2 h2
      · exact chordAt_mem A q.2 h3
      · exact chordAt_mem A (q.1.1 - q.1.2) h4
      · exact chordAt_mem A (q.1.1 + q.2) h5
      · exact chordAt_mem A (q.1.1 - q.1.2 + q.2) h6
    · simp [chordAt_val]
    · simp [chordAt_val]
    · simp [chordAt_val]
  have hinj : ∀ q ∈ rectSet (cubeDiffs A), ∀ q' ∈ rectSet (cubeDiffs A),
      rectWitness A q = rectWitness A q' → q = q' := by
    intro q hq q' hq' he
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := mem_rectSet.mp hq
    obtain ⟨h1', h2', h3', h4', h5', h6'⟩ := mem_rectSet.mp hq'
    rw [hval q h1 h2 h3 h4 h5 h6, hval q' h1' h2' h3' h4' h5' h6'] at he
    have e0 : q.1.1 = q'.1.1 := by
      have := congrArg (fun c : Fin 6 → ℤ × ℤ => chordVal (c 0)) he
      simpa [chordAt_val] using this
    have e1 : q.1.2 = q'.1.2 := by
      have := congrArg (fun c : Fin 6 → ℤ × ℤ => chordVal (c 1)) he
      simpa [chordAt_val] using this
    have e2 : q.2 = q'.2 := by
      have := congrArg (fun c : Fin 6 → ℤ × ℤ => chordVal (c 2)) he
      simpa [chordAt_val] using this
    exact Prod.ext (Prod.ext e0 e1) e2
  exact Finset.card_le_card_of_injOn (rectWitness A) hmaps hinj

/-- The twelve endpoints of six chords. -/
def ends (c : Fin 6 → ℤ × ℤ) : Finset ℤ :=
  (Finset.univ.image (fun i : Fin 6 => (c i).1)) ∪ (Finset.univ.image (fun i : Fin 6 => (c i).2))

/-- All twelve endpoints are pairwise distinct. -/
def IsDistinct (c : Fin 6 → ℤ × ℤ) : Prop := (ends c).card = 12

instance (c : Fin 6 → ℤ × ℤ) : Decidable (IsDistinct c) := by
  unfold IsDistinct
  infer_instance

/-- At most twelve endpoints. -/
theorem ends_card_le (c : Fin 6 → ℤ × ℤ) : (ends c).card ≤ 12 := by
  have h1 : (Finset.univ.image (fun i : Fin 6 => (c i).1)).card ≤ 6 := by
    calc (Finset.univ.image (fun i : Fin 6 => (c i).1)).card ≤ (Finset.univ : Finset (Fin 6)).card :=
          Finset.card_image_le
      _ = 6 := by simp
  have h2 : (Finset.univ.image (fun i : Fin 6 => (c i).2)).card ≤ 6 := by
    calc (Finset.univ.image (fun i : Fin 6 => (c i).2)).card ≤ (Finset.univ : Finset (Fin 6)).card :=
          Finset.card_image_le
      _ = 6 := by simp
  unfold ends
  calc ((Finset.univ.image (fun i : Fin 6 => (c i).1))
        ∪ (Finset.univ.image (fun i : Fin 6 => (c i).2))).card
      ≤ (Finset.univ.image (fun i : Fin 6 => (c i).1)).card
        + (Finset.univ.image (fun i : Fin 6 => (c i).2)).card := Finset.card_union_le _ _
    _ ≤ 12 := by omega

/-- The distinct-endpoint part of the witness set (the open core of #5737 §4). -/
noncomputable def witnessDistinct (A : Finset ℤ) : Finset (Fin 6 → ℤ × ℤ) :=
  (witnessSet A).filter IsDistinct

/-- The overlapping-endpoint part of the witness set (bounded by `60 N^5` in #5737 §3). -/
noncomputable def witnessOverlap (A : Finset ℤ) : Finset (Fin 6 → ℤ × ℤ) :=
  (witnessSet A).filter (fun c => ¬ IsDistinct c)

/-- **Splitting the witness set.** The rectangle witnesses split into the distinct-endpoint
core and the overlapping part. -/
theorem witnessSet_card_le_split (A : Finset ℤ) :
    (witnessSet A).card ≤ (witnessDistinct A).card + (witnessOverlap A).card := by
  have hcover : witnessSet A ⊆ witnessDistinct A ∪ witnessOverlap A := by
    intro c hc
    by_cases h : IsDistinct c
    · exact Finset.mem_union_left _ (show c ∈ witnessDistinct A from Finset.mem_filter.mpr ⟨hc, h⟩)
    · exact Finset.mem_union_right _ (show c ∈ witnessOverlap A from Finset.mem_filter.mpr ⟨hc, h⟩)
  calc (witnessSet A).card ≤ (witnessDistinct A ∪ witnessOverlap A).card :=
        Finset.card_le_card hcover
    _ ≤ (witnessDistinct A).card + (witnessOverlap A).card := Finset.card_union_le _ _

/-! ### The fourth moment of cubic sums (#5737 §2) -/

/-- Sum of cubes of a quadruple. -/
def cubeSum (x : Fin 4 → ℤ) : ℤ := x 0 ^ 3 + x 1 ^ 3 + x 2 ^ 3 + x 3 ^ 3

/-- The quadruples drawn from `A`. -/
def quadBox (A : Finset ℤ) : Finset (Fin 4 → ℤ) := Fintype.piFinset (fun _ : Fin 4 => A)

/-- The number of quadruples of `A` whose cubes sum to `v`. -/
def r4 (A : Finset ℤ) (v : ℤ) : ℕ := ((quadBox A).filter (fun x => cubeSum x = v)).card

/-- The fourth moment `E₄ = #{(x,y) ∈ A⁴ × A⁴ : Σx³ = Σy³}`. -/
def E4 (A : Finset ℤ) : ℕ :=
  ((quadBox A ×ˢ quadBox A).filter (fun p : (Fin 4 → ℤ) × (Fin 4 → ℤ) =>
    cubeSum p.1 = cubeSum p.2)).card

/-- The set of attainable cube sums. -/
def sumImage (A : Finset ℤ) : Finset ℤ := (quadBox A).image cubeSum

/-- **Moment identity** `E₄ = Σ_v r₄(v)²`. -/
theorem E4_eq_sum_r4 (A : Finset ℤ) :
    E4 A = ∑ v ∈ sumImage A, (r4 A v) ^ 2 := by
  unfold E4
  rw [Finset.card_eq_sum_card_fiberwise (f := fun p : (Fin 4 → ℤ) × (Fin 4 → ℤ) => cubeSum p.1)
    (t := sumImage A) (fun p hp => ?_)]
  · refine Finset.sum_congr rfl ?_
    intro v hv
    have hfib : (((quadBox A ×ˢ quadBox A).filter
        (fun p : (Fin 4 → ℤ) × (Fin 4 → ℤ) => cubeSum p.1 = cubeSum p.2)).filter
        (fun p : (Fin 4 → ℤ) × (Fin 4 → ℤ) => cubeSum p.1 = v))
        = ((quadBox A).filter (fun x => cubeSum x = v))
          ×ˢ ((quadBox A).filter (fun x => cubeSum x = v)) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_product]
      constructor
      · intro h
        obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
        exact ⟨⟨h1, h4⟩, ⟨h2, h3.symm.trans h4⟩⟩
      · intro h
        obtain ⟨⟨h1, h4⟩, ⟨h2, h3⟩⟩ := h
        exact ⟨⟨⟨h1, h2⟩, h4.trans h3.symm⟩, h4⟩
    rw [hfib, show (((quadBox A).filter (fun x => cubeSum x = v))
        ×ˢ ((quadBox A).filter (fun x => cubeSum x = v))).card
        = ((quadBox A).filter (fun x => cubeSum x = v)).card
          * ((quadBox A).filter (fun x => cubeSum x = v)).card
        from Finset.card_product _ _]
    unfold r4
    ring
  · -- the fibre lies in `sumImage`
    unfold sumImage
    exact Finset.mem_image_of_mem cubeSum (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1

/-- **Interpolation inequality** `(Σ a²)² ≤ (Σ a)(Σ a³)`, from the nonnegativity of
`Σ_{v,w} a_v a_w (a_v - a_w)²`. -/
theorem sum_sq_sq_le {α : Type*} [DecidableEq α] (s : Finset α) (a : α → ℕ) :
    (∑ v ∈ s, (a v : ℝ) ^ 2) ^ 2
      ≤ (∑ v ∈ s, (a v : ℝ)) * (∑ v ∈ s, (a v : ℝ) ^ 3) := by
  have hnn : 0 ≤ ∑ v ∈ s, ∑ w ∈ s, (a v : ℝ) * (a w : ℝ) * ((a v : ℝ) - (a w : ℝ)) ^ 2 := by
    refine Finset.sum_nonneg (fun v _ => Finset.sum_nonneg (fun w _ => ?_))
    have h1 : (0:ℝ) ≤ ((a v : ℝ) - (a w : ℝ)) ^ 2 := sq_nonneg _
    have h2 : (0:ℝ) ≤ (a v : ℝ) * (a w : ℝ) := by positivity
    nlinarith [h1, h2]
  have hexp : ∑ v ∈ s, ∑ w ∈ s, (a v : ℝ) * (a w : ℝ) * ((a v : ℝ) - (a w : ℝ)) ^ 2
      = 2 * ((∑ v ∈ s, (a v : ℝ)) * (∑ v ∈ s, (a v : ℝ) ^ 3)
        - (∑ v ∈ s, (a v : ℝ) ^ 2) ^ 2) := by
    have hpt : ∀ v ∈ s, ∀ w ∈ s, (a v : ℝ) * (a w : ℝ) * ((a v : ℝ) - (a w : ℝ)) ^ 2
        = (a v : ℝ) ^ 3 * (a w : ℝ) + (a v : ℝ) * (a w : ℝ) ^ 3
          - 2 * ((a v : ℝ) ^ 2 * (a w : ℝ) ^ 2) := by
      intro v _ w _
      ring
    have h1 : ∑ v ∈ s, ∑ w ∈ s, ((a v : ℝ) ^ 3 * (a w : ℝ))
        = (∑ v ∈ s, (a v : ℝ) ^ 3) * (∑ w ∈ s, (a w : ℝ)) := by
      rw [Finset.sum_mul_sum]
    have h2 : ∑ v ∈ s, ∑ w ∈ s, ((a v : ℝ) * (a w : ℝ) ^ 3)
        = (∑ v ∈ s, (a v : ℝ)) * (∑ w ∈ s, (a w : ℝ) ^ 3) := by
      rw [Finset.sum_mul_sum]
    have h3 : ∑ v ∈ s, ∑ w ∈ s, ((a v : ℝ) ^ 2 * (a w : ℝ) ^ 2)
        = (∑ v ∈ s, (a v : ℝ) ^ 2) * (∑ w ∈ s, (a w : ℝ) ^ 2) := by
      rw [Finset.sum_mul_sum]
    have hsplit : ∀ v ∈ s, ∑ w ∈ s, ((a v : ℝ) ^ 3 * (a w : ℝ) + (a v : ℝ) * (a w : ℝ) ^ 3
          - 2 * ((a v : ℝ) ^ 2 * (a w : ℝ) ^ 2))
        = (∑ w ∈ s, (a v : ℝ) ^ 3 * (a w : ℝ)) + (∑ w ∈ s, (a v : ℝ) * (a w : ℝ) ^ 3)
          - 2 * (∑ w ∈ s, (a v : ℝ) ^ 2 * (a w : ℝ) ^ 2) := by
      intro v _
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
    calc ∑ v ∈ s, ∑ w ∈ s, (a v : ℝ) * (a w : ℝ) * ((a v : ℝ) - (a w : ℝ)) ^ 2
        = ∑ v ∈ s, ∑ w ∈ s, ((a v : ℝ) ^ 3 * (a w : ℝ) + (a v : ℝ) * (a w : ℝ) ^ 3
            - 2 * ((a v : ℝ) ^ 2 * (a w : ℝ) ^ 2)) :=
          Finset.sum_congr rfl (fun v hv => Finset.sum_congr rfl (fun w hw => hpt v hv w hw))
      _ = ∑ v ∈ s, ((∑ w ∈ s, (a v : ℝ) ^ 3 * (a w : ℝ))
            + (∑ w ∈ s, (a v : ℝ) * (a w : ℝ) ^ 3)
            - 2 * (∑ w ∈ s, (a v : ℝ) ^ 2 * (a w : ℝ) ^ 2)) :=
          Finset.sum_congr rfl (fun v hv => hsplit v hv)
      _ = (∑ v ∈ s, ∑ w ∈ s, ((a v : ℝ) ^ 3 * (a w : ℝ)))
            + (∑ v ∈ s, ∑ w ∈ s, ((a v : ℝ) * (a w : ℝ) ^ 3))
            - 2 * (∑ v ∈ s, ∑ w ∈ s, ((a v : ℝ) ^ 2 * (a w : ℝ) ^ 2)) := by
          rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
      _ = (∑ v ∈ s, (a v : ℝ) ^ 3) * (∑ w ∈ s, (a w : ℝ))
            + (∑ v ∈ s, (a v : ℝ)) * (∑ w ∈ s, (a w : ℝ) ^ 3)
            - 2 * ((∑ v ∈ s, (a v : ℝ) ^ 2) * (∑ w ∈ s, (a w : ℝ) ^ 2)) := by
          rw [h1, h2, h3]
      _ = 2 * ((∑ v ∈ s, (a v : ℝ)) * (∑ v ∈ s, (a v : ℝ) ^ 3)
        - (∑ v ∈ s, (a v : ℝ) ^ 2) ^ 2) := by
          rw [Finset.sum_congr rfl (fun v _ => rfl)]
          ring
  linarith [hnn, hexp]

/-- The total number of quadruples is the sum of the fibre sizes. -/
theorem sum_r4_eq (A : Finset ℤ) :
    ∑ v ∈ sumImage A, r4 A v = (quadBox A).card := by
  unfold r4 sumImage
  rw [← Finset.card_eq_sum_card_fiberwise (f := fun x : Fin 4 → ℤ => cubeSum x)
    (t := (quadBox A).image cubeSum) (fun x hx => Finset.mem_image_of_mem cubeSum hx)]

/-- **First Cauchy–Schwarz step**: `E₄² ≤ |A|⁴ · Σ_v r₄(v)³`. -/
theorem E4_sq_le (A : Finset ℤ) :
    (E4 A : ℝ) ^ 2
      ≤ ((quadBox A).card : ℝ) * ∑ v ∈ sumImage A, (r4 A v : ℝ) ^ 3 := by
  have hE : (E4 A : ℝ) = ∑ v ∈ sumImage A, (r4 A v : ℝ) ^ 2 := by
    rw [E4_eq_sum_r4]
    push_cast
    ring
  have hsum : (∑ v ∈ sumImage A, (r4 A v : ℝ)) = ((quadBox A).card : ℝ) := by
    have := sum_r4_eq A
    exact_mod_cast this
  rw [hE]
  calc (∑ v ∈ sumImage A, (r4 A v : ℝ) ^ 2) ^ 2
      ≤ (∑ v ∈ sumImage A, (r4 A v : ℝ)) * (∑ v ∈ sumImage A, (r4 A v : ℝ) ^ 3) :=
        sum_sq_sq_le (sumImage A) (fun v => r4 A v)
    _ = ((quadBox A).card : ℝ) * (∑ v ∈ sumImage A, (r4 A v : ℝ) ^ 3) := by rw [hsum]

/-- The 3-fold collision count `#{(x,y,z) ∈ (A⁴)³ : Σx³ = Σy³ = Σz³}`. -/
def tripleCollisions (A : Finset ℤ) : ℕ :=
  (((quadBox A ×ˢ quadBox A) ×ˢ quadBox A).filter
    (fun q : ((Fin 4 → ℤ) × (Fin 4 → ℤ)) × (Fin 4 → ℤ) =>
      cubeSum q.1.1 = cubeSum q.1.2 ∧ cubeSum q.1.2 = cubeSum q.2)).card

/-- **Step 3 (unpacking).** The third power sum counts triple collisions. -/
theorem sum_r4_cube_eq (A : Finset ℤ) :
    ∑ v ∈ sumImage A, (r4 A v) ^ 3 = tripleCollisions A := by
  unfold tripleCollisions r4
  refine Eq.symm ?_
  have hcard := Finset.card_eq_sum_card_fiberwise
    (s := ((quadBox A ×ˢ quadBox A) ×ˢ quadBox A).filter
      (fun q : ((Fin 4 → ℤ) × (Fin 4 → ℤ)) × (Fin 4 → ℤ) =>
        cubeSum q.1.1 = cubeSum q.1.2 ∧ cubeSum q.1.2 = cubeSum q.2))
    (f := fun q : ((Fin 4 → ℤ) × (Fin 4 → ℤ)) × (Fin 4 → ℤ) => cubeSum q.1.1)
    (t := sumImage A)
    (fun q hq => Finset.mem_image_of_mem cubeSum
      (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1).1)
  rw [hcard]
  refine Finset.sum_congr rfl (fun v hv => ?_)
  have hfib : ((((quadBox A ×ˢ quadBox A) ×ˢ quadBox A).filter
      (fun q : ((Fin 4 → ℤ) × (Fin 4 → ℤ)) × (Fin 4 → ℤ) =>
        cubeSum q.1.1 = cubeSum q.1.2 ∧ cubeSum q.1.2 = cubeSum q.2)).filter
      (fun q : ((Fin 4 → ℤ) × (Fin 4 → ℤ)) × (Fin 4 → ℤ) => cubeSum q.1.1 = v))
      = (((quadBox A).filter (fun x => cubeSum x = v))
          ×ˢ ((quadBox A).filter (fun x => cubeSum x = v)))
        ×ˢ ((quadBox A).filter (fun x => cubeSum x = v)) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_product]
    constructor
    · intro h
      obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, ⟨h4a, h4b⟩⟩, h5⟩ := h
      exact ⟨⟨⟨h1, h5⟩, ⟨h2, h4a.symm.trans h5⟩⟩, ⟨h3, h4b.symm.trans (h4a.symm.trans h5)⟩⟩
    · intro h
      obtain ⟨⟨⟨h1, h5⟩, ⟨h2, h6⟩⟩, ⟨h3, h7⟩⟩ := h
      exact ⟨⟨⟨⟨h1, h2⟩, h3⟩, ⟨h5.trans h6.symm, h6.trans h7.symm⟩⟩, h5⟩
  rw [hfib]
  rw [show (((((quadBox A).filter (fun x => cubeSum x = v))
        ×ˢ ((quadBox A).filter (fun x => cubeSum x = v)))
      ×ˢ ((quadBox A).filter (fun x => cubeSum x = v))).card)
      = (((quadBox A).filter (fun x => cubeSum x = v))
          ×ˢ ((quadBox A).filter (fun x => cubeSum x = v))).card
        * ((quadBox A).filter (fun x => cubeSum x = v)).card
      from Finset.card_product _ _]
  rw [show (((quadBox A).filter (fun x => cubeSum x = v))
        ×ˢ ((quadBox A).filter (fun x => cubeSum x = v))).card
      = ((quadBox A).filter (fun x => cubeSum x = v)).card
        * ((quadBox A).filter (fun x => cubeSum x = v)).card
      from Finset.card_product _ _]
  ring

/-! ### Two-fold sums: the convolution form of `r₄` -/

/-- Number of *pairs* of `A` whose cubes sum to `t`. -/
def r2 (A : Finset ℤ) (t : ℤ) : ℕ := ((A ×ˢ A).filter (fun p : ℤ × ℤ => p.1 ^ 3 + p.2 ^ 3 = t)).card

/-- Attainable two-fold cube sums. -/
def sumImage2 (A : Finset ℤ) : Finset ℤ := (A ×ˢ A).image (fun p : ℤ × ℤ => p.1 ^ 3 + p.2 ^ 3)

/-- Cube sum of a pair of pairs. -/
def cubeSum4 (q : (ℤ × ℤ) × (ℤ × ℤ)) : ℤ := q.1.1 ^ 3 + q.1.2 ^ 3 + q.2.1 ^ 3 + q.2.2 ^ 3

/-- **Reindexing** `A⁴ ≃ (A × A) × (A × A)` preserves cube-sum fibres. -/
theorem r4_eq_pairCount (A : Finset ℤ) (v : ℤ) :
    r4 A v
      = (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun q : (ℤ × ℤ) × (ℤ × ℤ) => cubeSum4 q = v)).card := by
  unfold r4
  refine Finset.card_bij (fun x _ => ((x 0, x 1), (x 2, x 3))) ?_ ?_ ?_
  · intro x hx
    obtain ⟨hxmem, hxv⟩ := Finset.mem_filter.mp hx
    have hm : ∀ i : Fin 4, x i ∈ A := fun i => by
      have := Fintype.mem_piFinset.mp hxmem i
      simpa using this
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_product.mpr ⟨hm 0, hm 1⟩, Finset.mem_product.mpr ⟨hm 2, hm 3⟩⟩, ?_⟩
    simpa [cubeSum, cubeSum4] using hxv
  · intro x hx y hy hxy
    have e1 : x 0 = y 0 := by
      have := congrArg (fun q : (ℤ × ℤ) × (ℤ × ℤ) => q.1.1) hxy; simpa using this
    have e2 : x 1 = y 1 := by
      have := congrArg (fun q : (ℤ × ℤ) × (ℤ × ℤ) => q.1.2) hxy; simpa using this
    have e3 : x 2 = y 2 := by
      have := congrArg (fun q : (ℤ × ℤ) × (ℤ × ℤ) => q.2.1) hxy; simpa using this
    have e4 : x 3 = y 3 := by
      have := congrArg (fun q : (ℤ × ℤ) × (ℤ × ℤ) => q.2.2) hxy; simpa using this
    funext i
    fin_cases i
    · exact e1
    · exact e2
    · exact e3
    · exact e4
  · intro q hq
    obtain ⟨hqmem, hqv⟩ := Finset.mem_filter.mp hq
    obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hqmem
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hq1
    obtain ⟨hc, hd⟩ := Finset.mem_product.mp hq2
    refine ⟨![q.1.1, q.1.2, q.2.1, q.2.2], ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · refine Fintype.mem_piFinset.mpr ?_
        intro i
        fin_cases i
        · simpa using ha
        · simpa using hb
        · simpa using hc
        · simpa using hd
      · simpa [cubeSum, cubeSum4] using hqv
    · simp

/-! ### The chord multiplicity `r_*` and the rectangle sum (#5737 §2/§4) -/

/-- The chord multiplicity `r_*(v) = #{(x,y) ∈ A² : x ≠ y, x³ - y³ = v}`. -/
def rStar (A : Finset ℤ) (v : ℤ) : ℕ :=
  ((A ×ˢ A).filter (fun p : ℤ × ℤ => p.1 ≠ p.2 ∧ p.1 ^ 3 - p.2 ^ 3 = v)).card

/-- **The rectangle sum**: `Σ_{z,h,k ∈ V} r_*(z) r_*(z-h) r_*(z+k) r_*(z-h+k)`.
This is the object whose `1/3`-power appears in `E₄ ≪ L²N⁴𝒬(V)^{1/3} + LN^{17/3}`: the three
free parameters `(z,h,k)` are exactly what forces Hölder's conjugate exponent `3`. -/
def rectSum (A : Finset ℤ) : ℕ :=
  ∑ z ∈ cubeDiffs A, ∑ h ∈ cubeDiffs A, ∑ k ∈ cubeDiffs A,
    rStar A z * rStar A (z - h) * rStar A (z + k) * rStar A (z - h + k)

/-- Members of `V` have positive chord multiplicity. -/
theorem one_le_rStar {A : Finset ℤ} {v : ℤ} (hv : v ∈ cubeDiffs A) : 1 ≤ rStar A v := by
  obtain ⟨a, ha, b, hb, hne, hval⟩ := mem_cubeDiffs hv
  unfold rStar
  refine Finset.card_pos.mpr ⟨(a, b), ?_⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hne, hval⟩

/-- `r_*` is bounded by the size of the box it is counted in. -/
theorem rStar_le_card (A : Finset ℤ) (v : ℤ) : rStar A v ≤ A.card ^ 2 := by
  unfold rStar
  refine le_trans (Finset.card_filter_le _ _) ?_
  rw [show ((A ×ˢ A).card) = A.card * A.card from Finset.card_product A A]
  exact Nat.le_of_eq (by ring)

/-- `r_*` is bounded by the divisor function: `r_*(v) ≤ 4 τ(|v|)` for `v ≠ 0`. -/
theorem rStar_le_tau (A : Finset ℤ) {v : ℤ} (hv : v ≠ 0) :
    rStar A v ≤ 4 * v.natAbs.divisors.card := by
  unfold rStar
  have h := diff_count_le 1 0 0 0 (by norm_num) A v hv
  refine le_trans (Finset.card_le_card ?_) h
  intro p hp
  obtain ⟨hpmem, -, hpv⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨hpmem, by simpa using hpv⟩

/-- **Same-sum four-endpoint identity** (CMR §3 eq (2)). For a cubic
`P(X) = aX³ + bX² + cX + e` and `w + z = u + v`,
`P(u) + P(v) - P(w) - P(z) = (3a(u+v) + 2b)(u-w)(u-z)`. -/
theorem cubic_same_sum_identity (a b c e u v w z : ℤ) (hwz : w + z = u + v) :
    (a * u ^ 3 + b * u ^ 2 + c * u + e) + (a * v ^ 3 + b * v ^ 2 + c * v + e)
        - ((a * w ^ 3 + b * w ^ 2 + c * w + e) + (a * z ^ 3 + b * z ^ 2 + c * z + e))
      = (3 * a * (u + v) + 2 * b) * (u - w) * (u - z) := by
  have hz : z = u + v - w := by linarith
  subst hz
  ring

/-- **The rectangle count is dominated by the rectangle sum.** Each admissible triple
contributes `1` to the count and at least `1` (a product of positive chord multiplicities) to
the sum. -/
theorem rectCount_le_rectSum (A : Finset ℤ) :
    rectCount (cubeDiffs A) ≤ rectSum A := by
  -- indicator function on triples
  set g : ((ℤ × ℤ) × ℤ) → ℕ := fun q =>
    if (q.1.1 - q.1.2) ∈ cubeDiffs A ∧ (q.1.1 + q.2) ∈ cubeDiffs A
      ∧ (q.1.1 - q.1.2 + q.2) ∈ cubeDiffs A then 1 else 0 with hg
  have hcard : rectCount (cubeDiffs A)
      = ∑ q ∈ (cubeDiffs A ×ˢ cubeDiffs A) ×ˢ cubeDiffs A, g q := by
    unfold rectCount rectSet
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  have hsplit : ∑ q ∈ (cubeDiffs A ×ˢ cubeDiffs A) ×ˢ cubeDiffs A, g q
      = ∑ z ∈ cubeDiffs A, ∑ h ∈ cubeDiffs A, ∑ k ∈ cubeDiffs A, g ((z, h), k) := by
    rw [Finset.sum_product, Finset.sum_product]
  rw [hcard, hsplit]
  unfold rectSum
  refine Finset.sum_le_sum (fun z hz => Finset.sum_le_sum (fun h hh =>
    Finset.sum_le_sum (fun k hk => ?_)))
  by_cases hP : (z - h) ∈ cubeDiffs A ∧ (z + k) ∈ cubeDiffs A
      ∧ (z - h + k) ∈ cubeDiffs A
  · have hgv : g ((z, h), k) = 1 := by
      simp only [hg]
      rw [if_pos hP]
    rw [hgv]
    have h1 : 1 ≤ rStar A z := one_le_rStar hz
    have h2 : 1 ≤ rStar A (z - h) := one_le_rStar hP.1
    have h3 : 1 ≤ rStar A (z + k) := one_le_rStar hP.2.1
    have h4 : 1 ≤ rStar A (z - h + k) := one_le_rStar hP.2.2
    have h12 : 1 ≤ rStar A z * rStar A (z - h) := by
      calc (1 : ℕ) = 1 * 1 := by ring
        _ ≤ rStar A z * rStar A (z - h) := Nat.mul_le_mul h1 h2
    have h34 : 1 ≤ rStar A (z + k) * rStar A (z - h + k) := by
      calc (1 : ℕ) = 1 * 1 := by ring
        _ ≤ rStar A (z + k) * rStar A (z - h + k) := Nat.mul_le_mul h3 h4
    calc (1 : ℕ) = 1 * 1 := by ring
      _ ≤ (rStar A z * rStar A (z - h)) * (rStar A (z + k) * rStar A (z - h + k)) :=
          Nat.mul_le_mul h12 h34
      _ = rStar A z * rStar A (z - h) * rStar A (z + k) * rStar A (z - h + k) := by ring
  · have hgv : g ((z, h), k) = 0 := by
      simp only [hg]
      rw [if_neg hP]
    rw [hgv]
    exact Nat.zero_le _

/-- **Interface (not yet derived publicly).** The 6-difference rectangle bound of #5737 §2:
`E₄ ≤ C · (L² N⁴ 𝒬(V)^{1/3} + L N^{17/3})`.

The subagent audit of 2026-12-03 established that the two Cauchy–Schwarz steps and the
Hölder step yielding this inequality are **not written down in any public source**: the
inequality occurs only as a conclusion, in #5737 §2 and in the `goldbach-eighth-moment-notes`
README table (row 「6 轮」, theorem D). The closest fully-derived analogue is the HRPC chain in
`CubicMomentResearch@f318a42`, `EXP_GEN3_FINAL_01_Expert4_HRPC.md` theorem 2.1, whose `N^{17/3}`
comes from the `k = 2` degenerate term `H₄²N³r` at `H₄ ≍ N r^{-1/3}`, `r ≍ N²`; its main term
is however `N⁴ L_F^{3/4}`, not `L²N⁴𝒬(V)^{1/3}`.

This `def` records the shape so that everything downstream is machine-checkable once the
missing derivation is supplied. -/
def RectangleBound (A : Finset ℤ) (L : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ (E4 A : ℝ)
      ≤ C * ((L : ℝ) ^ 2 * ((A.card : ℝ) ^ 4
            * (rectCount (cubeDiffs A) : ℝ) ^ ((1 : ℝ) / 3))
          + (L : ℝ) * (A.card : ℝ) ^ ((17 : ℝ) / 3))

/-! ### The D8 reduction skeleton (CMR `01_D8_*.md` §1 + §4 eq (4))

The frozen claim counts the 8-tuples satisfying `F0`–`F6`; CMR §4 relates it to the full
collision count by `0 ≤ E₄ − |𝒱| ≪ M^ε N⁵`. Here we machine-check the set-theoretic half of
that reduction: `𝒱` is contained in the collision set, and the collision set is covered by `𝒱`
together with the six violation classes. The analytic bounds for the violation classes are the
content of CMR §4's table and are recorded below as interfaces. -/
namespace D8

/-- The sum of a cubic `P` over a quadruple. -/
def psum (P : Polynomial ℤ) (x : Fin 4 → ℕ) : ℤ := ∑ i, Polynomial.eval (↑(x i) : ℤ) P

/-- The eight endpoints of a pair of quadruples. -/
def eightEnds (q : (Fin 4 → ℕ) × (Fin 4 → ℕ)) : Finset ℕ :=
  (Finset.univ.image q.1) ∪ (Finset.univ.image q.2)

/-- The box `A⁴`. -/
def boxN (A : Finset ℕ) : Finset (Fin 4 → ℕ) := Fintype.piFinset (fun _ : Fin 4 => A)

/-- `F0`: equal `P`-sums. -/
def F0 (P : Polynomial ℤ) (q : (Fin 4 → ℕ) × (Fin 4 → ℕ)) : Prop := psum P q.1 = psum P q.2

/-- `F1`: the eight endpoints are pairwise distinct. -/
def F1 (q : (Fin 4 → ℕ) × (Fin 4 → ℕ)) : Prop := (eightEnds q).card = 8

/-- `F1'`: the cross-side endpoints differ (`x i ≠ y j` for all `i, j`). -/
def F1cross (q : (Fin 4 → ℕ) × (Fin 4 → ℕ)) : Prop := ∀ i j : Fin 4, q.1 i ≠ q.2 j

/-- `F2`: no cross-side equal pair-sums. -/
def F2 (q : (Fin 4 → ℕ) × (Fin 4 → ℕ)) : Prop :=
  ∀ i j : Fin 4 × Fin 4, i.1 ≠ i.2 → j.1 ≠ j.2 → q.1 i.1 + q.1 i.2 ≠ q.2 j.1 + q.2 j.2

/-- `F3`: no cross-side equal pair-square-sums. -/
def F3 (q : (Fin 4 → ℕ) × (Fin 4 → ℕ)) : Prop :=
  ∀ i j : Fin 4 × Fin 4, i.1 ≠ i.2 → j.1 ≠ j.2 →
    q.1 i.1 ^ 2 + q.1 i.2 ^ 2 ≠ q.2 j.1 ^ 2 + q.2 j.2 ^ 2

/-- `F2`/`F3` together. -/
def F23 (q : (Fin 4 → ℕ) × (Fin 4 → ℕ)) : Prop := F2 q ∧ F3 q

/-- `F4`: total sums differ by more than `2`. -/
def F4 (q : (Fin 4 → ℕ) × (Fin 4 → ℕ)) : Prop :=
  2 < |(∑ i, (↑(q.1 i) : ℤ)) - (∑ i, (↑(q.2 i) : ℤ))|

/-- `F5`: no shifted-sum coincidence. -/
def F5 (q : (Fin 4 → ℕ) × (Fin 4 → ℕ)) : Prop :=
  ∀ i j : Fin 4, (∑ k, (↑(q.1 k) : ℤ)) - (↑(q.1 i) : ℤ)
    ≠ (∑ k, (↑(q.2 k) : ℤ)) - (↑(q.2 j) : ℤ)

/-- `F6`: no doubled-plus-single coincidence, in either direction. -/
def F6 (q : (Fin 4 → ℕ) × (Fin 4 → ℕ)) : Prop :=
  (∀ i j k : Fin 4, (∑ m, (↑(q.1 m) : ℤ)) - (↑(q.1 i) : ℤ)
      ≠ 2 * (↑(q.2 j) : ℤ) + (↑(q.2 k) : ℤ))
    ∧ (∀ i j k : Fin 4, (∑ m, (↑(q.2 m) : ℤ)) - (↑(q.2 i) : ℤ)
      ≠ 2 * (↑(q.1 j) : ℤ) + (↑(q.1 k) : ℤ))

/-- The frozen set `𝒱`: `F0` together with all the non-degeneracy conditions. -/
noncomputable def viSet (A : Finset ℕ) (P : Polynomial ℤ) :
    Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ)) := by
  classical
  exact ((boxN A ×ˢ boxN A).filter (fun q => F0 P q ∧ F1cross q ∧ F23 q ∧ F1 q
    ∧ F4 q ∧ F5 q ∧ F6 q))

/-- The collision set: `F0` only — this is `E₄`. -/
noncomputable def collisionSet (A : Finset ℕ) (P : Polynomial ℤ) :
    Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ)) := by
  classical
  exact ((boxN A ×ˢ boxN A).filter (fun q => F0 P q))

/-- **Lower half of CMR §4 eq (4)**: `𝒱 ⊆ E₄`, i.e. `|𝒱| ≤ E₄`. -/
theorem viSet_subset_collision (A : Finset ℕ) (P : Polynomial ℤ) :
    viSet A P ⊆ collisionSet A P := by
  classical
  intro q hq
  unfold viSet at hq
  obtain ⟨hqmem, h0, -⟩ := Finset.mem_filter.mp hq
  exact Finset.mem_filter.mpr ⟨hqmem, h0⟩

theorem viSet_card_le_collision (A : Finset ℕ) (P : Polynomial ℤ) :
    (viSet A P).card ≤ (collisionSet A P).card :=
  Finset.card_le_card (viSet_subset_collision A P)

/-- The part of the collision set that violates at least one non-degeneracy condition. -/
noncomputable def badSet (A : Finset ℕ) (P : Polynomial ℤ) :
    Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ)) := by
  classical
  exact (collisionSet A P).filter (fun q => ¬(F1cross q ∧ F23 q ∧ F1 q ∧ F4 q ∧ F5 q ∧ F6 q))

/-- **Covering step of CMR §4 eq (4)**: the collision set is `𝒱` together with the bad part. -/
theorem collisionSet_subset (A : Finset ℕ) (P : Polynomial ℤ) :
    collisionSet A P ⊆ viSet A P ∪ badSet A P := by
  classical
  intro q hq
  by_cases h : F1cross q ∧ F23 q ∧ F1 q ∧ F4 q ∧ F5 q ∧ F6 q
  · refine Finset.mem_union_left _ ?_
    unfold viSet
    obtain ⟨hqmem, h0⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨hqmem, h0, h.1, h.2.1, h.2.2.1, h.2.2.2.1,
      h.2.2.2.2.1, h.2.2.2.2.2⟩
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq, h⟩)

/-- **CMR §4 eq (4), set-theoretic form**: `E₄ ≤ |𝒱| + #(bad)`. -/
theorem collision_card_le (A : Finset ℕ) (P : Polynomial ℤ) :
    (collisionSet A P).card ≤ (viSet A P).card + (badSet A P).card := by
  classical
  calc (collisionSet A P).card ≤ (viSet A P ∪ badSet A P).card :=
        Finset.card_le_card (collisionSet_subset A P)
    _ ≤ (viSet A P).card + (badSet A P).card := Finset.card_union_le _ _

/-! #### The six violation classes (CMR §4 table) -/

/-- Violation of `F1'` (a cross-side endpoint coincidence). -/
noncomputable def violCross (A : Finset ℕ) (P : Polynomial ℤ) :
    Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ)) := by
  classical
  exact (collisionSet A P).filter (fun q => ¬ F1cross q)

/-- Violation of `F2`/`F3`. -/
noncomputable def violF23 (A : Finset ℕ) (P : Polynomial ℤ) :
    Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ)) := by
  classical
  exact (collisionSet A P).filter (fun q => ¬ F23 q)

/-- Violation of `F1` (fewer than eight distinct endpoints). -/
noncomputable def violF1 (A : Finset ℕ) (P : Polynomial ℤ) :
    Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ)) := by
  classical
  exact (collisionSet A P).filter (fun q => ¬ F1 q)

/-- Violation of `F4`. -/
noncomputable def violF4 (A : Finset ℕ) (P : Polynomial ℤ) :
    Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ)) := by
  classical
  exact (collisionSet A P).filter (fun q => ¬ F4 q)

/-- Violation of `F5`. -/
noncomputable def violF5 (A : Finset ℕ) (P : Polynomial ℤ) :
    Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ)) := by
  classical
  exact (collisionSet A P).filter (fun q => ¬ F5 q)

/-- Violation of `F6`. -/
noncomputable def violF6 (A : Finset ℕ) (P : Polynomial ℤ) :
    Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ)) := by
  classical
  exact (collisionSet A P).filter (fun q => ¬ F6 q)

/-- The bad set is covered by the six violation classes. -/
theorem badSet_subset_violations (A : Finset ℕ) (P : Polynomial ℤ) :
    badSet A P ⊆ violCross A P ∪ (violF23 A P ∪ (violF1 A P ∪ (violF4 A P ∪
      (violF5 A P ∪ violF6 A P)))) := by
  classical
  intro q hq
  have hcol : q ∈ collisionSet A P := (Finset.mem_filter.mp hq).1
  have hnot : ¬(F1cross q ∧ F23 q ∧ F1 q ∧ F4 q ∧ F5 q ∧ F6 q) := (Finset.mem_filter.mp hq).2
  by_cases h1 : F1cross q
  · by_cases h2 : F23 q
    · by_cases h3 : F1 q
      · by_cases h4 : F4 q
        · by_cases h5 : F5 q
          · have h6 : ¬ F6 q := by
              intro h6
              exact hnot ⟨h1, h2, h3, h4, h5, h6⟩
            exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
              (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hcol, h6⟩)))))
          · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
              (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hcol, h5⟩)))))
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hcol, h4⟩))))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hcol, h3⟩)))
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hcol, h2⟩))
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hcol, h1⟩)

/-- **Cardinality splitting (CMR §4 table, set level).** -/
theorem badSet_card_le (A : Finset ℕ) (P : Polynomial ℤ) :
    (badSet A P).card ≤ (violCross A P).card + (violF23 A P).card + (violF1 A P).card
      + (violF4 A P).card + (violF5 A P).card + (violF6 A P).card := by
  classical
  have h1 := Finset.card_le_card (badSet_subset_violations A P)
  have h2 := Finset.card_union_le (violCross A P) (violF23 A P ∪ (violF1 A P ∪ (violF4 A P ∪
    (violF5 A P ∪ violF6 A P))))
  have h3 := Finset.card_union_le (violF23 A P) (violF1 A P ∪ (violF4 A P ∪ (violF5 A P ∪ violF6 A P)))
  have h4 := Finset.card_union_le (violF1 A P) (violF4 A P ∪ (violF5 A P ∪ violF6 A P))
  have h5 := Finset.card_union_le (violF4 A P) (violF5 A P ∪ violF6 A P)
  have h6 := Finset.card_union_le (violF5 A P) (violF6 A P)
  omega

/-! #### Interfaces for the violation bounds (CMR §4 table) -/

/-- `f` is bounded by `C(ε) M^ε N⁵` uniformly over `A ⊆ [1,M]`. -/
def N5Bound (f : Finset ℕ → Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ))) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ), 2 ≤ M → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 M →
    ((f A).card : ℝ) ≤ C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5

/-- **Interface (CMR §4 table; beyond this point `D8` stays open).** Each of the six violation
classes is `≪_ε M^ε N⁵`. The rows below give the per-row counting argument, and they refer to the
predicates defined in this file, which are **not** always the CMR conditions of the same name:

* `F1` cross-side: one common endpoint (`N` ways) and a `3`-endpoint energy `E₃ ≤ N²E₂` — `N⁵`;
* `F1` same-side: fix the repeated endpoint and use the two-variable value-sum bound — `N⁵`;
* `F2`: `Σ_l c_A(l) c'_A(-l)` via the same-sum identity (CMR eq (2), formalised as
  `cubic_same_sum_identity`) — `N⁴`, valid here because this file's `F2` is the CMR `F2`;
* `F3`: at most `4τ(m)` two-square representations — `N⁴` (our `rStar_le_tau` is the
  corresponding difference-kernel statement), likewise valid because these `F3` agree;
* `F4`: the two-parameter sixth moment `O(M^ηN³)` times the trivial `N²` — `N⁵`;
* `F5`: pin one endpoint on the `y` side, after which the other three `y` carry one ordinary sum
  and one value sum, i.e. a single triple fibre bounded by `tripleFibre_card_le` — `N⁵`;
* `F6`: pin one endpoint on the `y` side; the second one is then forced by the linear relation,
  and the two remaining `y` satisfy one value-sum equation, bounded by `valueSum_card_le` — `N⁵`.

Reported as a warning: the `F4`, `F5` and `F6` of this file are **not** the CMR conditions of the
same names. The CMR `F6` asks for a two-vs-two collision of cubic values, whereas this file's
`F6` is the linear three-vs-two-plus-one relation, so the squared-energy argument used for the
CMR row does not transfer, and CMR §4 eq (4) is likewise not quotable here because its proof
covers only the CMR set. The rows above are therefore settled locally, from fibre bounds already
established in this file, and the `N` factor from pinning one endpoint is sharp for this shape.

Machine-checking these rows is the remaining analytic work; this `def` records exactly what is
missing, so that the reduction below is unconditional in its combinatorics. -/
def D8ViolationBound (P : Polynomial ℤ) : Prop :=
  N5Bound (fun A => violCross A P) ∧ N5Bound (fun A => violF23 A P)
    ∧ N5Bound (fun A => violF1 A P) ∧ N5Bound (fun A => violF4 A P)
    ∧ N5Bound (fun A => violF5 A P) ∧ N5Bound (fun A => violF6 A P)

/-- **CMR §4 eq (4), conditional form.** Given the six violation bounds, the collision count is
the frozen count plus `O_ε(M^ε N⁵)`:
`E₄ ≤ |𝒱| + C(ε) M^ε N⁵`. -/
theorem collision_card_le_viSet_add (P : Polynomial ℤ) (h : D8ViolationBound P) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ), 2 ≤ M →
      ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 M →
      ((collisionSet A P).card : ℝ)
        ≤ ((viSet A P).card : ℝ) + C * (M : ℝ) ^ ε * ((A.card : ℝ) ^ 5) := by
  classical
  intro ε hε
  obtain ⟨hA1, hA2, hA3, hA4, hA5, hA6⟩ := h
  obtain ⟨C1, hC1, h1⟩ := hA1 ε hε
  obtain ⟨C2, hC2, h2⟩ := hA2 ε hε
  obtain ⟨C3, hC3, h3⟩ := hA3 ε hε
  obtain ⟨C4, hC4, h4⟩ := hA4 ε hε
  obtain ⟨C5, hC5, h5⟩ := hA5 ε hε
  obtain ⟨C6, hC6, h6⟩ := hA6 ε hε
  refine ⟨C1 + C2 + C3 + C4 + C5 + C6, by positivity, ?_⟩
  intro M hM A hA
  have e1 := h1 M hM A hA
  have e2 := h2 M hM A hA
  have e3 := h3 M hM A hA
  have e4 := h4 M hM A hA
  have e5 := h5 M hM A hA
  have e6 := h6 M hM A hA
  set B : ℝ := (M : ℝ) ^ ε * ((A.card : ℝ) ^ 5) with hB
  have hsplit := badSet_card_le A P
  have hMpos : (0 : ℝ) ≤ (M : ℝ) ^ ε := Real.rpow_nonneg (by positivity) _
  have hNpos : (0 : ℝ) ≤ ((A.card : ℝ) ^ 5) := by positivity
  have hBnn : 0 ≤ B := by
    rw [hB]
    positivity
  have hcast : (((badSet A P).card : ℝ))
      ≤ ((violCross A P).card : ℝ) + ((violF23 A P).card : ℝ) + ((violF1 A P).card : ℝ)
        + ((violF4 A P).card : ℝ) + ((violF5 A P).card : ℝ) + ((violF6 A P).card : ℝ) := by
    exact_mod_cast hsplit
  have hchain : (((collisionSet A P).card : ℝ))
      ≤ ((viSet A P).card : ℝ) + ((badSet A P).card : ℝ) := by
    exact_mod_cast collision_card_le A P
  have hsum : ((violCross A P).card : ℝ) + ((violF23 A P).card : ℝ) + ((violF1 A P).card : ℝ)
      + ((violF4 A P).card : ℝ) + ((violF5 A P).card : ℝ) + ((violF6 A P).card : ℝ)
      ≤ (C1 + C2 + C3 + C4 + C5 + C6) * B := by
    have hb1 : ((violCross A P).card : ℝ) ≤ C1 * B := by
      rw [hB]
      linarith [e1]
    have hb2 : ((violF23 A P).card : ℝ) ≤ C2 * B := by
      rw [hB]
      linarith [e2]
    have hb3 : ((violF1 A P).card : ℝ) ≤ C3 * B := by
      rw [hB]
      linarith [e3]
    have hb4 : ((violF4 A P).card : ℝ) ≤ C4 * B := by
      rw [hB]
      linarith [e4]
    have hb5 : ((violF5 A P).card : ℝ) ≤ C5 * B := by
      rw [hB]
      linarith [e5]
    have hb6 : ((violF6 A P).card : ℝ) ≤ C6 * B := by
      rw [hB]
      linarith [e6]
    nlinarith [hb1, hb2, hb3, hb4, hb5, hb6, hBnn]
  linarith [hchain, hcast, hsum]

/-- **Direction 1 of the D8 equivalence.** If the full collision count is `≪_ε M^ε N⁵` then so
is the frozen count — because `𝒱 ⊆ E₄`. -/
theorem viSet_N5_of_collision_N5 (P : Polynomial ℤ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ), 2 ≤ M →
      ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 M →
      ((collisionSet A P).card : ℝ) ≤ C * (M : ℝ) ^ ε * ((A.card : ℝ) ^ 5)) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ), 2 ≤ M →
      ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 M →
      ((viSet A P).card : ℝ) ≤ C * (M : ℝ) ^ ε * ((A.card : ℝ) ^ 5) := by
  classical
  intro ε hε
  obtain ⟨C, hC, hb⟩ := h ε hε
  refine ⟨C, hC, ?_⟩
  intro M hM A hA
  have h1 : ((viSet A P).card : ℝ) ≤ ((collisionSet A P).card : ℝ) := by
    exact_mod_cast viSet_card_le_collision A P
  linarith [hb M hM A hA]

/-- **Direction 2 of the D8 equivalence.** If the frozen count is `≪_ε M^ε N⁵` and the six
violation classes are too, then the full collision count is `≪_ε M^ε N⁵`. -/
theorem collision_N5_of_viSet_N5 (P : Polynomial ℤ) (hviol : D8ViolationBound P)
    (h : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ), 2 ≤ M →
      ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 M →
      ((viSet A P).card : ℝ) ≤ C * (M : ℝ) ^ ε * ((A.card : ℝ) ^ 5)) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ), 2 ≤ M →
      ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 M →
      ((collisionSet A P).card : ℝ) ≤ C * (M : ℝ) ^ ε * ((A.card : ℝ) ^ 5) := by
  classical
  intro ε hε
  obtain ⟨Cv, hCv, hv⟩ := h ε hε
  obtain ⟨Cb, hCb, hb⟩ := collision_card_le_viSet_add P hviol ε hε
  refine ⟨Cv + Cb, by positivity, ?_⟩
  intro M hM A hA
  have e1 := hv M hM A hA
  have e2 := hb M hM A hA
  linarith [e1, e2]

/-! #### The two-square fibre: moment form of the `F3` row -/

/-- Pairs of `A` whose squares sum to `m`. -/
def r2pair (A : Finset ℕ) (m : ℕ) : ℕ :=
  ((A ×ˢ A).filter (fun p : ℕ × ℕ => p.1 ^ 2 + p.2 ^ 2 = m)).card

/-- The attainable two-square sums. -/
def sumSqImage (A : Finset ℕ) : Finset ℕ := (A ×ˢ A).image (fun p : ℕ × ℕ => p.1 ^ 2 + p.2 ^ 2)

/-- The two-square fibres sum to `N²`. -/
theorem sum_r2pair_eq (A : Finset ℕ) : ∑ m ∈ sumSqImage A, r2pair A m = A.card ^ 2 := by
  unfold r2pair sumSqImage
  rw [← Finset.card_eq_sum_card_fiberwise (f := fun p : ℕ × ℕ => p.1 ^ 2 + p.2 ^ 2)
    (t := (A ×ˢ A).image (fun p : ℕ × ℕ => p.1 ^ 2 + p.2 ^ 2))
    (fun p hp => Finset.mem_image_of_mem _ hp)]
  rw [show ((A ×ˢ A).card) = A.card * A.card from Finset.card_product A A]
  ring

/-- **Moment form of the two-square fibre bound** (the `F3` row of CMR §4's table): if every
fibre is at most `L₂` then `Σ_m r₂(m)² ≤ L₂ N²`. With `L₂ ≪_ε M^ε` (the two-squares divisor
bound, cf. `sumSqBound`) this is the `M^ε N²` input that row consumes. -/
theorem sumSq_moment_le (A : Finset ℕ) (L2 : ℕ) (hL2 : ∀ m, r2pair A m ≤ L2) :
    ∑ m ∈ sumSqImage A, (r2pair A m) ^ 2 ≤ L2 * A.card ^ 2 := by
  have h1 : ∀ m ∈ sumSqImage A, (r2pair A m) ^ 2 ≤ L2 * r2pair A m := by
    intro m hm
    calc (r2pair A m) ^ 2 = r2pair A m * r2pair A m := by ring
      _ ≤ L2 * r2pair A m := Nat.mul_le_mul_right _ (hL2 m)
  calc ∑ m ∈ sumSqImage A, (r2pair A m) ^ 2
      ≤ ∑ m ∈ sumSqImage A, L2 * r2pair A m := Finset.sum_le_sum h1
    _ = L2 * ∑ m ∈ sumSqImage A, r2pair A m := (Finset.mul_sum _ _ _).symm
    _ = L2 * A.card ^ 2 := by rw [sum_r2pair_eq]

/-- Violation of `F2` alone (a cross-side equal pair-sum). -/
noncomputable def violF2 (A : Finset ℕ) (P : Polynomial ℤ) :
    Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ)) := by
  classical
  exact (collisionSet A P).filter (fun q => ¬ F2 q)

/-- Violation of `F3` alone (a cross-side equal pair-square-sum). -/
noncomputable def violF3 (A : Finset ℕ) (P : Polynomial ℤ) :
    Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ)) := by
  classical
  exact (collisionSet A P).filter (fun q => ¬ F3 q)

/-- The `F2`/`F3` violation class splits into the two rows of CMR §4's table. -/
theorem violF23_subset (A : Finset ℕ) (P : Polynomial ℤ) :
    violF23 A P ⊆ violF2 A P ∪ violF3 A P := by
  classical
  intro q hq
  have hcol : q ∈ collisionSet A P := (Finset.mem_filter.mp hq).1
  have hnot : ¬ F23 q := (Finset.mem_filter.mp hq).2
  by_cases h2 : F2 q
  · have h3 : ¬ F3 q := fun h3 => hnot ⟨h2, h3⟩
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hcol, h3⟩)
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hcol, h2⟩)

theorem violF23_card_le (A : Finset ℕ) (P : Polynomial ℤ) :
    (violF23 A P).card ≤ (violF2 A P).card + (violF3 A P).card := by
  classical
  have h1 := Finset.card_le_card (violF23_subset A P)
  have h2 := Finset.card_union_le (violF2 A P) (violF3 A P)
  omega

/-- **Finer interface**: one `N5Bound` per row of CMR §4's table (`F1` cross-side, `F1`
same-side, `F2`, `F3`, `F4`, `F5`, `F6`). -/
def D8ViolationBoundFine (P : Polynomial ℤ) : Prop :=
  N5Bound (fun A => violCross A P) ∧ N5Bound (fun A => violF1 A P)
    ∧ N5Bound (fun A => violF2 A P) ∧ N5Bound (fun A => violF3 A P)
    ∧ N5Bound (fun A => violF4 A P) ∧ N5Bound (fun A => violF5 A P)
    ∧ N5Bound (fun A => violF6 A P)

/-- The finer interface implies the coarse one (merging the `F2` and `F3` rows). -/
theorem D8ViolationBound_of_fine (P : Polynomial ℤ) (h : D8ViolationBoundFine P) :
    D8ViolationBound P := by
  classical
  obtain ⟨hX, hF1, hF2, hF3, hF4, hF5, hF6⟩ := h
  refine ⟨hX, ?_, hF1, hF4, hF5, hF6⟩
  intro ε hε
  obtain ⟨C2, hC2, hb2⟩ := hF2 ε hε
  obtain ⟨C3, hC3, hb3⟩ := hF3 ε hε
  refine ⟨C2 + C3, by positivity, ?_⟩
  intro M hM A hA
  have e2 := hb2 M hM A hA
  have e3 := hb3 M hM A hA
  have hsplit : ((violF23 A P).card : ℝ) ≤ ((violF2 A P).card : ℝ) + ((violF3 A P).card : ℝ) := by
    exact_mod_cast violF23_card_le A P
  have hB : (0 : ℝ) ≤ (M : ℝ) ^ ε * ((A.card : ℝ) ^ 5) := by positivity
  nlinarith [e2, e3, hsplit]

/-- The two half-images are disjoint when all cross-side endpoints differ. -/
theorem image_disjoint_of_cross (q : (Fin 4 → ℕ) × (Fin 4 → ℕ)) (hc : F1cross q) :
    Disjoint (Finset.univ.image q.1) (Finset.univ.image q.2) := by
  refine Finset.disjoint_left.mpr ?_
  intro a ha hb
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨j, -, hji⟩ := Finset.mem_image.mp hb
  exact hc i j hji.symm

/-- **`F1` from distinctness.** Cross-side distinctness plus same-side pairwise distinctness gives
eight distinct endpoints. -/
theorem F1_of_distinct (q : (Fin 4 → ℕ) × (Fin 4 → ℕ)) (hc : F1cross q)
    (h1 : ∀ i j : Fin 4, i ≠ j → q.1 i ≠ q.1 j)
    (h2 : ∀ i j : Fin 4, i ≠ j → q.2 i ≠ q.2 j) : F1 q := by
  have hcard1 : (Finset.univ.image q.1).card = 4 := by
    rw [Finset.card_image_of_injOn (fun a _ b _ hab => by
      by_contra hne
      exact h1 a b hne hab)]
    simp
  have hcard2 : (Finset.univ.image q.2).card = 4 := by
    rw [Finset.card_image_of_injOn (fun a _ b _ hab => by
      by_contra hne
      exact h2 a b hne hab)]
    simp
  unfold F1 eightEnds
  rw [Finset.card_union_of_disjoint (image_disjoint_of_cross q hc), hcard1, hcard2]

/-- A cross-side coincidence leaves at most seven distinct endpoints. -/
theorem card_le_seven_of_cross_failure (q : (Fin 4 → ℕ) × (Fin 4 → ℕ))
    (hc : ¬ F1cross q) : (eightEnds q).card ≤ 7 := by
  classical
  unfold F1cross at hc
  push_neg at hc
  obtain ⟨i, j, hij⟩ := hc
  have hmem1 : q.1 i ∈ Finset.univ.image q.1 := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have hmem2 : q.2 j ∈ Finset.univ.image q.2 := Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
  have hinter : (Finset.univ.image q.1 ∩ Finset.univ.image q.2).Nonempty := by
    refine ⟨q.1 i, Finset.mem_inter.mpr ⟨hmem1, ?_⟩⟩
    rw [hij]
    exact hmem2
  have hcard1 : (Finset.univ.image q.1).card ≤ 4 := by
    calc (Finset.univ.image q.1).card ≤ (Finset.univ : Finset (Fin 4)).card := Finset.card_image_le
      _ = 4 := by simp
  have hcard2 : (Finset.univ.image q.2).card ≤ 4 := by
    calc (Finset.univ.image q.2).card ≤ (Finset.univ : Finset (Fin 4)).card := Finset.card_image_le
      _ = 4 := by simp
  have hinter1 : 1 ≤ (Finset.univ.image q.1 ∩ Finset.univ.image q.2).card :=
    Finset.card_pos.mpr hinter
  have hsum := Finset.card_union_add_card_inter (Finset.univ.image q.1) (Finset.univ.image q.2)
  unfold eightEnds
  omega

/-- **`violCross ⊆ violF1`**: a cross-side coincidence forces `¬F1`, so the cross-side row of
CMR's table is subsumed by the same-side row. This makes the `violCross` conjunct of
`D8ViolationBound` redundant once `violF1` is bounded. -/
theorem violCross_subset_violF1 (A : Finset ℕ) (P : Polynomial ℤ) :
    violCross A P ⊆ violF1 A P := by
  classical
  intro q hq
  obtain ⟨hcol, hcr⟩ := Finset.mem_filter.mp hq
  refine Finset.mem_filter.mpr ⟨hcol, fun hF1 => ?_⟩
  have h7 : (eightEnds q).card ≤ 7 := card_le_seven_of_cross_failure q hcr
  unfold F1 at hF1
  omega

/-- Cardinal form of `violCross_subset_violF1`. -/
theorem violCross_card_le_violF1 (A : Finset ℕ) (P : Polynomial ℤ) :
    (violCross A P).card ≤ (violF1 A P).card :=
  Finset.card_le_card (violCross_subset_violF1 A P)

/-- A coincidence *inside* the first quadruple collapses its image to at most three points. -/
theorem card_image_le_three_left (q : (Fin 4 → ℕ) × (Fin 4 → ℕ)) {i j : Fin 4} (hij : i ≠ j)
    (hval : q.1 i = q.1 j) : (Finset.univ.image q.1).card ≤ 3 := by
  classical
  have himg : (Finset.univ.image q.1) = (Finset.univ.erase i).image q.1 := by
    refine Finset.Subset.antisymm ?_ (Finset.image_subset_iff.mpr (fun k _ => by simp))
    intro x hx
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hx
    by_cases hk : k = i
    · subst hk
      exact Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩, hval.symm⟩
    · exact Finset.mem_image.mpr ⟨k, Finset.mem_erase.mpr ⟨hk, Finset.mem_univ _⟩, rfl⟩
  rw [himg]
  calc ((Finset.univ.erase i).image q.1).card ≤ (Finset.univ.erase i).card := Finset.card_image_le
    _ = 3 := by simp

/-- A coincidence inside the first quadruple leaves at most seven distinct endpoints. -/
theorem card_le_seven_of_same_side_left (q : (Fin 4 → ℕ) × (Fin 4 → ℕ)) {i j : Fin 4}
    (hij : i ≠ j) (hval : q.1 i = q.1 j) : (eightEnds q).card ≤ 7 := by
  have h1 : (Finset.univ.image q.1).card ≤ 3 := card_image_le_three_left q hij hval
  have h2 : (Finset.univ.image q.2).card ≤ 4 := by
    calc (Finset.univ.image q.2).card ≤ (Finset.univ : Finset (Fin 4)).card := Finset.card_image_le
      _ = 4 := by simp
  have hsum := Finset.card_union_add_card_inter (Finset.univ.image q.1) (Finset.univ.image q.2)
  have h0 : 0 ≤ (Finset.univ.image q.1 ∩ Finset.univ.image q.2).card := Nat.zero_le _
  unfold eightEnds
  omega

/-- A coincidence inside the second quadruple leaves at most seven distinct endpoints. -/
theorem card_le_seven_of_same_side_right (q : (Fin 4 → ℕ) × (Fin 4 → ℕ)) {i j : Fin 4}
    (hij : i ≠ j) (hval : q.2 i = q.2 j) : (eightEnds q).card ≤ 7 := by
  classical
  have himg : (Finset.univ.image q.2).card ≤ 3 := by
    have hsub : (Finset.univ.image q.2) = (Finset.univ.erase i).image q.2 := by
      refine Finset.Subset.antisymm ?_ (Finset.image_subset_iff.mpr (fun k _ => by simp))
      intro x hx
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hx
      by_cases hk : k = i
      · subst hk
        exact Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩,
          hval.symm⟩
      · exact Finset.mem_image.mpr ⟨k, Finset.mem_erase.mpr ⟨hk, Finset.mem_univ _⟩, rfl⟩
    rw [hsub]
    calc ((Finset.univ.erase i).image q.2).card ≤ (Finset.univ.erase i).card := Finset.card_image_le
      _ = 3 := by simp
  have h1 : (Finset.univ.image q.1).card ≤ 4 := by
    calc (Finset.univ.image q.1).card ≤ (Finset.univ : Finset (Fin 4)).card := Finset.card_image_le
      _ = 4 := by simp
  have hsum := Finset.card_union_add_card_inter (Finset.univ.image q.1) (Finset.univ.image q.2)
  have h0 : 0 ≤ (Finset.univ.image q.1 ∩ Finset.univ.image q.2).card := Nat.zero_le _
  unfold eightEnds
  omega

end D8

/-- The second moment `E₂ = #{(x₁,x₂,y₁,y₂) ∈ A⁴ : x₁³+x₂³ = y₁³+y₂³}` (i.e. `∫|S|⁴`). -/
def E2 (A : Finset ℤ) : ℕ :=
  (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun q : (ℤ × ℤ) × (ℤ × ℤ) =>
    q.1.1 ^ 3 + q.1.2 ^ 3 = q.2.1 ^ 3 + q.2.2 ^ 3)).card

/-- **Second moment identity** `E₂ = Σ_t r₂(t)²` — the `F6` row of CMR §4's table consumes
`E₂²`, so this identity is the interface between that row and the two-fold fibre bounds. -/
theorem E2_eq_sum_r2 (A : Finset ℤ) :
    E2 A = ∑ t ∈ sumImage2 A, (r2 A t) ^ 2 := by
  unfold E2 r2 sumImage2
  have hcard := Finset.card_eq_sum_card_fiberwise
    (s := ((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun q : (ℤ × ℤ) × (ℤ × ℤ) =>
      q.1.1 ^ 3 + q.1.2 ^ 3 = q.2.1 ^ 3 + q.2.2 ^ 3))
    (f := fun q : (ℤ × ℤ) × (ℤ × ℤ) => q.1.1 ^ 3 + q.1.2 ^ 3)
    (t := (A ×ˢ A).image (fun p : ℤ × ℤ => p.1 ^ 3 + p.2 ^ 3))
    (fun q hq => Finset.mem_image_of_mem _ (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1)
  rw [hcard]
  refine Finset.sum_congr rfl (fun t ht => ?_)
  have hfib : ((((A ×ˢ A) ×ˢ (A ×ˢ A)).filter
      (fun q : (ℤ × ℤ) × (ℤ × ℤ) => q.1.1 ^ 3 + q.1.2 ^ 3 = q.2.1 ^ 3 + q.2.2 ^ 3)).filter
      (fun q : (ℤ × ℤ) × (ℤ × ℤ) => q.1.1 ^ 3 + q.1.2 ^ 3 = t))
      = ((A ×ˢ A).filter (fun p : ℤ × ℤ => p.1 ^ 3 + p.2 ^ 3 = t))
        ×ˢ ((A ×ˢ A).filter (fun p : ℤ × ℤ => p.1 ^ 3 + p.2 ^ 3 = t)) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_product]
    constructor
    · intro h
      obtain ⟨⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, h5⟩, h6⟩ := h
      exact ⟨⟨⟨h1, h2⟩, h6⟩, ⟨⟨h3, h4⟩, by omega⟩⟩
    · intro h
      obtain ⟨⟨⟨h1, h2⟩, h6⟩, ⟨⟨h3, h4⟩, h7⟩⟩ := h
      exact ⟨⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, by omega⟩, h6⟩
  rw [hfib, show (((A ×ˢ A).filter (fun p : ℤ × ℤ => p.1 ^ 3 + p.2 ^ 3 = t))
        ×ˢ ((A ×ˢ A).filter (fun p : ℤ × ℤ => p.1 ^ 3 + p.2 ^ 3 = t))).card
      = ((A ×ˢ A).filter (fun p : ℤ × ℤ => p.1 ^ 3 + p.2 ^ 3 = t)).card
        * ((A ×ˢ A).filter (fun p : ℤ × ℤ => p.1 ^ 3 + p.2 ^ 3 = t)).card
      from Finset.card_product _ _]
  ring

/-! ### The endpoint-convolution rectangle chain (#5737 §2, reconstruction of 2026-12-03)

Following the reconstruction communicated in `#5737` (comment of 2026-12-03), the two
Cauchy–Schwarz steps act on the endpoint convolution matrix
`W_t(x,y) = r_*(t − x³ + y³) 1_{x≠y}`. Here we set up `W_t`, the row sums `S_t`, the pair
correlations `B_t` and the weighted rectangle sum `R_t`, and prove the rectangle interface
`S_t⁴ ≤ N⁴ R_t`. -/

/-- The endpoint weight `W_t(x,y) = r_*(t − x³ + y³)` for `x ≠ y`, and `0` on the diagonal. -/
def wgt (A : Finset ℤ) (t x y : ℤ) : ℕ :=
  if x ≠ y then rStar A (t - x ^ 3 + y ^ 3) else 0

/-- `S_t = Σ_{x,y ∈ A} W_t(x,y)`; this is the two-fold convolution `(r_* * r_*)(t)`. -/
def sSum (A : Finset ℤ) (t : ℤ) : ℕ := ∑ x ∈ A, ∑ y ∈ A, wgt A t x y

/-- `B_t(y,y') = Σ_{x ∈ A} W_t(x,y) W_t(x,y')`. -/
def bSum (A : Finset ℤ) (t y y' : ℤ) : ℕ := ∑ x ∈ A, wgt A t x y * wgt A t x y'

/-- The weighted rectangle sum
`R_t = Σ_{x,x',y,y' ∈ A} W_t(x,y) W_t(x',y) W_t(x,y') W_t(x',y')` (written with the `y, y'`
sums outermost so that it matches the expansion of `Σ_{y,y'} B_t(y,y')²`). -/
def rSum (A : Finset ℤ) (t : ℤ) : ℕ :=
  ∑ y ∈ A, ∑ y' ∈ A, ∑ x ∈ A, ∑ x' ∈ A,
    wgt A t x y * wgt A t x' y * wgt A t x y' * wgt A t x' y'

/-- **First Cauchy–Schwarz** (acting on the row index `x`): `S_t² ≤ N · Σ_{y,y'} B_t(y,y')`. -/
theorem sSum_sq_le (A : Finset ℤ) (t : ℤ) :
    (sSum A t) ^ 2 ≤ A.card * (∑ y ∈ A, ∑ y' ∈ A, bSum A t y y') := by
  unfold sSum bSum
  have hsq : ∀ x ∈ A, (∑ y ∈ A, wgt A t x y) ^ 2
      = ∑ y ∈ A, ∑ y' ∈ A, (wgt A t x y * wgt A t x y') := by
    intro x _
    rw [sq, Finset.sum_mul_sum]
  calc (∑ x ∈ A, ∑ y ∈ A, wgt A t x y) ^ 2
      ≤ A.card * ∑ x ∈ A, (∑ y ∈ A, wgt A t x y) ^ 2 := sq_sum_le_card_mul_sum_sq
    _ = A.card * (∑ x ∈ A, ∑ y ∈ A, ∑ y' ∈ A, (wgt A t x y * wgt A t x y')) := by
        congr 1
        exact Finset.sum_congr rfl hsq
    _ = A.card * (∑ y ∈ A, ∑ y' ∈ A, ∑ x ∈ A, (wgt A t x y * wgt A t x y')) := by
        congr 1
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun y _ => Finset.sum_comm)

/-- **Second Cauchy–Schwarz** (acting on the pair index `(y,y')`):
`(Σ_{y,y'} B_t)² ≤ N² Σ_{y,y'} B_t²`. -/
theorem bsum_sq_le (A : Finset ℤ) (t : ℤ) :
    (∑ y ∈ A, ∑ y' ∈ A, bSum A t y y') ^ 2
      ≤ A.card ^ 2 * (∑ y ∈ A, ∑ y' ∈ A, (bSum A t y y') ^ 2) := by
  calc (∑ y ∈ A, ∑ y' ∈ A, bSum A t y y') ^ 2
      ≤ A.card * ∑ y ∈ A, (∑ y' ∈ A, bSum A t y y') ^ 2 :=
        sq_sum_le_card_mul_sum_sq
    _ ≤ A.card * ∑ y ∈ A, A.card * ∑ y' ∈ A, (bSum A t y y') ^ 2 := by
        refine Nat.mul_le_mul_left _ (Finset.sum_le_sum (fun y _ => ?_))
        exact sq_sum_le_card_mul_sum_sq
    _ = A.card * (A.card * ∑ y ∈ A, ∑ y' ∈ A, (bSum A t y y') ^ 2) := by
        rw [← Finset.mul_sum]
    _ = A.card ^ 2 * (∑ y ∈ A, ∑ y' ∈ A, (bSum A t y y') ^ 2) := by ring

/-- Expanding the correlation squares reproduces the weighted rectangle sum: `Σ B² = R_t`. -/
theorem bsum_sq_eq_rSum (A : Finset ℤ) (t : ℤ) :
    (∑ y ∈ A, ∑ y' ∈ A, (bSum A t y y') ^ 2) = rSum A t := by
  refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun y' _ => ?_))
  have hsq2 : (bSum A t y y') ^ 2
      = ∑ x ∈ A, ∑ x' ∈ A,
          ((wgt A t x y * wgt A t x y') * (wgt A t x' y * wgt A t x' y')) := by
    unfold bSum
    rw [sq, Finset.sum_mul_sum]
  rw [hsq2]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun x' _ => ?_))
  ring

/-- **Rectangle interface** (the two Cauchy–Schwarz steps combined): `S_t⁴ ≤ N⁴ R_t`. -/
theorem sSum_pow_four_le (A : Finset ℤ) (t : ℤ) :
    (sSum A t) ^ 4 ≤ A.card ^ 4 * rSum A t := by
  have h1 := sSum_sq_le A t
  have h2 := bsum_sq_le A t
  have h3 := bsum_sq_eq_rSum A t
  calc (sSum A t) ^ 4 = ((sSum A t) ^ 2) ^ 2 := by ring
    _ ≤ (A.card * (∑ y ∈ A, ∑ y' ∈ A, bSum A t y y')) ^ 2 :=
        pow_le_pow_left₀ (Nat.zero_le _) h1 2
    _ = A.card ^ 2 * (∑ y ∈ A, ∑ y' ∈ A, bSum A t y y') ^ 2 := by ring
    _ ≤ A.card ^ 2 * (A.card ^ 2 * (∑ y ∈ A, ∑ y' ∈ A, (bSum A t y y') ^ 2)) :=
        Nat.mul_le_mul_left _ h2
    _ = A.card ^ 4 * rSum A t := by rw [h3]; ring

/-- **Block 3 of the reconstruction.** `(Σ_t S_t²)³ ≤ (Σ_t S_t)² (Σ_t S_t⁴)`, obtained from two
ordinary Cauchy–Schwarz steps (no Hölder API needed), exactly as suggested in §6 of the
2026-12-03 reconstruction:

* `(Σ S²)² ≤ (Σ S)(Σ S³)` — `sum_sq_sq_le` applied to `S`;
* `(Σ S³)² ≤ (Σ S²)(Σ S⁴)` — `Finset.sum_mul_sq_le_sq_mul_sq` applied to `(S, S²)`;

multiply and cancel one factor of `Σ S²`. -/
theorem sSum_cube_le (A : Finset ℤ) (T : Finset ℤ) :
    (∑ t ∈ T, (sSum A t : ℝ) ^ 2) ^ 3
      ≤ (∑ t ∈ T, (sSum A t : ℝ)) ^ 2 * (∑ t ∈ T, (sSum A t : ℝ) ^ 4) := by
  set x : ℝ := ∑ t ∈ T, (sSum A t : ℝ) ^ 2 with hx
  set y : ℝ := ∑ t ∈ T, (sSum A t : ℝ) ^ 3 with hy
  set z : ℝ := ∑ t ∈ T, (sSum A t : ℝ) with hz
  set w : ℝ := ∑ t ∈ T, (sSum A t : ℝ) ^ 4 with hw
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have hw0 : 0 ≤ w := by rw [hw]; positivity
  have h1 : x ^ 2 ≤ z * y := by
    rw [hx, hy, hz]
    exact sum_sq_sq_le T (fun t => sSum A t)
  have h2 : y ^ 2 ≤ x * w := by
    rw [hx, hy, hw]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := T)
      (f := fun t => (sSum A t : ℝ)) (g := fun t => (sSum A t : ℝ) ^ 2)
    calc (∑ t ∈ T, (sSum A t : ℝ) ^ 3) ^ 2
        = (∑ t ∈ T, (sSum A t : ℝ) * (sSum A t : ℝ) ^ 2) ^ 2 := by
          congr 1
          exact Finset.sum_congr rfl (fun t _ => by ring)
      _ ≤ (∑ t ∈ T, (sSum A t : ℝ) ^ 2) * (∑ t ∈ T, ((sSum A t : ℝ) ^ 2) ^ 2) := hcs
      _ = (∑ t ∈ T, (sSum A t : ℝ) ^ 2) * (∑ t ∈ T, (sSum A t : ℝ) ^ 4) := by
          congr 1
          exact Finset.sum_congr rfl (fun t _ => by ring)
  have h3 : x ^ 4 ≤ z ^ 2 * (x * w) := by
    calc x ^ 4 = (x ^ 2) ^ 2 := by ring
      _ ≤ (z * y) ^ 2 := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ x ^ 2) h1 2
      _ = z ^ 2 * y ^ 2 := by ring
      _ ≤ z ^ 2 * (x * w) := mul_le_mul_of_nonneg_left h2 (by positivity)
  by_cases hxzero : x = 0
  · have hzero : x ^ 3 = 0 := by rw [hxzero]; ring
    calc (∑ t ∈ T, (sSum A t : ℝ) ^ 2) ^ 3 = x ^ 3 := by rw [hx]
      _ = 0 := hzero
      _ ≤ z ^ 2 * w := by positivity
      _ = (∑ t ∈ T, (sSum A t : ℝ)) ^ 2 * (∑ t ∈ T, (sSum A t : ℝ) ^ 4) := by rw [hz, hw]
  · have hxpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hxzero)
    have key : x * x ^ 3 ≤ x * (z ^ 2 * w) := by
      calc x * x ^ 3 = x ^ 4 := by ring
        _ ≤ z ^ 2 * (x * w) := h3
        _ = x * (z ^ 2 * w) := by ring
    have hcancel : x ^ 3 ≤ z ^ 2 * w := le_of_mul_le_mul_left key hxpos
    calc (∑ t ∈ T, (sSum A t : ℝ) ^ 2) ^ 3 = x ^ 3 := by rw [hx]
      _ ≤ z ^ 2 * w := hcancel
      _ = (∑ t ∈ T, (sSum A t : ℝ)) ^ 2 * (∑ t ∈ T, (sSum A t : ℝ) ^ 4) := by rw [hz, hw]

/-! #### Block 2 groundwork: the total chord mass and the `t`-sum bound -/

/-- Constructing a member of `V` from a witness pair. -/
theorem mem_cubeDiffs_of (A : Finset ℤ) {v : ℤ}
    (h : ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ a ^ 3 - b ^ 3 = v) : v ∈ cubeDiffs A := by
  obtain ⟨a, ha, b, hb, hne, hval⟩ := h
  unfold cubeDiffs
  exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hne⟩, hval⟩

/-- `r_*` vanishes off `V`. -/
theorem rStar_eq_zero_of_notMem (A : Finset ℤ) {d : ℤ} (hd : d ∉ cubeDiffs A) :
    rStar A d = 0 := by
  refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr ?_)
  intro p hp
  obtain ⟨hpmem, hpne, hpv⟩ := Finset.mem_filter.mp hp
  obtain ⟨hpa, hpb⟩ := Finset.mem_product.mp hpmem
  exact hd (mem_cubeDiffs_of A ⟨p.1, hpa, p.2, hpb, hpne, hpv⟩)

/-- The off-diagonal box is the off-diagonal finset. -/
theorem box_filter_ne_eq_offDiag (A : Finset ℤ) :
    (A ×ˢ A).filter (fun p : ℤ × ℤ => p.1 ≠ p.2) = A.offDiag := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag]
  tauto

/-- The chord multiplicities sum to `N(N-1)`. -/
theorem sum_rStar_eq (A : Finset ℤ) :
    ∑ d ∈ cubeDiffs A, rStar A d = A.card * (A.card - 1) := by
  have hmem : ∀ p ∈ (A ×ˢ A).filter (fun p : ℤ × ℤ => p.1 ≠ p.2),
      (fun p : ℤ × ℤ => p.1 ^ 3 - p.2 ^ 3) p ∈ cubeDiffs A := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpa, hpb⟩ := Finset.mem_product.mp hp1
    exact mem_cubeDiffs_of A ⟨p.1, hpa, p.2, hpb, hp2, rfl⟩
  have h := Finset.card_eq_sum_card_fiberwise
    (s := (A ×ˢ A).filter (fun p : ℤ × ℤ => p.1 ≠ p.2))
    (f := fun p : ℤ × ℤ => p.1 ^ 3 - p.2 ^ 3)
    (t := cubeDiffs A) hmem
  have hfib : ∀ d ∈ cubeDiffs A, rStar A d
      = (((A ×ˢ A).filter (fun p : ℤ × ℤ => p.1 ≠ p.2)).filter
          (fun p : ℤ × ℤ => p.1 ^ 3 - p.2 ^ 3 = d)).card := by
    intro d _
    unfold rStar
    rw [Finset.filter_filter]
  rw [Finset.sum_congr rfl hfib, ← h, box_filter_ne_eq_offDiag, Finset.offDiag_card,
    Nat.mul_sub_left_distrib, Nat.mul_one]

/-- The `t`-sum of a single matrix entry is bounded by the total chord mass. -/
theorem sum_wgt_le (A : Finset ℤ) (T : Finset ℤ) (x y : ℤ) :
    ∑ t ∈ T, wgt A t x y ≤ A.card * (A.card - 1) := by
  by_cases hxy : x = y
  · have hzero : ∀ t ∈ T, wgt A t x y = 0 := by
      intro t _
      unfold wgt
      rw [if_neg (fun h => h hxy)]
    rw [Finset.sum_eq_zero hzero]
    exact Nat.zero_le _
  · have hshift : ∀ t : ℤ, wgt A t x y = rStar A (t - x ^ 3 + y ^ 3) := by
      intro t
      unfold wgt
      rw [if_pos hxy]
    have hinj : ∀ a b : ℤ, a - x ^ 3 + y ^ 3 = b - x ^ 3 + y ^ 3 → a = b := by
      intro a b hab
      linarith
    have hreindex : ∑ t ∈ T, rStar A (t - x ^ 3 + y ^ 3)
        = ∑ d ∈ T.image (fun t : ℤ => t - x ^ 3 + y ^ 3), rStar A d := by
      refine Finset.sum_bij (fun t _ => t - x ^ 3 + y ^ 3) ?_ ?_ ?_ ?_
      · intro t ht
        exact Finset.mem_image.mpr ⟨t, ht, rfl⟩
      · intro a _ b _ hab
        linarith
      · intro d hd
        obtain ⟨t, ht, hfl⟩ := Finset.mem_image.mp hd
        exact ⟨t, ht, hfl⟩
      · intro t _
        rfl
    have hsub : (T.image (fun t : ℤ => t - x ^ 3 + y ^ 3)).filter (fun d => d ∈ cubeDiffs A)
        ⊆ cubeDiffs A := fun d hd => (Finset.mem_filter.mp hd).2
    calc ∑ t ∈ T, wgt A t x y
        = ∑ t ∈ T, rStar A (t - x ^ 3 + y ^ 3) := Finset.sum_congr rfl (fun t _ => hshift t)
      _ = ∑ d ∈ T.image (fun t : ℤ => t - x ^ 3 + y ^ 3), rStar A d := hreindex
      _ = ∑ d ∈ (T.image (fun t : ℤ => t - x ^ 3 + y ^ 3)).filter
            (fun d => d ∈ cubeDiffs A), rStar A d := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl (fun d _ => ?_)
          by_cases hd : d ∈ cubeDiffs A
          · rw [if_pos hd]
          · rw [if_neg hd, rStar_eq_zero_of_notMem A hd]
      _ ≤ ∑ d ∈ cubeDiffs A, rStar A d :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => Nat.zero_le _)
      _ = A.card * (A.card - 1) := sum_rStar_eq A

/-! #### Non-degenerate part: the maximal chord multiplicity `L` -/

/-- The maximal chord multiplicity `L = max(1, ‖r_*‖_∞)` on `V`. -/
def chordMax (A : Finset ℤ) : ℕ := (cubeDiffs A).sup (rStar A)

/-- Every chord multiplicity is bounded by `chordMax`. -/
theorem rStar_le_chordMax {A : Finset ℤ} {v : ℤ} (hv : v ∈ cubeDiffs A) :
    rStar A v ≤ chordMax A :=
  Finset.le_sup (f := rStar A) hv

/-- The rectangle count written as an indicator sum over the box `V³`. -/
theorem rectCount_eq_indicator (A : Finset ℤ) :
    rectCount (cubeDiffs A)
      = ∑ z ∈ cubeDiffs A, ∑ h ∈ cubeDiffs A, ∑ k ∈ cubeDiffs A,
          (if (z - h) ∈ cubeDiffs A ∧ (z + k) ∈ cubeDiffs A
            ∧ (z - h + k) ∈ cubeDiffs A then (1 : ℕ) else 0) := by
  have hcard : rectCount (cubeDiffs A)
      = ∑ q ∈ (cubeDiffs A ×ˢ cubeDiffs A) ×ˢ cubeDiffs A,
          (if (q.1.1 - q.1.2) ∈ cubeDiffs A ∧ (q.1.1 + q.2) ∈ cubeDiffs A
            ∧ (q.1.1 - q.1.2 + q.2) ∈ cubeDiffs A then (1 : ℕ) else 0) := by
    unfold rectCount rectSet
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  have hsplit : ∑ q ∈ (cubeDiffs A ×ˢ cubeDiffs A) ×ˢ cubeDiffs A,
        (if (q.1.1 - q.1.2) ∈ cubeDiffs A ∧ (q.1.1 + q.2) ∈ cubeDiffs A
          ∧ (q.1.1 - q.1.2 + q.2) ∈ cubeDiffs A then (1 : ℕ) else 0)
      = ∑ z ∈ cubeDiffs A, ∑ h ∈ cubeDiffs A, ∑ k ∈ cubeDiffs A,
          (if (z - h) ∈ cubeDiffs A ∧ (z + k) ∈ cubeDiffs A
            ∧ (z - h + k) ∈ cubeDiffs A then (1 : ℕ) else 0) := by
    rw [Finset.sum_product, Finset.sum_product]
  rw [hcard, hsplit]

/-- **`rectSum ≤ L⁴ · rectCount`.** Each summand is at most `L⁴`, and it can be nonzero only on
the admissible triples counted by `rectCount`. -/
theorem rectSum_le_chordMax_pow (A : Finset ℤ) :
    rectSum A ≤ (chordMax A) ^ 4 * rectCount (cubeDiffs A) := by
  have hterm : ∀ z ∈ cubeDiffs A, ∀ h ∈ cubeDiffs A, ∀ k ∈ cubeDiffs A,
      rStar A z * rStar A (z - h) * rStar A (z + k) * rStar A (z - h + k)
        ≤ (chordMax A) ^ 4
          * (if (z - h) ∈ cubeDiffs A ∧ (z + k) ∈ cubeDiffs A
              ∧ (z - h + k) ∈ cubeDiffs A then (1 : ℕ) else 0) := by
    intro z hz h hh k hk
    by_cases hP : (z - h) ∈ cubeDiffs A ∧ (z + k) ∈ cubeDiffs A ∧ (z - h + k) ∈ cubeDiffs A
    · have h1 : rStar A z ≤ chordMax A := rStar_le_chordMax hz
      have h2 : rStar A (z - h) ≤ chordMax A := rStar_le_chordMax hP.1
      have h3 : rStar A (z + k) ≤ chordMax A := rStar_le_chordMax hP.2.1
      have h4 : rStar A (z - h + k) ≤ chordMax A := rStar_le_chordMax hP.2.2
      rw [if_pos hP, Nat.mul_one]
      calc rStar A z * rStar A (z - h) * rStar A (z + k) * rStar A (z - h + k)
          ≤ chordMax A * chordMax A * chordMax A * chordMax A := by gcongr
        _ = (chordMax A) ^ 4 := by ring
    · rw [if_neg hP, Nat.mul_zero]
      have hz1 : rStar A (z - h) = 0 ∨ rStar A (z + k) = 0 ∨ rStar A (z - h + k) = 0 := by
        by_contra hcon
        push_neg at hcon
        refine hP ⟨?_, ?_, ?_⟩
        · by_contra h; exact hcon.1 (rStar_eq_zero_of_notMem A h)
        · by_contra h; exact hcon.2.1 (rStar_eq_zero_of_notMem A h)
        · by_contra h; exact hcon.2.2 (rStar_eq_zero_of_notMem A h)
      rcases hz1 with h1 | h1 | h1
      · rw [h1]; simp
      · rw [h1]; simp
      · rw [h1]; simp
  calc rectSum A
      = ∑ z ∈ cubeDiffs A, ∑ h ∈ cubeDiffs A, ∑ k ∈ cubeDiffs A,
          (rStar A z * rStar A (z - h) * rStar A (z + k) * rStar A (z - h + k)) := rfl
    _ ≤ ∑ z ∈ cubeDiffs A, ∑ h ∈ cubeDiffs A, ∑ k ∈ cubeDiffs A,
          ((chordMax A) ^ 4
            * (if (z - h) ∈ cubeDiffs A ∧ (z + k) ∈ cubeDiffs A
                ∧ (z - h + k) ∈ cubeDiffs A then (1 : ℕ) else 0)) :=
        Finset.sum_le_sum (fun z hz => Finset.sum_le_sum (fun h hh =>
          Finset.sum_le_sum (fun k hk => hterm z hz h hh k hk)))
    _ = (chordMax A) ^ 4 * (∑ z ∈ cubeDiffs A, ∑ h ∈ cubeDiffs A, ∑ k ∈ cubeDiffs A,
          (if (z - h) ∈ cubeDiffs A ∧ (z + k) ∈ cubeDiffs A
            ∧ (z - h + k) ∈ cubeDiffs A then (1 : ℕ) else 0)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun z _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun h _ => ?_)
        rw [Finset.mul_sum]
    _ = (chordMax A) ^ 4 * rectCount (cubeDiffs A) := by
        rw [rectCount_eq_indicator]

/-! #### Non-degenerate part: the algebraic reduction to `(z, h, k)` -/

/-- The four endpoint weights at a rectangle are exactly the four chord multiplicities
`r_*(z), r_*(z-h), r_*(z+k), r_*(z-h+k)` with `z = t - x³ + y³`, `h = x'³ - x³`,
`k = y'³ - y³`. -/
theorem wgt_rect_identity (A : Finset ℤ) (t x x' y y' : ℤ)
    (h1 : x ≠ y) (h2 : x' ≠ y) (h3 : x ≠ y') (h4 : x' ≠ y') :
    wgt A t x y * wgt A t x' y * wgt A t x y' * wgt A t x' y'
      = rStar A (t - x ^ 3 + y ^ 3) * rStar A (t - x' ^ 3 + y ^ 3)
        * rStar A (t - x ^ 3 + y' ^ 3) * rStar A (t - x' ^ 3 + y' ^ 3) := by
  unfold wgt
  rw [if_pos h1, if_pos h2, if_pos h3, if_pos h4]

/-- The shifted first coordinate is `z − h`. -/
theorem rect_shift_h (t x x' y : ℤ) :
    t - x' ^ 3 + y ^ 3 = (t - x ^ 3 + y ^ 3) - (x' ^ 3 - x ^ 3) := by ring

/-- The shifted second coordinate is `z + k`. -/
theorem rect_shift_k (t x y y' : ℤ) :
    t - x ^ 3 + y' ^ 3 = (t - x ^ 3 + y ^ 3) + (y' ^ 3 - y ^ 3) := by ring

/-- The doubly shifted corner is `z − h + k`. -/
theorem rect_shift_hk (t x x' y y' : ℤ) :
    t - x' ^ 3 + y' ^ 3
      = (t - x ^ 3 + y ^ 3) - (x' ^ 3 - x ^ 3) + (y' ^ 3 - y ^ 3) := by ring

/-- Every endpoint weight is bounded by `L = chordMax`. -/
theorem wgt_le_chordMax (A : Finset ℤ) (t x y : ℤ) : wgt A t x y ≤ chordMax A := by
  unfold wgt
  by_cases hxy : x ≠ y
  · rw [if_pos hxy]
    by_cases hmem : (t - x ^ 3 + y ^ 3) ∈ cubeDiffs A
    · exact rStar_le_chordMax hmem
    · rw [rStar_eq_zero_of_notMem A hmem]
      exact Nat.zero_le _
  · rw [if_neg hxy]
    exact Nat.zero_le _

/-- The product of the four corner weights is bounded by `L⁴`. -/
theorem prod_wgt_le_chordMax (A : Finset ℤ) (t x x' y y' : ℤ) :
    wgt A t x y * wgt A t x' y * wgt A t x y' * wgt A t x' y' ≤ (chordMax A) ^ 4 := by
  have h1 : wgt A t x y ≤ chordMax A := wgt_le_chordMax A t x y
  have h2 : wgt A t x' y ≤ chordMax A := wgt_le_chordMax A t x' y
  have h3 : wgt A t x y' ≤ chordMax A := wgt_le_chordMax A t x y'
  have h4 : wgt A t x' y' ≤ chordMax A := wgt_le_chordMax A t x' y'
  calc wgt A t x y * wgt A t x' y * wgt A t x y' * wgt A t x' y'
      ≤ chordMax A * chordMax A * chordMax A * chordMax A := by gcongr
    _ = (chordMax A) ^ 4 := by ring

/-- The number of ordered pairs with a prescribed *second-minus-first* cube difference equals
`r_*` of that difference (the swap is a bijection). -/
theorem card_swap_diff (A : Finset ℤ) {d : ℤ} (hd : d ≠ 0) :
    ((A ×ˢ A).filter (fun p : ℤ × ℤ => p.2 ^ 3 - p.1 ^ 3 = d)).card = rStar A d := by
  have hswap : ((A ×ˢ A).filter (fun p : ℤ × ℤ => p.2 ^ 3 - p.1 ^ 3 = d)).card
      = ((A ×ˢ A).filter (fun p : ℤ × ℤ => p.1 ^ 3 - p.2 ^ 3 = d)).card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      obtain ⟨hpmem, hpv⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpa, hpb⟩ := Finset.mem_product.mp hpmem
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hpb, hpa⟩, by simpa using hpv⟩
    · intro a _ b _ hab
      simp only [Prod.mk.injEq] at hab
      exact Prod.ext hab.2 hab.1
    · intro q hq
      obtain ⟨hqmem, hqv⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqa, hqb⟩ := Finset.mem_product.mp hqmem
      exact ⟨(q.2, q.1),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hqb, hqa⟩, by simpa using hqv⟩, by simp⟩
  rw [hswap]
  unfold rStar
  refine congrArg Finset.card (Finset.filter_congr (fun p _ => ?_))
  constructor
  · intro h
    refine ⟨?_, h⟩
    intro hEq
    rw [hEq] at h
    exact hd (by simpa using h.symm)
  · intro h
    exact h.2

/-! #### The five-fold rectangle sum and its projection to `(z, h, k)` -/

/-- The box of five-tuples `((x,y),(x',y'),t)`. -/
def box5 (A : Finset ℤ) (T : Finset ℤ) : Finset (((ℤ × ℤ) × (ℤ × ℤ)) × ℤ) :=
  ((A ×ˢ A) ×ˢ (A ×ˢ A)) ×ˢ T

/-- The corner weight product of a five-tuple. -/
def prod5 (A : Finset ℤ) (p : ((ℤ × ℤ) × (ℤ × ℤ)) × ℤ) : ℕ :=
  wgt A p.2 p.1.1.1 p.1.1.2 * wgt A p.2 p.1.2.1 p.1.1.2
    * wgt A p.2 p.1.1.1 p.1.2.2 * wgt A p.2 p.1.2.1 p.1.2.2

/-- The projection of a five-tuple to `(z, h, k)`. -/
def proj5 (p : ((ℤ × ℤ) × (ℤ × ℤ)) × ℤ) : ℤ × ℤ × ℤ :=
  (p.2 - p.1.1.1 ^ 3 + p.1.1.2 ^ 3, p.1.2.1 ^ 3 - p.1.1.1 ^ 3, p.1.2.2 ^ 3 - p.1.1.2 ^ 3)

/-- The five-fold weighted rectangle sum. -/
def rSum5 (A : Finset ℤ) (T : Finset ℤ) : ℕ := ∑ p ∈ box5 A T, prod5 A p

/-- Each corner weight product is at most `L⁴`. -/
theorem prod5_le_chordMax (A : Finset ℤ) (p : ((ℤ × ℤ) × (ℤ × ℤ)) × ℤ) :
    prod5 A p ≤ (chordMax A) ^ 4 :=
  prod_wgt_le_chordMax A p.2 p.1.1.1 p.1.2.1 p.1.1.2 p.1.2.2

/-- The five-fold sum is controlled by the size of its support. -/
theorem rSum5_le_support (A : Finset ℤ) (T : Finset ℤ) :
    rSum5 A T ≤ (chordMax A) ^ 4 * ((box5 A T).filter (fun p => prod5 A p ≠ 0)).card := by
  have hsupp : rSum5 A T = ∑ p ∈ (box5 A T).filter (fun p => prod5 A p ≠ 0), prod5 A p := by
    unfold rSum5
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    by_cases hp : prod5 A p = 0
    · rw [if_neg (by simp [hp])]
      simp [hp]
    · rw [if_pos hp]
  rw [hsupp]
  calc ∑ p ∈ (box5 A T).filter (fun p => prod5 A p ≠ 0), prod5 A p
      ≤ ∑ p ∈ (box5 A T).filter (fun p => prod5 A p ≠ 0), (chordMax A) ^ 4 :=
        Finset.sum_le_sum (fun p _ => prod5_le_chordMax A p)
    _ = (chordMax A) ^ 4 * ((box5 A T).filter (fun p => prod5 A p ≠ 0)).card := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- The cube map is injective on `ℤ` (the missing input for the fibre bound). -/
theorem cube_injective : Function.Injective (fun z : ℤ => z ^ 3) := by
  intro a b hab
  have hab3 : a ^ 3 = b ^ 3 := hab
  have hid : a ^ 3 - b ^ 3 = (a - b) * (a ^ 2 + a * b + b ^ 2) := by ring
  rw [hab3, sub_self] at hid
  rcases mul_eq_zero.mp hid.symm with h1 | h1
  · linarith
  · nlinarith [sq_nonneg (a + b), sq_nonneg a, sq_nonneg b, sq_nonneg (a - b)]

/-- The non-degenerate five-tuple box: the endpoints of each side differ. -/
def box5nd (A : Finset ℤ) (T : Finset ℤ) : Finset (((ℤ × ℤ) × (ℤ × ℤ)) × ℤ) :=
  (box5 A T).filter (fun p => p.1.1.1 ≠ p.1.2.1 ∧ p.1.1.2 ≠ p.1.2.2)

/-- Membership in the fibre filter, unfolded. -/
theorem mem_fibre5 {A T : Finset ℤ} {q : ℤ × ℤ × ℤ} {p : ((ℤ × ℤ) × (ℤ × ℤ)) × ℤ} :
    p ∈ ((box5nd A T).filter (fun p => prod5 A p ≠ 0)).filter (fun p => proj5 p = q)
      ↔ p ∈ box5nd A T ∧ prod5 A p ≠ 0 ∧ proj5 p = q := by
  simp only [Finset.mem_filter]
  tauto

/-- The `Fin 4`-indexed endpoint box: `e 0 = x`, `e 1 = y`, `e 2 = x'`, `e 3 = y'`. -/
def eBox (A : Finset ℤ) : Finset (Fin 4 → ℤ) := Fintype.piFinset (fun _ : Fin 4 => A)

/-- The `Fin 4`-indexed five-tuple box `(endpoints, t)`. -/
def box5N (A : Finset ℤ) (T : Finset ℤ) : Finset ((Fin 4 → ℤ) × ℤ) := eBox A ×ˢ T

/-- The corner product `W(x,y) W(x',y) W(x,y') W(x',y')`. -/
def prod5N (A : Finset ℤ) (p : (Fin 4 → ℤ) × ℤ) : ℕ :=
  wgt A p.2 (p.1 0) (p.1 1) * wgt A p.2 (p.1 2) (p.1 1)
    * wgt A p.2 (p.1 0) (p.1 3) * wgt A p.2 (p.1 2) (p.1 3)

/-- The projection to `(z, h, k)`, typed as in `rectSet`. -/
def proj5N (p : (Fin 4 → ℤ) × ℤ) : (ℤ × ℤ) × ℤ :=
  ((p.2 - (p.1 0) ^ 3 + (p.1 1) ^ 3, (p.1 2) ^ 3 - (p.1 0) ^ 3),
    (p.1 3) ^ 3 - (p.1 1) ^ 3)

/-- The non-degenerate part: `x ≠ x'` and `y ≠ y'`. -/
def box5Nnd (A : Finset ℤ) (T : Finset ℤ) : Finset ((Fin 4 → ℤ) × ℤ) :=
  (box5N A T).filter (fun p => p.1 0 ≠ p.1 2 ∧ p.1 1 ≠ p.1 3)

/-- The corner product is at most `L⁴`. -/
theorem prod5N_le (A : Finset ℤ) (p : (Fin 4 → ℤ) × ℤ) :
    prod5N A p ≤ (chordMax A) ^ 4 :=
  prod_wgt_le_chordMax A p.2 (p.1 0) (p.1 2) (p.1 1) (p.1 3)

/-- Membership in the `Fin 4` fibre filter. -/
theorem mem_fibre5N {A T : Finset ℤ} {q : (ℤ × ℤ) × ℤ} {p : (Fin 4 → ℤ) × ℤ} :
    p ∈ ((box5Nnd A T).filter (fun p => prod5N A p ≠ 0)).filter (fun p => proj5N p = q)
      ↔ p ∈ box5Nnd A T ∧ prod5N A p ≠ 0 ∧ proj5N p = q := by
  simp only [Finset.mem_filter]
  tauto

/-- **Fibre bound (`Fin 4` form).** For each `(z,h,k)` at most `L²` non-degenerate five-tuples
with nonzero corner product project to it. -/
theorem fibre5N_card_le (A : Finset ℤ) (T : Finset ℤ) (q : (ℤ × ℤ) × ℤ) :
    (((box5Nnd A T).filter (fun p => prod5N A p ≠ 0)).filter (fun p => proj5N p = q)).card
      ≤ (chordMax A) ^ 2 := by
  classical
  have hinj : ∀ p ∈ ((box5Nnd A T).filter (fun p => prod5N A p ≠ 0)).filter
        (fun p => proj5N p = q),
      ∀ p' ∈ ((box5Nnd A T).filter (fun p => prod5N A p ≠ 0)).filter (fun p => proj5N p = q),
      ((p.1 0, p.1 2), (p.1 1, p.1 3)) = ((p'.1 0, p'.1 2), (p'.1 1, p'.1 3)) → p = p' := by
    intro p hp p' hp' heq
    obtain ⟨-, -, hpq⟩ := mem_fibre5N.mp hp
    obtain ⟨-, -, hp'q⟩ := mem_fibre5N.mp hp'
    have e02 : (p.1 0, p.1 2) = (p'.1 0, p'.1 2) := congrArg Prod.fst heq
    have e13 : (p.1 1, p.1 3) = (p'.1 1, p'.1 3) := congrArg Prod.snd heq
    have h0 : p.1 0 = p'.1 0 := congrArg Prod.fst e02
    have h2 : p.1 2 = p'.1 2 := congrArg Prod.snd e02
    have h1 : p.1 1 = p'.1 1 := congrArg Prod.fst e13
    have h3 : p.1 3 = p'.1 3 := congrArg Prod.snd e13
    have he : p.1 = p'.1 := by
      funext i
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
      · exact h3
    have ht : p.2 = p'.2 := by
      have hz1 := congrArg (fun r : (ℤ × ℤ) × ℤ => r.1.1) hpq
      have hz2 := congrArg (fun r : (ℤ × ℤ) × ℤ => r.1.1) hp'q
      simp only [proj5N] at hz1 hz2
      rw [he] at hz1
      linarith
    exact Prod.ext he ht
  by_cases h1 : q.1.2 = 0
  · have hempty : ((box5Nnd A T).filter (fun p => prod5N A p ≠ 0)).filter
        (fun p => proj5N p = q) = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr ?_
      intro p hp
      obtain ⟨hpnd, -, hpq⟩ := mem_fibre5N.mp hp
      obtain ⟨-, hne02, -⟩ := Finset.mem_filter.mp hpnd
      have hv : p.1 2 ^ 3 = p.1 0 ^ 3 := by
        have hc := congrArg (fun r : (ℤ × ℤ) × ℤ => r.1.2) hpq
        simp only [proj5N] at hc
        linarith
      exact hne02 (cube_injective hv.symm)
    rw [hempty]
    simp
  · by_cases h2 : q.2 = 0
    · have hempty : ((box5Nnd A T).filter (fun p => prod5N A p ≠ 0)).filter
          (fun p => proj5N p = q) = ∅ := by
        refine Finset.eq_empty_iff_forall_notMem.mpr ?_
        intro p hp
        obtain ⟨hpnd, -, hpq⟩ := mem_fibre5N.mp hp
        obtain ⟨-, -, hne13⟩ := Finset.mem_filter.mp hpnd
        have hv : p.1 3 ^ 3 = p.1 1 ^ 3 := by
          have hc := congrArg (fun r : (ℤ × ℤ) × ℤ => r.2) hpq
          simp only [proj5N] at hc
          linarith
        exact hne13 (cube_injective hv.symm)
      rw [hempty]
      simp
    · have hsub : ∀ p ∈ ((box5Nnd A T).filter (fun p => prod5N A p ≠ 0)).filter
          (fun p => proj5N p = q),
          ((p.1 0, p.1 2), (p.1 1, p.1 3)) ∈
            (((A ×ˢ A).filter (fun r : ℤ × ℤ => r.2 ^ 3 - r.1 ^ 3 = q.1.2))
              ×ˢ ((A ×ˢ A).filter (fun r : ℤ × ℤ => r.2 ^ 3 - r.1 ^ 3 = q.2))) := by
        intro p hp
        obtain ⟨hpnd, -, hpq⟩ := mem_fibre5N.mp hp
        obtain ⟨hpbox, -, -⟩ := Finset.mem_filter.mp hpnd
        obtain ⟨hpe, -⟩ := Finset.mem_product.mp hpbox
        have hmem : ∀ i : Fin 4, p.1 i ∈ A := fun i => by
          have := Fintype.mem_piFinset.mp hpe i
          simpa using this
        have hv1 : p.1 2 ^ 3 - p.1 0 ^ 3 = q.1.2 := by
          have hc := congrArg (fun r : (ℤ × ℤ) × ℤ => r.1.2) hpq
          simpa only [proj5N] using hc
        have hv2 : p.1 3 ^ 3 - p.1 1 ^ 3 = q.2 := by
          have hc := congrArg (fun r : (ℤ × ℤ) × ℤ => r.2) hpq
          simpa only [proj5N] using hc
        exact Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hmem 0, hmem 2⟩, hv1⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hmem 1, hmem 3⟩, hv2⟩⟩
      have hcard_le : (((box5Nnd A T).filter (fun p => prod5N A p ≠ 0)).filter
            (fun p => proj5N p = q)).card ≤
          (((A ×ˢ A).filter (fun r : ℤ × ℤ => r.2 ^ 3 - r.1 ^ 3 = q.1.2))
            ×ˢ ((A ×ˢ A).filter (fun r : ℤ × ℤ => r.2 ^ 3 - r.1 ^ 3 = q.2))).card :=
        Finset.card_le_card_of_injOn (fun p => ((p.1 0, p.1 2), (p.1 1, p.1 3))) hsub hinj
      have hprod : (((A ×ˢ A).filter (fun r : ℤ × ℤ => r.2 ^ 3 - r.1 ^ 3 = q.1.2))
            ×ˢ ((A ×ˢ A).filter (fun r : ℤ × ℤ => r.2 ^ 3 - r.1 ^ 3 = q.2))).card
          = ((A ×ˢ A).filter (fun r : ℤ × ℤ => r.2 ^ 3 - r.1 ^ 3 = q.1.2)).card
            * ((A ×ˢ A).filter (fun r : ℤ × ℤ => r.2 ^ 3 - r.1 ^ 3 = q.2)).card :=
        Finset.card_product _ _
      have hb1 : ((A ×ˢ A).filter (fun r : ℤ × ℤ => r.2 ^ 3 - r.1 ^ 3 = q.1.2)).card
          ≤ chordMax A := by
        rw [card_swap_diff A h1]
        by_cases hmem : q.1.2 ∈ cubeDiffs A
        · exact rStar_le_chordMax hmem
        · rw [rStar_eq_zero_of_notMem A hmem]
          exact Nat.zero_le _
      have hb2 : ((A ×ˢ A).filter (fun r : ℤ × ℤ => r.2 ^ 3 - r.1 ^ 3 = q.2)).card
          ≤ chordMax A := by
        rw [card_swap_diff A h2]
        by_cases hmem : q.2 ∈ cubeDiffs A
        · exact rStar_le_chordMax hmem
        · rw [rStar_eq_zero_of_notMem A hmem]
          exact Nat.zero_le _
      calc (((box5Nnd A T).filter (fun p => prod5N A p ≠ 0)).filter
            (fun p => proj5N p = q)).card
          ≤ ((A ×ˢ A).filter (fun r : ℤ × ℤ => r.2 ^ 3 - r.1 ^ 3 = q.1.2)).card
              * ((A ×ˢ A).filter (fun r : ℤ × ℤ => r.2 ^ 3 - r.1 ^ 3 = q.2)).card := by
            rw [← hprod]; exact hcard_le
        _ ≤ chordMax A * chordMax A := Nat.mul_le_mul hb1 hb2
        _ = (chordMax A) ^ 2 := by ring

/-- The non-degenerate five-fold weighted rectangle sum. -/
def rSum5N (A : Finset ℤ) (T : Finset ℤ) : ℕ := ∑ p ∈ box5Nnd A T, prod5N A p

/-- `wgt` is nonzero exactly when the endpoints differ and the chord multiplicity is. -/
theorem wgt_ne_zero (A : Finset ℤ) (t x y : ℤ) :
    wgt A t x y ≠ 0 ↔ x ≠ y ∧ rStar A (t - x ^ 3 + y ^ 3) ≠ 0 := by
  unfold wgt
  by_cases h : x = y
  · simp [h]
  · simp [h]

/-- A nonzero chord multiplicity forces its value into `V`. -/
theorem mem_cubeDiffs_of_rStar_ne_zero {A : Finset ℤ} {d : ℤ} (h : rStar A d ≠ 0) :
    d ∈ cubeDiffs A := by
  by_contra hnot
  exact h (rStar_eq_zero_of_notMem A hnot)

/-- The projection of any supported tuple lands in the rectangle set. -/
theorem proj5N_mem_rectSet {A T : Finset ℤ} {p : (Fin 4 → ℤ) × ℤ}
    (hp : p ∈ (box5Nnd A T).filter (fun p => prod5N A p ≠ 0)) :
    proj5N p ∈ rectSet (cubeDiffs A) := by
  classical
  obtain ⟨hpnd, hpne⟩ := Finset.mem_filter.mp hp
  obtain ⟨hpbox, hne02, hne13⟩ := Finset.mem_filter.mp hpnd
  obtain ⟨hpe, -⟩ := Finset.mem_product.mp hpbox
  have hmem : ∀ i : Fin 4, p.1 i ∈ A := fun i => by
    have := Fintype.mem_piFinset.mp hpe i
    simpa using this
  -- split the nonzero product into its four factors
  have hf1 : wgt A p.2 (p.1 0) (p.1 1) ≠ 0 := by
    intro h; exact hpne (by unfold prod5N; rw [h]; ring)
  have hf2 : wgt A p.2 (p.1 2) (p.1 1) ≠ 0 := by
    intro h; exact hpne (by unfold prod5N; rw [h]; ring)
  have hf3 : wgt A p.2 (p.1 0) (p.1 3) ≠ 0 := by
    intro h; exact hpne (by unfold prod5N; rw [h]; ring)
  have hf4 : wgt A p.2 (p.1 2) (p.1 3) ≠ 0 := by
    intro h; exact hpne (by unfold prod5N; rw [h]; ring)
  -- each factor's chord value is in `V`
  have hv1 : (p.2 - (p.1 0) ^ 3 + (p.1 1) ^ 3) ∈ cubeDiffs A :=
    mem_cubeDiffs_of_rStar_ne_zero ((wgt_ne_zero A _ _ _).mp hf1).2
  have hv2 : (p.2 - (p.1 2) ^ 3 + (p.1 1) ^ 3) ∈ cubeDiffs A :=
    mem_cubeDiffs_of_rStar_ne_zero ((wgt_ne_zero A _ _ _).mp hf2).2
  have hv3 : (p.2 - (p.1 0) ^ 3 + (p.1 3) ^ 3) ∈ cubeDiffs A :=
    mem_cubeDiffs_of_rStar_ne_zero ((wgt_ne_zero A _ _ _).mp hf3).2
  have hv4 : (p.2 - (p.1 2) ^ 3 + (p.1 3) ^ 3) ∈ cubeDiffs A :=
    mem_cubeDiffs_of_rStar_ne_zero ((wgt_ne_zero A _ _ _).mp hf4).2
  -- the two side differences are in `V`
  have hh : ((p.1 2) ^ 3 - (p.1 0) ^ 3) ∈ cubeDiffs A :=
    mem_cubeDiffs_of A ⟨p.1 2, hmem 2, p.1 0, hmem 0, hne02.symm, rfl⟩
  have hk : ((p.1 3) ^ 3 - (p.1 1) ^ 3) ∈ cubeDiffs A :=
    mem_cubeDiffs_of A ⟨p.1 3, hmem 3, p.1 1, hmem 1, hne13.symm, rfl⟩
  have hz0 : p.2 - (p.1 0) ^ 3 + (p.1 1) ^ 3 ∈ cubeDiffs A := hv1
  have hz1 : (p.2 - (p.1 0) ^ 3 + (p.1 1) ^ 3) - ((p.1 2) ^ 3 - (p.1 0) ^ 3)
      ∈ cubeDiffs A := by
    rw [show (p.2 - (p.1 0) ^ 3 + (p.1 1) ^ 3) - ((p.1 2) ^ 3 - (p.1 0) ^ 3)
        = p.2 - (p.1 2) ^ 3 + (p.1 1) ^ 3 from by ring]
    exact hv2
  have hz2 : (p.2 - (p.1 0) ^ 3 + (p.1 1) ^ 3) + ((p.1 3) ^ 3 - (p.1 1) ^ 3)
      ∈ cubeDiffs A := by
    rw [show (p.2 - (p.1 0) ^ 3 + (p.1 1) ^ 3) + ((p.1 3) ^ 3 - (p.1 1) ^ 3)
        = p.2 - (p.1 0) ^ 3 + (p.1 3) ^ 3 from by ring]
    exact hv3
  have hz3 : (p.2 - (p.1 0) ^ 3 + (p.1 1) ^ 3) - ((p.1 2) ^ 3 - (p.1 0) ^ 3)
      + ((p.1 3) ^ 3 - (p.1 1) ^ 3) ∈ cubeDiffs A := by
    rw [show (p.2 - (p.1 0) ^ 3 + (p.1 1) ^ 3) - ((p.1 2) ^ 3 - (p.1 0) ^ 3)
        + ((p.1 3) ^ 3 - (p.1 1) ^ 3) = p.2 - (p.1 2) ^ 3 + (p.1 3) ^ 3 from by ring]
    exact hv4
  exact mem_rectSet.mpr ⟨hz0, hh, hk, hz1, hz2, hz3⟩

/-- **Block 2, non-degenerate part**: `Σ_t R_t^{nd} ≤ L⁶ 𝒬(V)`. -/
theorem rSum5N_le_rectCount (A : Finset ℤ) (T : Finset ℤ) :
    rSum5N A T ≤ (chordMax A) ^ 6 * rectCount (cubeDiffs A) := by
  classical
  set S := (box5Nnd A T).filter (fun p => prod5N A p ≠ 0) with hS
  have hsupp : rSum5N A T = ∑ p ∈ S, prod5N A p := by
    unfold rSum5N
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    by_cases hp : prod5N A p = 0
    · rw [if_neg (by simp [hp])]; simp [hp]
    · rw [if_pos hp]
  have hbound1 : ∑ p ∈ S, prod5N A p ≤ (chordMax A) ^ 4 * S.card := by
    calc ∑ p ∈ S, prod5N A p ≤ ∑ p ∈ S, (chordMax A) ^ 4 :=
          Finset.sum_le_sum (fun p _ => prod5N_le A p)
      _ = (chordMax A) ^ 4 * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hfib : S.card = ∑ q ∈ S.image proj5N, (S.filter (fun p => proj5N p = q)).card :=
    Finset.card_eq_sum_card_fiberwise (fun p hp => Finset.mem_image_of_mem proj5N hp)
  have hbound2 : S.card ≤ (chordMax A) ^ 2 * (S.image proj5N).card := by
    have h1 : ∀ q ∈ S.image proj5N, (S.filter (fun p => proj5N p = q)).card ≤ (chordMax A) ^ 2 :=
      fun q _ => fibre5N_card_le A T q
    calc S.card = ∑ q ∈ S.image proj5N, (S.filter (fun p => proj5N p = q)).card := hfib
      _ ≤ ∑ q ∈ S.image proj5N, (chordMax A) ^ 2 := Finset.sum_le_sum h1
      _ = (chordMax A) ^ 2 * (S.image proj5N).card := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have himage : (S.image proj5N).card ≤ rectCount (cubeDiffs A) := by
    have hsub : S.image proj5N ⊆ rectSet (cubeDiffs A) := by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      exact proj5N_mem_rectSet hp
    exact Finset.card_le_card hsub
  calc rSum5N A T = ∑ p ∈ S, prod5N A p := hsupp
    _ ≤ (chordMax A) ^ 4 * S.card := hbound1
    _ ≤ (chordMax A) ^ 4 * ((chordMax A) ^ 2 * (S.image proj5N).card) :=
        Nat.mul_le_mul_left _ hbound2
    _ ≤ (chordMax A) ^ 4 * ((chordMax A) ^ 2 * rectCount (cubeDiffs A)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ himage)
    _ = (chordMax A) ^ 6 * rectCount (cubeDiffs A) := by ring

/-! #### Block 2, degenerate part: row and column coincidences -/

/-- The full five-tuple weighted rectangle sum. -/
def rSum5All (A : Finset ℤ) (T : Finset ℤ) : ℕ := ∑ p ∈ box5N A T, prod5N A p

/-- The `x = x'` degenerate class. -/
def degX (A : Finset ℤ) (T : Finset ℤ) : ℕ :=
  ∑ p ∈ (box5N A T).filter (fun p => p.1 0 = p.1 2), prod5N A p

/-- The `y = y'` degenerate class. -/
def degY (A : Finset ℤ) (T : Finset ℤ) : ℕ :=
  ∑ p ∈ (box5N A T).filter (fun p => p.1 1 = p.1 3), prod5N A p

/-- Summing over a union costs at most the sum of the two sums. -/
theorem sum_union_le' {α : Type*} [DecidableEq α] (s t : Finset α) (f : α → ℕ) :
    ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
  have hunion : s ∪ t = s ∪ (t \ s) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff]
    tauto
  rw [hunion, Finset.sum_union Finset.disjoint_sdiff]
  have h2 : ∑ x ∈ t \ s, f x ≤ ∑ x ∈ t, f x :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun x _ _ => Nat.zero_le _)
  omega

/-- **Splitting** the full sum into the non-degenerate and the two degenerate classes. -/
theorem rSum5All_le_split (A : Finset ℤ) (T : Finset ℤ) :
    rSum5All A T ≤ rSum5N A T + degX A T + degY A T := by
  classical
  have hcover : box5N A T ⊆ box5Nnd A T
      ∪ ((box5N A T).filter (fun p => p.1 0 = p.1 2)
        ∪ (box5N A T).filter (fun p => p.1 1 = p.1 3)) := by
    intro p hp
    by_cases h0 : p.1 0 = p.1 2
    · exact Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨hp, h0⟩))
    · by_cases h1 : p.1 1 = p.1 3
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hp, h1⟩))
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h0, h1⟩)
  have h1 : rSum5All A T ≤ ∑ p ∈ box5Nnd A T
      ∪ ((box5N A T).filter (fun p => p.1 0 = p.1 2)
        ∪ (box5N A T).filter (fun p => p.1 1 = p.1 3)), prod5N A p := by
    unfold rSum5All
    exact Finset.sum_le_sum_of_subset_of_nonneg hcover (fun p _ _ => Nat.zero_le _)
  have h2 : ∑ p ∈ box5Nnd A T
      ∪ ((box5N A T).filter (fun p => p.1 0 = p.1 2)
        ∪ (box5N A T).filter (fun p => p.1 1 = p.1 3)), prod5N A p
      ≤ ∑ p ∈ box5Nnd A T, prod5N A p
        + ∑ p ∈ (box5N A T).filter (fun p => p.1 0 = p.1 2), prod5N A p
        + ∑ p ∈ (box5N A T).filter (fun p => p.1 1 = p.1 3), prod5N A p := by
    have hle := sum_union_le' (box5Nnd A T)
      ((box5N A T).filter (fun p => p.1 0 = p.1 2)
        ∪ (box5N A T).filter (fun p => p.1 1 = p.1 3)) (prod5N A)
    have hle2 := sum_union_le'
      ((box5N A T).filter (fun p => p.1 0 = p.1 2))
      ((box5N A T).filter (fun p => p.1 1 = p.1 3)) (prod5N A)
    omega
  calc rSum5All A T ≤ _ := h1
    _ ≤ _ := h2
    _ = rSum5N A T + degX A T + degY A T := rfl

/-! #### Towards the integer synthesis (§6 of the reconstruction) -/

/-- The total mass `Σ_t S_t` is at most `N⁴`. -/
theorem sum_sSum_le (A : Finset ℤ) (T : Finset ℤ) :
    ∑ t ∈ T, sSum A t ≤ A.card ^ 4 := by
  have hswap : ∑ t ∈ T, sSum A t = ∑ x ∈ A, ∑ y ∈ A, ∑ t ∈ T, wgt A t x y := by
    unfold sSum
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.sum_comm]
  have hterm : ∀ x ∈ A, ∀ y ∈ A, ∑ t ∈ T, wgt A t x y ≤ A.card * (A.card - 1) :=
    fun x _ y _ => sum_wgt_le A T x y
  calc ∑ t ∈ T, sSum A t = ∑ x ∈ A, ∑ y ∈ A, ∑ t ∈ T, wgt A t x y := hswap
    _ ≤ ∑ x ∈ A, ∑ y ∈ A, A.card * (A.card - 1) :=
        Finset.sum_le_sum (fun x hx => Finset.sum_le_sum (fun y hy => hterm x hx y hy))
    _ = A.card ^ 2 * (A.card * (A.card - 1)) := by
        rw [Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
        ring
    _ ≤ A.card ^ 4 := by
        have h1 : A.card * (A.card - 1) ≤ A.card * A.card :=
          Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        calc A.card ^ 2 * (A.card * (A.card - 1)) ≤ A.card ^ 2 * (A.card * A.card) :=
              Nat.mul_le_mul_left _ h1
          _ = A.card ^ 4 := by ring

/-- The fourth powers of `S_t` are controlled by the rectangle sum: `Σ S⁴ ≤ N⁴ Σ R`. -/
theorem sum_sSum_pow_four_le (A : Finset ℤ) (T : Finset ℤ) :
    ∑ t ∈ T, (sSum A t) ^ 4 ≤ A.card ^ 4 * ∑ t ∈ T, rSum A t := by
  calc ∑ t ∈ T, (sSum A t) ^ 4 ≤ ∑ t ∈ T, A.card ^ 4 * rSum A t :=
        Finset.sum_le_sum (fun t _ => sSum_pow_four_le A t)
    _ = A.card ^ 4 * ∑ t ∈ T, rSum A t := by rw [Finset.mul_sum]

/-- **Synthesis, left half**: `(Σ S²)³ ≤ (Σ S)² · N⁴ · Σ R`. -/
theorem sSum_cube_le_rSum (A : Finset ℤ) (T : Finset ℤ) :
    (∑ t ∈ T, (sSum A t : ℝ) ^ 2) ^ 3
      ≤ (∑ t ∈ T, (sSum A t : ℝ)) ^ 2
        * ((A.card : ℝ) ^ 4 * ∑ t ∈ T, (rSum A t : ℝ)) := by
  have h1 := sSum_cube_le A T
  have h2 : (∑ t ∈ T, (sSum A t : ℝ) ^ 4)
      ≤ (A.card : ℝ) ^ 4 * ∑ t ∈ T, (rSum A t : ℝ) := by
    have h2n := sum_sSum_pow_four_le A T
    have hcast : ((∑ t ∈ T, (sSum A t) ^ 4 : ℕ) : ℝ)
        = ∑ t ∈ T, (sSum A t : ℝ) ^ 4 := by push_cast; ring
    have hcast2 : ((A.card ^ 4 * ∑ t ∈ T, rSum A t : ℕ) : ℝ)
        = (A.card : ℝ) ^ 4 * ∑ t ∈ T, (rSum A t : ℝ) := by push_cast; ring
    calc (∑ t ∈ T, (sSum A t : ℝ) ^ 4)
        = ((∑ t ∈ T, (sSum A t) ^ 4 : ℕ) : ℝ) := hcast.symm
      _ ≤ ((A.card ^ 4 * ∑ t ∈ T, rSum A t : ℕ) : ℝ) := by exact_mod_cast h2n
      _ = (A.card : ℝ) ^ 4 * ∑ t ∈ T, (rSum A t : ℝ) := hcast2
  calc (∑ t ∈ T, (sSum A t : ℝ) ^ 2) ^ 3
      ≤ (∑ t ∈ T, (sSum A t : ℝ)) ^ 2 * (∑ t ∈ T, (sSum A t : ℝ) ^ 4) := h1
    _ ≤ (∑ t ∈ T, (sSum A t : ℝ)) ^ 2
          * ((A.card : ℝ) ^ 4 * ∑ t ∈ T, (rSum A t : ℝ)) := by
        refine mul_le_mul_of_nonneg_left h2 ?_
        positivity

/-- On the `x = x'` diagonal the corner product collapses to `W(x,y)² W(x,y')²`. -/
theorem prod5N_diag (A : Finset ℤ) {p : (Fin 4 → ℤ) × ℤ} (h : p.1 0 = p.1 2) :
    prod5N A p = wgt A p.2 (p.1 0) (p.1 1) * wgt A p.2 (p.1 0) (p.1 1)
      * wgt A p.2 (p.1 0) (p.1 3) * wgt A p.2 (p.1 0) (p.1 3) := by
  unfold prod5N
  rw [h]

/-- On the diagonal the corner product is at most `L³` times a single entry. -/
theorem prod5N_diag_le (A : Finset ℤ) {p : (Fin 4 → ℤ) × ℤ} (h : p.1 0 = p.1 2) :
    prod5N A p ≤ (chordMax A) ^ 3 * wgt A p.2 (p.1 0) (p.1 1) := by
  have hw : wgt A p.2 (p.1 0) (p.1 1) ≤ chordMax A := wgt_le_chordMax A _ _ _
  have hw' : wgt A p.2 (p.1 0) (p.1 3) ≤ chordMax A := wgt_le_chordMax A _ _ _
  rw [prod5N_diag A h]
  calc wgt A p.2 (p.1 0) (p.1 1) * wgt A p.2 (p.1 0) (p.1 1)
        * wgt A p.2 (p.1 0) (p.1 3) * wgt A p.2 (p.1 0) (p.1 3)
      = (wgt A p.2 (p.1 0) (p.1 1) * wgt A p.2 (p.1 0) (p.1 1))
        * (wgt A p.2 (p.1 0) (p.1 3) * wgt A p.2 (p.1 0) (p.1 3)) := by ring
    _ ≤ (chordMax A * wgt A p.2 (p.1 0) (p.1 1)) * (chordMax A * chordMax A) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ hw) (Nat.mul_le_mul hw' hw')
    _ = (chordMax A) ^ 3 * wgt A p.2 (p.1 0) (p.1 1) := by ring

/-- The diagonal class is at most `L³` times the sum of the first entry over the diagonal box. -/
theorem degX_le_sum (A : Finset ℤ) (T : Finset ℤ) :
    degX A T ≤ (chordMax A) ^ 3 * ∑ p ∈ (box5N A T).filter (fun p => p.1 0 = p.1 2),
      wgt A p.2 (p.1 0) (p.1 1) := by
  unfold degX
  calc ∑ p ∈ (box5N A T).filter (fun p => p.1 0 = p.1 2), prod5N A p
      ≤ ∑ p ∈ (box5N A T).filter (fun p => p.1 0 = p.1 2),
          ((chordMax A) ^ 3 * wgt A p.2 (p.1 0) (p.1 1)) := by
        refine Finset.sum_le_sum (fun p hp => ?_)
        exact prod5N_diag_le A (Finset.mem_filter.mp hp).2
    _ = (chordMax A) ^ 3 * ∑ p ∈ (box5N A T).filter (fun p => p.1 0 = p.1 2),
          wgt A p.2 (p.1 0) (p.1 1) := by rw [Finset.mul_sum]

/-- The diagonal reindexing box `(a, b, c, t)`, standing for the endpoints `(a, b, a, c)`. -/
def diagBox (A : Finset ℤ) (T : Finset ℤ) : Finset (((ℤ × ℤ) × ℤ) × ℤ) :=
  (((A ×ˢ A) ×ˢ A) ×ˢ T)

/-- Reindexing the diagonal class onto `(a,b,c,t)`. -/
theorem sum_diag_reindex (A : Finset ℤ) (T : Finset ℤ) :
    ∑ p ∈ (box5N A T).filter (fun p => p.1 0 = p.1 2), wgt A p.2 (p.1 0) (p.1 1)
      = ∑ q ∈ diagBox A T, wgt A q.2 q.1.1.1 q.1.1.2 := by
  classical
  refine Finset.sum_bij (fun p _ => (((p.1 0, p.1 1), p.1 3), p.2)) ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨hpbox, -⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpe, hpT⟩ := Finset.mem_product.mp hpbox
    have hmem : ∀ i : Fin 4, p.1 i ∈ A := fun i => by
      have := Fintype.mem_piFinset.mp hpe i
      simpa using this
    exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr
      ⟨hmem 0, hmem 1⟩, hmem 3⟩, hpT⟩
  · intro p hp p' hp' heq
    obtain ⟨-, hp02⟩ := Finset.mem_filter.mp hp
    obtain ⟨-, hp'02⟩ := Finset.mem_filter.mp hp'
    simp only [Prod.mk.injEq] at heq
    obtain ⟨⟨⟨h0, h1⟩, h3⟩, ht⟩ := heq
    have he : p.1 = p'.1 := by
      funext i
      fin_cases i
      · exact h0
      · exact h1
      · exact hp02.symm.trans (h0.trans hp'02)
      · exact h3
    exact Prod.ext he ht
  · intro q hq
    obtain ⟨hqmem, hqT⟩ := Finset.mem_product.mp hq
    obtain ⟨hqab, hqc⟩ := Finset.mem_product.mp hqmem
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hqab
    refine ⟨(![q.1.1.1, q.1.1.2, q.1.1.1, q.1.2], q.2), ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨?_, by simp⟩
      refine Finset.mem_product.mpr ⟨?_, hqT⟩
      refine Fintype.mem_piFinset.mpr ?_
      intro i
      fin_cases i
      · simpa using ha
      · simpa using hb
      · simpa using ha
      · simpa using hqc
    · simp
  · intro p _
    rfl

/-- The reindexed diagonal sum, unfolded into four nested sums. -/
theorem diagBox_sum_eq (A : Finset ℤ) (T : Finset ℤ) :
    ∑ q ∈ diagBox A T, wgt A q.2 q.1.1.1 q.1.1.2
      = ∑ a ∈ A, ∑ b ∈ A, ∑ c ∈ A, ∑ t ∈ T, wgt A t a b := by
  unfold diagBox
  rw [Finset.sum_product, Finset.sum_product, Finset.sum_product]

/-- **Diagonal sum bound**: `Σ_{diag} W ≤ N³ · N(N−1)`. -/
theorem sum_diag_le (A : Finset ℤ) (T : Finset ℤ) :
    ∑ p ∈ (box5N A T).filter (fun p => p.1 0 = p.1 2), wgt A p.2 (p.1 0) (p.1 1)
      ≤ A.card ^ 3 * (A.card * (A.card - 1)) := by
  rw [sum_diag_reindex, diagBox_sum_eq]
  have hinner : ∀ a ∈ A, ∀ b ∈ A, ∑ c ∈ A, ∑ t ∈ T, wgt A t a b
      = A.card * ∑ t ∈ T, wgt A t a b := by
    intro a _ b _
    rw [Finset.sum_const, smul_eq_mul]
  have h2 : ∀ a ∈ A, ∀ b ∈ A, A.card * ∑ t ∈ T, wgt A t a b
      ≤ A.card * (A.card * (A.card - 1)) := by
    intro a _ b _
    exact Nat.mul_le_mul_left _ (sum_wgt_le A T a b)
  calc ∑ a ∈ A, ∑ b ∈ A, ∑ c ∈ A, ∑ t ∈ T, wgt A t a b
      = ∑ a ∈ A, ∑ b ∈ A, A.card * ∑ t ∈ T, wgt A t a b := by
        refine Finset.sum_congr rfl (fun a ha => Finset.sum_congr rfl (fun b hb => hinner a ha b hb))
    _ ≤ ∑ a ∈ A, ∑ b ∈ A, A.card * (A.card * (A.card - 1)) := by
        refine Finset.sum_le_sum (fun a ha => Finset.sum_le_sum (fun b hb => h2 a ha b hb))
    _ = A.card ^ 2 * (A.card * (A.card * (A.card - 1))) := by
        rw [Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
        ring
    _ = A.card ^ 3 * (A.card * (A.card - 1)) := by ring

/-- The `x = x'` degenerate class is `≤ L³ N³ (N(N−1))`. -/
theorem degX_le (A : Finset ℤ) (T : Finset ℤ) :
    degX A T ≤ (chordMax A) ^ 3 * (A.card ^ 3 * (A.card * (A.card - 1))) :=
  calc degX A T ≤ (chordMax A) ^ 3
        * ∑ p ∈ (box5N A T).filter (fun p => p.1 0 = p.1 2), wgt A p.2 (p.1 0) (p.1 1) :=
        degX_le_sum A T
    _ ≤ (chordMax A) ^ 3 * (A.card ^ 3 * (A.card * (A.card - 1))) :=
        Nat.mul_le_mul_left _ (sum_diag_le A T)

/-- On the `y = y'` diagonal the corner product collapses to `W(x,y)² W(x',y)²`. -/
theorem prod5N_diagY (A : Finset ℤ) {p : (Fin 4 → ℤ) × ℤ} (h : p.1 1 = p.1 3) :
    prod5N A p = wgt A p.2 (p.1 0) (p.1 1) * wgt A p.2 (p.1 2) (p.1 1)
      * wgt A p.2 (p.1 0) (p.1 1) * wgt A p.2 (p.1 2) (p.1 1) := by
  unfold prod5N
  rw [h]

/-- On the `y = y'` diagonal the corner product is at most `L³` times a single entry. -/
theorem prod5N_diagY_le (A : Finset ℤ) {p : (Fin 4 → ℤ) × ℤ} (h : p.1 1 = p.1 3) :
    prod5N A p ≤ (chordMax A) ^ 3 * wgt A p.2 (p.1 0) (p.1 1) := by
  have hw : wgt A p.2 (p.1 0) (p.1 1) ≤ chordMax A := wgt_le_chordMax A _ _ _
  have hw' : wgt A p.2 (p.1 2) (p.1 1) ≤ chordMax A := wgt_le_chordMax A _ _ _
  rw [prod5N_diagY A h]
  calc wgt A p.2 (p.1 0) (p.1 1) * wgt A p.2 (p.1 2) (p.1 1)
        * wgt A p.2 (p.1 0) (p.1 1) * wgt A p.2 (p.1 2) (p.1 1)
      = (wgt A p.2 (p.1 0) (p.1 1) * wgt A p.2 (p.1 0) (p.1 1))
        * (wgt A p.2 (p.1 2) (p.1 1) * wgt A p.2 (p.1 2) (p.1 1)) := by ring
    _ ≤ (chordMax A * wgt A p.2 (p.1 0) (p.1 1)) * (chordMax A * chordMax A) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ hw) (Nat.mul_le_mul hw' hw')
    _ = (chordMax A) ^ 3 * wgt A p.2 (p.1 0) (p.1 1) := by ring

/-- The `y = y'` class is at most `L³` times the sum of the first entry. -/
theorem degY_le_sum (A : Finset ℤ) (T : Finset ℤ) :
    degY A T ≤ (chordMax A) ^ 3 * ∑ p ∈ (box5N A T).filter (fun p => p.1 1 = p.1 3),
      wgt A p.2 (p.1 0) (p.1 1) := by
  unfold degY
  calc ∑ p ∈ (box5N A T).filter (fun p => p.1 1 = p.1 3), prod5N A p
      ≤ ∑ p ∈ (box5N A T).filter (fun p => p.1 1 = p.1 3),
          ((chordMax A) ^ 3 * wgt A p.2 (p.1 0) (p.1 1)) := by
        refine Finset.sum_le_sum (fun p hp => ?_)
        exact prod5N_diagY_le A (Finset.mem_filter.mp hp).2
    _ = (chordMax A) ^ 3 * ∑ p ∈ (box5N A T).filter (fun p => p.1 1 = p.1 3),
          wgt A p.2 (p.1 0) (p.1 1) := by rw [Finset.mul_sum]

/-- The `y`-diagonal reindexing box `(a, b, d, t)`, standing for the endpoints `(a, b, d, b)`. -/
def diagBoxY (A : Finset ℤ) (T : Finset ℤ) : Finset (((ℤ × ℤ) × ℤ) × ℤ) :=
  (((A ×ˢ A) ×ˢ A) ×ˢ T)

/-- Reindexing the `y`-diagonal class onto `(a,b,d,t)`. -/
theorem sum_diagY_reindex (A : Finset ℤ) (T : Finset ℤ) :
    ∑ p ∈ (box5N A T).filter (fun p => p.1 1 = p.1 3), wgt A p.2 (p.1 0) (p.1 1)
      = ∑ q ∈ diagBoxY A T, wgt A q.2 q.1.1.1 q.1.1.2 := by
  classical
  refine Finset.sum_bij (fun p _ => (((p.1 0, p.1 1), p.1 2), p.2)) ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨hpbox, -⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpe, hpT⟩ := Finset.mem_product.mp hpbox
    have hmem : ∀ i : Fin 4, p.1 i ∈ A := fun i => by
      have := Fintype.mem_piFinset.mp hpe i
      simpa using this
    exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr
      ⟨hmem 0, hmem 1⟩, hmem 2⟩, hpT⟩
  · intro p hp p' hp' heq
    obtain ⟨-, hp13⟩ := Finset.mem_filter.mp hp
    obtain ⟨-, hp'13⟩ := Finset.mem_filter.mp hp'
    simp only [Prod.mk.injEq] at heq
    obtain ⟨⟨⟨h0, h1⟩, h2⟩, ht⟩ := heq
    have he : p.1 = p'.1 := by
      funext i
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
      · exact hp13.symm.trans (h1.trans hp'13)
    exact Prod.ext he ht
  · intro q hq
    obtain ⟨hqmem, hqT⟩ := Finset.mem_product.mp hq
    obtain ⟨hqab, hqc⟩ := Finset.mem_product.mp hqmem
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hqab
    refine ⟨(![q.1.1.1, q.1.1.2, q.1.2, q.1.1.2], q.2), ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨?_, by simp⟩
      refine Finset.mem_product.mpr ⟨?_, hqT⟩
      refine Fintype.mem_piFinset.mpr ?_
      intro i
      fin_cases i
      · simpa using ha
      · simpa using hb
      · simpa using hqc
      · simpa using hb
    · simp
  · intro p _
    rfl

/-- The reindexed `y`-diagonal sum, unfolded. -/
theorem diagBoxY_sum_eq (A : Finset ℤ) (T : Finset ℤ) :
    ∑ q ∈ diagBoxY A T, wgt A q.2 q.1.1.1 q.1.1.2
      = ∑ a ∈ A, ∑ b ∈ A, ∑ c ∈ A, ∑ t ∈ T, wgt A t a b := by
  unfold diagBoxY
  rw [Finset.sum_product, Finset.sum_product, Finset.sum_product]

/-- **`y`-diagonal sum bound**: `Σ_{diagY} W ≤ N³ · N(N−1)`. -/
theorem sum_diagY_le (A : Finset ℤ) (T : Finset ℤ) :
    ∑ p ∈ (box5N A T).filter (fun p => p.1 1 = p.1 3), wgt A p.2 (p.1 0) (p.1 1)
      ≤ A.card ^ 3 * (A.card * (A.card - 1)) := by
  rw [sum_diagY_reindex, diagBoxY_sum_eq]
  have hinner : ∀ a ∈ A, ∀ b ∈ A, ∑ c ∈ A, ∑ t ∈ T, wgt A t a b
      = A.card * ∑ t ∈ T, wgt A t a b := by
    intro a _ b _
    rw [Finset.sum_const, smul_eq_mul]
  have h2 : ∀ a ∈ A, ∀ b ∈ A, A.card * ∑ t ∈ T, wgt A t a b
      ≤ A.card * (A.card * (A.card - 1)) := by
    intro a _ b _
    exact Nat.mul_le_mul_left _ (sum_wgt_le A T a b)
  calc ∑ a ∈ A, ∑ b ∈ A, ∑ c ∈ A, ∑ t ∈ T, wgt A t a b
      = ∑ a ∈ A, ∑ b ∈ A, A.card * ∑ t ∈ T, wgt A t a b := by
        refine Finset.sum_congr rfl (fun a ha => Finset.sum_congr rfl (fun b hb => hinner a ha b hb))
    _ ≤ ∑ a ∈ A, ∑ b ∈ A, A.card * (A.card * (A.card - 1)) := by
        refine Finset.sum_le_sum (fun a ha => Finset.sum_le_sum (fun b hb => h2 a ha b hb))
    _ = A.card ^ 2 * (A.card * (A.card * (A.card - 1))) := by
        rw [Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
        ring
    _ = A.card ^ 3 * (A.card * (A.card - 1)) := by ring

/-- The `y = y'` degenerate class is `≤ L³ N³ (N(N−1))`. -/
theorem degY_le (A : Finset ℤ) (T : Finset ℤ) :
    degY A T ≤ (chordMax A) ^ 3 * (A.card ^ 3 * (A.card * (A.card - 1))) :=
  calc degY A T ≤ (chordMax A) ^ 3
        * ∑ p ∈ (box5N A T).filter (fun p => p.1 1 = p.1 3), wgt A p.2 (p.1 0) (p.1 1) :=
        degY_le_sum A T
    _ ≤ (chordMax A) ^ 3 * (A.card ^ 3 * (A.card * (A.card - 1))) :=
        Nat.mul_le_mul_left _ (sum_diagY_le A T)

/-- **Block 2 complete** (`#5737` §4a): the full rectangle sum is at most `L⁶ 𝒬(V) + 2L³N⁴(N−1)`. -/
theorem rSum5All_le (A : Finset ℤ) (T : Finset ℤ) :
    rSum5All A T
      ≤ (chordMax A) ^ 6 * rectCount (cubeDiffs A)
        + 2 * ((chordMax A) ^ 3 * (A.card ^ 3 * (A.card * (A.card - 1)))) := by
  have h1 := rSum5All_le_split A T
  have h2 := rSum5N_le_rectCount A T
  have h3 := degX_le A T
  have h4 := degY_le A T
  omega

/-- The same bound with the degenerate term simplified to `2L³N⁵`. -/
theorem rSum5All_le' (A : Finset ℤ) (T : Finset ℤ) :
    rSum5All A T
      ≤ (chordMax A) ^ 6 * rectCount (cubeDiffs A) + 2 * ((chordMax A) ^ 3 * A.card ^ 5) := by
  have h := rSum5All_le A T
  have hle : A.card ^ 3 * (A.card * (A.card - 1)) ≤ A.card ^ 5 := by
    have h1 : A.card * (A.card - 1) ≤ A.card * A.card := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    calc A.card ^ 3 * (A.card * (A.card - 1)) ≤ A.card ^ 3 * (A.card * A.card) :=
          Nat.mul_le_mul_left _ h1
      _ = A.card ^ 5 := by ring
  have h3 : (chordMax A) ^ 3 * (A.card ^ 3 * (A.card * (A.card - 1)))
      ≤ (chordMax A) ^ 3 * A.card ^ 5 := Nat.mul_le_mul_left _ hle
  omega

/-! #### The final reindexing: `rSum` versus the five-tuple sum -/

/-- `rSum` as a sum over the endpoint box. -/
theorem rSum_eq_eBox (A : Finset ℤ) (t : ℤ) :
    rSum A t = ∑ e ∈ eBox A, prod5N A (e, t) := by
  classical
  have hL : rSum A t = ∑ r ∈ ((A ×ˢ A) ×ˢ (A ×ˢ A)),
      (wgt A t r.2.1 r.1.1 * wgt A t r.2.2 r.1.1 * wgt A t r.2.1 r.1.2
        * wgt A t r.2.2 r.1.2) := by
    unfold rSum
    calc ∑ y ∈ A, ∑ y' ∈ A, ∑ x ∈ A, ∑ x' ∈ A,
          (wgt A t x y * wgt A t x' y * wgt A t x y' * wgt A t x' y')
        = ∑ p ∈ A ×ˢ A, ∑ x ∈ A, ∑ x' ∈ A,
            (wgt A t x p.1 * wgt A t x' p.1 * wgt A t x p.2 * wgt A t x' p.2) :=
          (Finset.sum_product A A (fun p : ℤ × ℤ => ∑ x ∈ A, ∑ x' ∈ A,
            (wgt A t x p.1 * wgt A t x' p.1 * wgt A t x p.2 * wgt A t x' p.2))).symm
      _ = ∑ p ∈ A ×ˢ A, ∑ q ∈ A ×ˢ A,
            (wgt A t q.1 p.1 * wgt A t q.2 p.1 * wgt A t q.1 p.2 * wgt A t q.2 p.2) := by
          refine Finset.sum_congr rfl (fun p _ => ?_)
          exact (Finset.sum_product A A (fun q : ℤ × ℤ =>
            (wgt A t q.1 p.1 * wgt A t q.2 p.1 * wgt A t q.1 p.2 * wgt A t q.2 p.2))).symm
      _ = ∑ r ∈ ((A ×ˢ A) ×ˢ (A ×ˢ A)),
            (wgt A t r.2.1 r.1.1 * wgt A t r.2.2 r.1.1 * wgt A t r.2.1 r.1.2
              * wgt A t r.2.2 r.1.2) :=
          (Finset.sum_product (A ×ˢ A) (A ×ˢ A) (fun r : (ℤ × ℤ) × (ℤ × ℤ) =>
            (wgt A t r.2.1 r.1.1 * wgt A t r.2.2 r.1.1 * wgt A t r.2.1 r.1.2
              * wgt A t r.2.2 r.1.2))).symm
  rw [hL]
  refine Finset.sum_bij
    (fun (r : (ℤ × ℤ) × (ℤ × ℤ)) _ => (![r.2.1, r.1.1, r.2.2, r.1.2] : Fin 4 → ℤ)) ?_ ?_ ?_ ?_
  · intro r hr
    obtain ⟨hr1, hr2⟩ := Finset.mem_product.mp hr
    obtain ⟨hy, hy'⟩ := Finset.mem_product.mp hr1
    obtain ⟨hx, hx'⟩ := Finset.mem_product.mp hr2
    refine Fintype.mem_piFinset.mpr ?_
    intro i
    fin_cases i
    · simpa using hx
    · simpa using hy
    · simpa using hx'
    · simpa using hy'
  · intro r _ r' _ heq
    have h0 := congrArg (fun e : Fin 4 → ℤ => e 0) heq
    have h1 := congrArg (fun e : Fin 4 → ℤ => e 1) heq
    have h2 := congrArg (fun e : Fin 4 → ℤ => e 2) heq
    have h3 := congrArg (fun e : Fin 4 → ℤ => e 3) heq
    obtain ⟨⟨r11, r12⟩, ⟨r21, r22⟩⟩ := r
    obtain ⟨⟨s11, s12⟩, ⟨s21, s22⟩⟩ := r'
    exact Prod.ext (Prod.ext (by simpa using h1) (by simpa using h3))
      (Prod.ext (by simpa using h0) (by simpa using h2))
  · intro e he
    have hmem : ∀ i : Fin 4, e i ∈ A := fun i => by
      have := Fintype.mem_piFinset.mp he i
      simpa using this
    refine ⟨((e 1, e 3), (e 0, e 2)), ?_, ?_⟩
    · exact Finset.mem_product.mpr
        ⟨Finset.mem_product.mpr ⟨hmem 1, hmem 3⟩, Finset.mem_product.mpr ⟨hmem 0, hmem 2⟩⟩
    · funext i
      fin_cases i <;> rfl
  · intro r _
    simp only [prod5N]
    rfl

/-- **The reindexing**: the `t`-sum of `rSum` is the five-tuple sum. -/
theorem sum_rSum_eq_rSum5All (A : Finset ℤ) (T : Finset ℤ) :
    ∑ t ∈ T, rSum A t = rSum5All A T := by
  have h1 : rSum5All A T = ∑ e ∈ eBox A, ∑ t ∈ T, prod5N A (e, t) := by
    unfold rSum5All box5N
    exact Finset.sum_product (eBox A) T (fun p : (Fin 4 → ℤ) × ℤ => prod5N A p)
  calc ∑ t ∈ T, rSum A t = ∑ t ∈ T, ∑ e ∈ eBox A, prod5N A (e, t) :=
        Finset.sum_congr rfl (fun t _ => rSum_eq_eBox A t)
    _ = ∑ e ∈ eBox A, ∑ t ∈ T, prod5N A (e, t) := Finset.sum_comm
    _ = rSum5All A T := h1.symm

/-- **The integer form of the reconstruction (§6).**
`(Σ_t S_t²)³ ≤ L⁶N¹²𝒬(V) + 2L³N¹⁷`, whence `E_* ≤ L²N⁴𝒬(V)^{1/3} + 2^{1/3}LN^{17/3}`
without any use of the Hölder API. -/
theorem sSum_cube_le_six (A : Finset ℤ) (T : Finset ℤ) :
    (∑ t ∈ T, (sSum A t : ℝ) ^ 2) ^ 3
      ≤ (chordMax A : ℝ) ^ 6 * (A.card : ℝ) ^ 12 * (rectCount (cubeDiffs A) : ℝ)
        + 2 * ((chordMax A : ℝ) ^ 3 * (A.card : ℝ) ^ 17) := by
  have h1 := sSum_cube_le_rSum A T
  -- the rectangle sum, cast to `ℝ`
  have h2 : (∑ t ∈ T, (rSum A t : ℝ))
      ≤ (chordMax A : ℝ) ^ 6 * (rectCount (cubeDiffs A) : ℝ)
        + 2 * ((chordMax A : ℝ) ^ 3 * (A.card : ℝ) ^ 5) := by
    have hnat := rSum5All_le' A T
    have hcast1 : ((∑ t ∈ T, rSum A t : ℕ) : ℝ) = ∑ t ∈ T, (rSum A t : ℝ) := by
      push_cast; ring
    have hcast2 : ((rSum5All A T : ℕ) : ℝ)
        = ((∑ t ∈ T, rSum A t : ℕ) : ℝ) := by rw [sum_rSum_eq_rSum5All]
    have hcast3 : (((chordMax A) ^ 6 * rectCount (cubeDiffs A)
        + 2 * ((chordMax A) ^ 3 * A.card ^ 5) : ℕ) : ℝ)
        = (chordMax A : ℝ) ^ 6 * (rectCount (cubeDiffs A) : ℝ)
          + 2 * ((chordMax A : ℝ) ^ 3 * (A.card : ℝ) ^ 5) := by
      push_cast; ring
    calc (∑ t ∈ T, (rSum A t : ℝ))
        = ((rSum5All A T : ℕ) : ℝ) := by rw [← hcast1, ← hcast2]
      _ ≤ (((chordMax A) ^ 6 * rectCount (cubeDiffs A)
            + 2 * ((chordMax A) ^ 3 * A.card ^ 5) : ℕ) : ℝ) := by exact_mod_cast hnat
      _ = (chordMax A : ℝ) ^ 6 * (rectCount (cubeDiffs A) : ℝ)
            + 2 * ((chordMax A : ℝ) ^ 3 * (A.card : ℝ) ^ 5) := hcast3
  -- the total mass bound, squared
  have h3 : (∑ t ∈ T, (sSum A t : ℝ)) ^ 2 ≤ ((A.card : ℝ) ^ 4) ^ 2 := by
    have hnat := sum_sSum_le A T
    have hcast : ((∑ t ∈ T, sSum A t : ℕ) : ℝ) = ∑ t ∈ T, (sSum A t : ℝ) := by
      push_cast; ring
    have hle : (∑ t ∈ T, (sSum A t : ℝ)) ≤ (A.card : ℝ) ^ 4 := by
      rw [← hcast]
      exact_mod_cast hnat
    have h0 : (0 : ℝ) ≤ ∑ t ∈ T, (sSum A t : ℝ) := by positivity
    nlinarith [hle, h0]
  -- the rectangle sum is nonnegative
  have h4 : (0 : ℝ) ≤ ∑ t ∈ T, (rSum A t : ℝ) := by positivity
  have h5 : (0 : ℝ) ≤ ∑ t ∈ T, (sSum A t : ℝ) := by positivity
  have h6 : (0 : ℝ) ≤ (A.card : ℝ) ^ 4 := by positivity
  calc (∑ t ∈ T, (sSum A t : ℝ) ^ 2) ^ 3
      ≤ (∑ t ∈ T, (sSum A t : ℝ)) ^ 2
          * ((A.card : ℝ) ^ 4 * ∑ t ∈ T, (rSum A t : ℝ)) := h1
    _ ≤ ((A.card : ℝ) ^ 4) ^ 2
          * ((A.card : ℝ) ^ 4
            * ((chordMax A : ℝ) ^ 6 * (rectCount (cubeDiffs A) : ℝ)
              + 2 * ((chordMax A : ℝ) ^ 3 * (A.card : ℝ) ^ 5))) := by
        refine mul_le_mul h3 ?_ ?_ ?_
        · refine mul_le_mul_of_nonneg_left h2 h6
        · exact mul_nonneg h6 (by positivity)
        · exact sq_nonneg _
    _ = (chordMax A : ℝ) ^ 6 * (A.card : ℝ) ^ 12 * (rectCount (cubeDiffs A) : ℝ)
          + 2 * ((chordMax A : ℝ) ^ 3 * (A.card : ℝ) ^ 17) := by ring

/-! #### The bivariate value-sum bound (CMR §3): affine normalisation of a cubic

With `P(X) = aX³ + bX² + cX + e`, `U = 3au + b`, `B₀ = 9ac − 3b²` and `C₀ = 27a²e + 2b³ − 9abc`,
one has `27a²P(u) = U³ + B₀U + C₀`, hence the value-sum factorisation
`27a²(P(u)+P(v)) − 2C₀ = (U+V)(U² − UV + V² + B₀)`. -/

/-- **Affine normalisation**: `27a²P(u) = U³ + B₀U + C₀`. -/
theorem cubic_affine (a b c e u : ℤ) :
    27 * a ^ 2 * (a * u ^ 3 + b * u ^ 2 + c * u + e)
      = (3 * a * u + b) ^ 3 + (9 * a * c - 3 * b ^ 2) * (3 * a * u + b)
        + (27 * a ^ 2 * e + 2 * b ^ 3 - 9 * a * b * c) := by ring

/-- **The value-sum factorisation**: `27a²(P(u)+P(v)) − 2C₀ = (U+V)(U² − UV + V² + B₀)`. -/
theorem cubic_value_sum_factor (a b c e u v : ℤ) :
    27 * a ^ 2 * ((a * u ^ 3 + b * u ^ 2 + c * u + e) + (a * v ^ 3 + b * v ^ 2 + c * v + e))
        - 2 * (27 * a ^ 2 * e + 2 * b ^ 3 - 9 * a * b * c)
      = ((3 * a * u + b) + (3 * a * v + b))
        * ((3 * a * u + b) ^ 2 - (3 * a * u + b) * (3 * a * v + b) + (3 * a * v + b) ^ 2
          + (9 * a * c - 3 * b ^ 2)) := by ring

/-- The sum of the affine images determines `u + v`: `U + V = 3a(u+v) + 2b`. -/
theorem affine_sum (a b u v : ℤ) :
    (3 * a * u + b) + (3 * a * v + b) = 3 * a * (u + v) + 2 * b := by ring

/-- The product of the affine images is determined by `U + V` and `UV`'s substitute:
`U² − UV + V² = (U+V)² − 3UV`. -/
theorem affine_sq_sub (U V : ℤ) : U ^ 2 - U * V + V ^ 2 = (U + V) ^ 2 - 3 * (U * V) := by ring

/-- **Pairs with prescribed sum and product are the two roots** — hence at most a swap. -/
theorem pair_eq_or_swap {U V U' V' : ℤ} (h1 : U' + V' = U + V) (h2 : U' * V' = U * V) :
    (U' = U ∧ V' = V) ∨ (U' = V ∧ V' = U) := by
  have hU : (U' - U) * (U' - V) = 0 := by
    have hexp : (U' - U) * (U' - V) = U' * U' - U' * (U + V) + U * V := by ring
    rw [hexp]
    calc U' * U' - U' * (U + V) + U * V = U' * U' - U' * (U' + V') + U' * V' := by rw [h1, h2]
      _ = 0 := by ring
  have hV : (V' - U) * (V' - V) = 0 := by
    have hexp : (V' - U) * (V' - V) = V' * V' - V' * (U + V) + U * V := by ring
    rw [hexp]
    calc V' * V' - V' * (U + V) + U * V = V' * V' - V' * (U' + V') + U' * V' := by rw [h1, h2]
      _ = 0 := by ring
  rcases mul_eq_zero.mp hU with hU1 | hU1
  · -- `U' = U`
    have hU' : U' = U := by linarith
    have hV' : V' = V := by linarith
    exact Or.inl ⟨hU', hV'⟩
  · -- `U' = V`
    have hU' : U' = V := by linarith
    have hV' : V' = U := by linarith
    exact Or.inr ⟨hU', hV'⟩

/-- The bivariate value-sum fibre of a cubic: pairs `(u,v) ∈ A²` with `P(u) + P(v) = t`. -/
def valueSumFibre (a b c e : ℤ) (A : Finset ℤ) (t : ℤ) : Finset (ℤ × ℤ) :=
  (A ×ˢ A).filter (fun p : ℤ × ℤ =>
    a * p.1 ^ 3 + b * p.1 ^ 2 + c * p.1 + e
      + (a * p.2 ^ 3 + b * p.2 ^ 2 + c * p.2 + e) = t)

/-- The affine normalisation applied to the fibre: the sum of the affine images divides `N`. -/
theorem valueSum_dvd {a b c e : ℤ} {A : Finset ℤ} {t : ℤ} {p : ℤ × ℤ}
    (hp : p ∈ valueSumFibre a b c e A t) :
    ((3 * a * p.1 + b) + (3 * a * p.2 + b))
      ∣ (27 * a ^ 2 * t - 2 * (27 * a ^ 2 * e + 2 * b ^ 3 - 9 * a * b * c)) := by
  obtain ⟨-, hpv⟩ := Finset.mem_filter.mp hp
  refine ⟨((3 * a * p.1 + b) ^ 2 - (3 * a * p.1 + b) * (3 * a * p.2 + b)
    + (3 * a * p.2 + b) ^ 2 + (9 * a * c - 3 * b ^ 2)), ?_⟩
  have hfac := cubic_value_sum_factor a b c e p.1 p.2
  rw [hpv] at hfac
  exact hfac

/-- The difference of the two affine images, squared-friendly form. -/
theorem affine_diff_sq (a b u v : ℤ) :
    (3 * a * u + b) - (3 * a * v + b) = 3 * a * (u - v) := by ring

/-- Dividing out the nondegenerate linear factor: `3a·x + b = 3a·y + b` forces `x = y`. -/
theorem affine_inj (ha : a ≠ 0) {x y : ℤ} (h : 3 * a * x + b = 3 * a * y + b) : x = y := by
  have hAz : (3 * a : ℤ) ≠ 0 := by
    intro hh
    exact ha (by linarith [hh])
  have h0 : 3 * a * (x - y) = 0 := by linarith
  rcases mul_eq_zero.mp h0 with h1 | h1
  · exact absurd h1 hAz
  · exact sub_eq_zero.mp h1

/-- **At most two fibre elements per prescribed affine sum** (the affine sum being nonzero). -/
theorem valueSum_fibre_le_two {a b c e : ℤ} (ha : a ≠ 0) {A : Finset ℤ} {t : ℤ}
    {p₀ : ℤ × ℤ} (hp₀ : p₀ ∈ valueSumFibre a b c e A t)
    (hd : (3 * a * p₀.1 + b) + (3 * a * p₀.2 + b) ≠ 0)
    {p : ℤ × ℤ} (hp : p ∈ valueSumFibre a b c e A t)
    (hsame : (3 * a * p.1 + b) + (3 * a * p.2 + b)
      = (3 * a * p₀.1 + b) + (3 * a * p₀.2 + b)) :
    p = p₀ ∨ p = (p₀.2, p₀.1) := by
  obtain ⟨-, hv0⟩ := Finset.mem_filter.mp hp₀
  obtain ⟨-, hv⟩ := Finset.mem_filter.mp hp
  have hfac0 := cubic_value_sum_factor a b c e p₀.1 p₀.2
  have hfac := cubic_value_sum_factor a b c e p.1 p.2
  rw [hv0] at hfac0
  rw [hv] at hfac
  -- the second factors coincide
  have hF : ((3 * a * p.1 + b) ^ 2 - (3 * a * p.1 + b) * (3 * a * p.2 + b)
        + (3 * a * p.2 + b) ^ 2 + (9 * a * c - 3 * b ^ 2))
      = ((3 * a * p₀.1 + b) ^ 2 - (3 * a * p₀.1 + b) * (3 * a * p₀.2 + b)
        + (3 * a * p₀.2 + b) ^ 2 + (9 * a * c - 3 * b ^ 2)) := by
    have hmul : ((3 * a * p₀.1 + b) + (3 * a * p₀.2 + b))
          * ((3 * a * p₀.1 + b) ^ 2 - (3 * a * p₀.1 + b) * (3 * a * p₀.2 + b)
            + (3 * a * p₀.2 + b) ^ 2 + (9 * a * c - 3 * b ^ 2))
        = ((3 * a * p.1 + b) + (3 * a * p.2 + b))
          * ((3 * a * p.1 + b) ^ 2 - (3 * a * p.1 + b) * (3 * a * p.2 + b)
            + (3 * a * p.2 + b) ^ 2 + (9 * a * c - 3 * b ^ 2)) := by
      rw [← hfac0, ← hfac]
    rw [hsame] at hmul
    exact (mul_left_cancel₀ hd hmul).symm
  -- read it through the sum-of-squares identity to get the products
  have hprod : (3 * a * p.1 + b) * (3 * a * p.2 + b)
      = (3 * a * p₀.1 + b) * (3 * a * p₀.2 + b) := by
    have e1 := affine_sq_sub (3 * a * p.1 + b) (3 * a * p.2 + b)
    have e2 := affine_sq_sub (3 * a * p₀.1 + b) (3 * a * p₀.2 + b)
    rw [e1, e2] at hF
    rw [hsame] at hF
    linarith
  rcases pair_eq_or_swap hsame hprod with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl (Prod.ext (affine_inj ha h1) (affine_inj ha h2))
  · exact Or.inr (Prod.ext (affine_inj ha h1) (affine_inj ha h2))

/-- A set of (nonzero) divisors of `N` has at most twice the number of positive divisors. -/
theorem int_dvd_card_le (N : ℤ) (hN : N ≠ 0) (S : Finset ℤ) (h : ∀ b ∈ S, b ∣ N) :
    S.card ≤ 2 * N.natAbs.divisors.card := by
  classical
  have hsub : ∀ b ∈ S, b.natAbs ∈ N.natAbs.divisors := by
    intro b hb
    obtain ⟨k, hk⟩ := h b hb
    refine Nat.mem_divisors.mpr ⟨?_, Int.natAbs_ne_zero.mpr hN⟩
    refine ⟨k.natAbs, ?_⟩
    rw [hk, Int.natAbs_mul]
  have hfib : ∀ d ∈ N.natAbs.divisors, (S.filter (fun b => b.natAbs = d)).card ≤ 2 := by
    intro d _
    have hsub2 : S.filter (fun b => b.natAbs = d) ⊆ ({(d : ℤ), -((d : ℤ))} : Finset ℤ) := by
      intro b hb
      obtain ⟨-, hbd⟩ := Finset.mem_filter.mp hb
      obtain ⟨n, hn | hn⟩ := Int.eq_nat_or_neg b
      · rw [Finset.mem_insert, Finset.mem_singleton]
        left
        have hnd : n = d := by rw [hn] at hbd; simpa using hbd
        rw [hn, hnd]
      · rw [Finset.mem_insert, Finset.mem_singleton]
        right
        have hnd : n = d := by rw [hn] at hbd; simpa using hbd
        rw [hn, hnd]
    calc (S.filter (fun b => b.natAbs = d)).card
        ≤ ({(d : ℤ), -((d : ℤ))} : Finset ℤ).card := Finset.card_le_card hsub2
      _ ≤ 2 := by
          have h1 : ({(d : ℤ), -((d : ℤ))} : Finset ℤ).card
              ≤ ({-((d : ℤ))} : Finset ℤ).card + 1 :=
            Finset.card_insert_le ((d : ℤ)) ({-((d : ℤ))} : Finset ℤ)
          have h2 : ({-((d : ℤ))} : Finset ℤ).card = 1 := Finset.card_singleton _
          omega
  have hcard : S.card
      = ∑ d ∈ S.image (fun b => b.natAbs), (S.filter (fun b => b.natAbs = d)).card :=
    Finset.card_eq_sum_card_fiberwise (fun b hb => Finset.mem_image_of_mem _ hb)
  calc S.card = ∑ d ∈ S.image (fun b => b.natAbs), (S.filter (fun b => b.natAbs = d)).card := hcard
    _ ≤ ∑ d ∈ S.image (fun b => b.natAbs), 2 := by
        refine Finset.sum_le_sum (fun d hd => ?_)
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hd
        exact hfib b.natAbs (hsub b hb)
    _ = (S.image (fun b => b.natAbs)).card * 2 := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ N.natAbs.divisors.card * 2 := by
        refine Nat.mul_le_mul_right _ ?_
        refine Finset.card_le_card ?_
        intro d hd
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hd
        exact hsub b hb
    _ = 2 * N.natAbs.divisors.card := by ring

/-- **The bivariate value-sum bound** (CMR §3): the number of pairs `(u,v) ∈ A²` with
`P(u) + P(v) = t` is at most `4 τ(|27a²t − 2C₀|)`. -/
theorem valueSum_card_le {a b c e : ℤ} (ha : a ≠ 0) (A : Finset ℤ) (t : ℤ)
    (hN : 27 * a ^ 2 * t - 2 * (27 * a ^ 2 * e + 2 * b ^ 3 - 9 * a * b * c) ≠ 0) :
    (valueSumFibre a b c e A t).card
      ≤ 4 * (27 * a ^ 2 * t - 2 * (27 * a ^ 2 * e + 2 * b ^ 3 - 9 * a * b * c)).natAbs.divisors.card := by
  classical
  have hdvd : ∀ p ∈ valueSumFibre a b c e A t,
      ((3 * a * p.1 + b) + (3 * a * p.2 + b))
        ∣ (27 * a ^ 2 * t - 2 * (27 * a ^ 2 * e + 2 * b ^ 3 - 9 * a * b * c)) :=
    fun p hp => valueSum_dvd hp
  have hne : ∀ p ∈ valueSumFibre a b c e A t,
      ((3 * a * p.1 + b) + (3 * a * p.2 + b)) ≠ 0 := by
    intro p hp h0
    obtain ⟨k, hk⟩ := hdvd p hp
    rw [h0, zero_mul] at hk
    exact hN hk
  have hfib : ∀ d ∈ (valueSumFibre a b c e A t).image
        (fun p => (3 * a * p.1 + b) + (3 * a * p.2 + b)),
      ((valueSumFibre a b c e A t).filter
        (fun p => (3 * a * p.1 + b) + (3 * a * p.2 + b) = d)).card ≤ 2 := by
    intro d _
    by_cases hemp : ((valueSumFibre a b c e A t).filter
        (fun p => (3 * a * p.1 + b) + (3 * a * p.2 + b) = d)).card = 0
    · rw [hemp]; omega
    · obtain ⟨p₀, hp₀mem⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hemp)
      have hp₀ : p₀ ∈ valueSumFibre a b c e A t := (Finset.mem_filter.mp hp₀mem).1
      have hd0 : (3 * a * p₀.1 + b) + (3 * a * p₀.2 + b) ≠ 0 := hne p₀ hp₀
      have hsub : ((valueSumFibre a b c e A t).filter
            (fun p => (3 * a * p.1 + b) + (3 * a * p.2 + b) = d))
          ⊆ ({p₀, (p₀.2, p₀.1)} : Finset (ℤ × ℤ)) := by
        intro p hp
        obtain ⟨hpm, hpd⟩ := Finset.mem_filter.mp hp
        have hsame : (3 * a * p.1 + b) + (3 * a * p.2 + b)
            = (3 * a * p₀.1 + b) + (3 * a * p₀.2 + b) := by
          rw [hpd]
          exact ((Finset.mem_filter.mp hp₀mem).2).symm
        rcases valueSum_fibre_le_two ha hp₀ hd0 hpm hsame with h | h
        · rw [Finset.mem_insert, Finset.mem_singleton]; left; exact h
        · rw [Finset.mem_insert, Finset.mem_singleton]; right; exact h
      calc ((valueSumFibre a b c e A t).filter
            (fun p => (3 * a * p.1 + b) + (3 * a * p.2 + b) = d)).card
          ≤ ({p₀, (p₀.2, p₀.1)} : Finset (ℤ × ℤ)).card := Finset.card_le_card hsub
        _ ≤ 2 := by
            have h1 : ({p₀, (p₀.2, p₀.1)} : Finset (ℤ × ℤ)).card
                ≤ ({(p₀.2, p₀.1)} : Finset (ℤ × ℤ)).card + 1 :=
              Finset.card_insert_le p₀ ({(p₀.2, p₀.1)} : Finset (ℤ × ℤ))
            have h2 : ({(p₀.2, p₀.1)} : Finset (ℤ × ℤ)).card = 1 := Finset.card_singleton _
            omega
  have himage : ((valueSumFibre a b c e A t).image
        (fun p => (3 * a * p.1 + b) + (3 * a * p.2 + b))).card
      ≤ 2 * (27 * a ^ 2 * t - 2 * (27 * a ^ 2 * e + 2 * b ^ 3 - 9 * a * b * c)).natAbs.divisors.card :=
    int_dvd_card_le _ hN _ (fun b hb => by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hb
      exact hdvd p hp)
  have hcard : (valueSumFibre a b c e A t).card
      = ∑ d ∈ (valueSumFibre a b c e A t).image
          (fun p => (3 * a * p.1 + b) + (3 * a * p.2 + b)),
          ((valueSumFibre a b c e A t).filter
            (fun p => (3 * a * p.1 + b) + (3 * a * p.2 + b) = d)).card :=
    Finset.card_eq_sum_card_fiberwise (fun p hp => Finset.mem_image_of_mem _ hp)
  have step1 : (valueSumFibre a b c e A t).card
      ≤ ∑ d ∈ (valueSumFibre a b c e A t).image
          (fun p => (3 * a * p.1 + b) + (3 * a * p.2 + b)), 2 := by
    rw [hcard]
    exact Finset.sum_le_sum hfib
  have step2 : (∑ d ∈ (valueSumFibre a b c e A t).image
        (fun p => (3 * a * p.1 + b) + (3 * a * p.2 + b)), 2)
      = ((valueSumFibre a b c e A t).image
          (fun p => (3 * a * p.1 + b) + (3 * a * p.2 + b))).card * 2 := by
    rw [Finset.sum_const, smul_eq_mul]
  have step3 : ((valueSumFibre a b c e A t).image
        (fun p => (3 * a * p.1 + b) + (3 * a * p.2 + b))).card * 2
      ≤ (2 * (27 * a ^ 2 * t - 2 * (27 * a ^ 2 * e + 2 * b ^ 3 - 9 * a * b * c)).natAbs.divisors.card) * 2 :=
    Nat.mul_le_mul_right _ himage
  have step4 : (2 * (27 * a ^ 2 * t - 2 * (27 * a ^ 2 * e + 2 * b ^ 3 - 9 * a * b * c)).natAbs.divisors.card) * 2
      = 4 * (27 * a ^ 2 * t - 2 * (27 * a ^ 2 * e + 2 * b ^ 3 - 9 * a * b * c)).natAbs.divisors.card := by
    ring
  exact le_trans step1 (le_trans (le_of_eq step2) (le_trans step3 (le_of_eq step4)))

/-! #### HRPC's `L_F`: the second-order energy of an `h`-difference count

`L_F(Z;H) = max_h ‖w_{h,F} * w_{h,F}‖²_{ℓ²}`. The two abstract inequalities below are its whole
content: the energy is bounded below by `(total mass)² / (support size)` and above by
`(max multiplicity) × (total mass)`. Applied with `r(t) ≤ r₂(4t) ≤ 4τ(4t) ≪ M^ε` — which holds
for **every** `Z`, since `i ↦ 2z_i + h` is injective — these give `(n−h)² ≤ L_F ≪_ε M'^ε n²`,
i.e. HRPC's `𝒯₄` at the optimal `η₀ = 2/3 − ε`. -/

/-- The convolution (second-order) multiplicity of a difference count. -/
def convMult (w : ℤ → ℕ) (S : Finset ℤ) (t : ℤ) : ℕ :=
  ∑ d ∈ S, w d * w (t - d)

/-- The second-order energy `‖w * w‖²`. -/
def convE (w : ℤ → ℕ) (S : Finset ℤ) : ℕ :=
  ∑ t ∈ S, convMult w S t ^ 2

/-- **Energy dominates mass** (Cauchy–Schwarz): `(Σ r)² ≤ #S · Σ r²`. -/
theorem convE_ge (w : ℤ → ℕ) (S : Finset ℤ) :
    (∑ t ∈ S, convMult w S t) ^ 2 ≤ S.card * convE w S :=
  sq_sum_le_card_mul_sum_sq (s := S) (f := fun t => convMult w S t)

/-- **Energy versus maximal multiplicity**: `Σ r² ≤ (max r)(Σ r)`. -/
theorem convE_le (w : ℤ → ℕ) (S : Finset ℤ) (M : ℕ)
    (hM : ∀ t ∈ S, convMult w S t ≤ M) :
    convE w S ≤ M * ∑ t ∈ S, convMult w S t := by
  calc convE w S = ∑ t ∈ S, convMult w S t ^ 2 := rfl
    _ ≤ ∑ t ∈ S, M * convMult w S t := by
        refine Finset.sum_le_sum (fun t ht => ?_)
        rw [pow_two]
        exact Nat.mul_le_mul_right _ (hM t ht)
    _ = M * ∑ t ∈ S, convMult w S t := by rw [Finset.mul_sum]

/-! #### HRPC §2.1 in integer form: the `h`-step difference of a cubic is a shifted square

`4(F(z+h) − F(z)) = 3h(2z+h)² + h³ + 4κh`. Note the hypothesis: the index step and the value
step coincide (`z_{i+h} = z_i + h`), so this yields HRPC's `𝒯₄` for arithmetic progressions
(with value step `hq`); the general-`Z` case of `𝒯₄` remains open, as recorded in
`REVIEW-HANDOFF-HRPC-ETA0.md` §3. -/

/-- **HRPC §2.1** (integer form, avoiding the half-integer `z + h/2`). -/
theorem cubic_step_diff (κ z h : ℤ) :
    4 * ((z + h) ^ 3 + κ * (z + h) - (z ^ 3 + κ * z))
      = 3 * h * (2 * z + h) ^ 2 + h ^ 3 + 4 * κ * h := by ring

/-- The shifted square is injective in `z` for `h ≠ 0` up to sign, hence the difference
determines `(2z+h)²`; this is the injection behind `r(t) ≤ r₂(4t)` in the AP case. -/
theorem step_diff_determines_sq (κ z z' h : ℤ) (hh : h ≠ 0)
    (hd : (z + h) ^ 3 + κ * (z + h) - (z ^ 3 + κ * z)
      = (z' + h) ^ 3 + κ * (z' + h) - (z' ^ 3 + κ * z')) :
    (2 * z + h) ^ 2 = (2 * z' + h) ^ 2 := by
  have h1 := cubic_step_diff κ z h
  have h2 := cubic_step_diff κ z' h
  have h3 : 3 * h * (2 * z + h) ^ 2 = 3 * h * (2 * z' + h) ^ 2 := by
    linarith
  have h3h : (3 * h : ℤ) ≠ 0 := by
    intro hzero
    exact hh (by linarith [hzero])
  have := mul_left_cancel₀ h3h h3
  exact this

end CubicSupport

/-! ### Rectangle rigidity for cubic values (ported, with attribution)

Source: `Flatseafly/goldbach-eighth-moment-notes`,
`lean/DraftCubicMahlerAffineProof.lean` — theorem `cubic_triple_rectangle_fiber_bound`
and the support lemmas it needs (`signedDivisors*`, `cubic_eval_eq`, `cubic_depress`,
`triple_newton_poly_eq`). Copied verbatim so that this file stays self-contained.

The content: if `(u1,u2,u3,h,k)` has the four corner value-sums `T00, T10, T01, T11` over
the rectangle `{0,h} × {0,k}` and `Δ = T11 - T10 - T01 + T00 ≠ 0`, then there are at most
`24 τ(|Δ|)²` such tuples. This is the rectangle-rigidity input behind the `D8`
reduction's violation bounds. -/

open Finset Polynomial Classical

namespace RectangleRigidity


private def signedDivisors (u : ℤ) : Finset ℤ :=
  (u.natAbs.divisors.image fun d : ℕ => (d : ℤ)) ∪
    (u.natAbs.divisors.image fun d : ℕ => -(d : ℤ))

private theorem signedDivisors_card (u : ℤ) :
    (signedDivisors u).card ≤ 2 * u.natAbs.divisors.card := by
  unfold signedDivisors
  rw [two_mul]
  exact (Finset.card_union_le _ _).trans
    (Nat.add_le_add Finset.card_image_le Finset.card_image_le)

private theorem signedDivisors_mem {u h : ℤ} (hu : u ≠ 0) (hd : h ∣ u) :
    h ∈ signedDivisors u := by
  have habs : u.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hu
  have hh : h.natAbs ∈ u.natAbs.divisors :=
    Nat.mem_divisors.mpr ⟨Int.natAbs_dvd_natAbs.mpr hd, habs⟩
  unfold signedDivisors
  by_cases hn : 0 ≤ h
  · exact mem_union_left _ (mem_image.mpr ⟨h.natAbs, hh, Int.natAbs_of_nonneg hn⟩)
  · exact mem_union_right _ (mem_image.mpr ⟨h.natAbs, hh,
      (Int.eq_neg_natAbs_of_nonpos (le_of_not_ge hn)).symm⟩)

private theorem signedDivisors_ne_zero {u h : ℤ} (hh : h ∈ signedDivisors u) : h ≠ 0 := by
  have hpos {n : ℕ} (hn : n ∈ u.natAbs.divisors) : 0 < n := Nat.pos_of_mem_divisors hn
  unfold signedDivisors at hh
  rcases mem_union.mp hh with hh | hh
  · obtain ⟨n, hn, rfl⟩ := mem_image.mp hh
    exact Int.ofNat_ne_zero.mpr (hpos hn).ne'
  · obtain ⟨n, hn, rfl⟩ := mem_image.mp hh
    exact neg_ne_zero.mpr (Int.ofNat_ne_zero.mpr (hpos hn).ne')

private theorem cubic_eval_eq (P : Polynomial ℤ) (hdeg : P.natDegree = 3) (x : ℤ) :
    P.eval x = P.coeff 3 * x ^ 3 + P.coeff 2 * x ^ 2 + P.coeff 1 * x + P.coeff 0 := by
  rw [Polynomial.eval_eq_sum_range, hdeg]
  simp [Finset.sum_range_succ]
  ring

private theorem cubic_depress (a b c e x : ℤ) :
    27 * a ^ 2 * (a * x ^ 3 + b * x ^ 2 + c * x + e) =
      (3 * a * x + b) ^ 3 + (9 * a * c - 3 * b ^ 2) * (3 * a * x + b) +
        (27 * a ^ 2 * e - 9 * a * b * c + 2 * b ^ 3) := by
  ring

private theorem triple_newton_poly_eq (u₁ u₂ u₃ v₁ v₂ v₃ : ℤ)
    (hS1 : u₁ + u₂ + u₃ = v₁ + v₂ + v₃)
    (hS2 : u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2 = v₁ ^ 2 + v₂ ^ 2 + v₃ ^ 2)
    (hS3 : u₁ ^ 3 + u₂ ^ 3 + u₃ ^ 3 = v₁ ^ 3 + v₂ ^ 3 + v₃ ^ 3) :
    ({u₁, u₂, u₃} : Multiset ℤ) = {v₁, v₂, v₃} := by
  have he1 : u₁ + u₂ + u₃ = v₁ + v₂ + v₃ := hS1
  have he2 : u₁ * u₂ + u₁ * u₃ + u₂ * u₃ = v₁ * v₂ + v₁ * v₃ + v₂ * v₃ := by
    have h1 : 2 * (u₁ * u₂ + u₁ * u₃ + u₂ * u₃) = (u₁ + u₂ + u₃) ^ 2 - (u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2) := by ring
    have h2 : 2 * (v₁ * v₂ + v₁ * v₃ + v₂ * v₃) = (v₁ + v₂ + v₃) ^ 2 - (v₁ ^ 2 + v₂ ^ 2 + v₃ ^ 2) := by ring
    have hdiff : 2 * (u₁ * u₂ + u₁ * u₃ + u₂ * u₃) = 2 * (v₁ * v₂ + v₁ * v₃ + v₂ * v₃) := by
      rw [h1, h2, hS1, hS2]
    linarith
  have he3 : u₁ * u₂ * u₃ = v₁ * v₂ * v₃ := by
    have h1 : 6 * (u₁ * u₂ * u₃) = (u₁ + u₂ + u₃) ^ 3 - 3 * (u₁ + u₂ + u₃) * (u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2) +
        2 * (u₁ ^ 3 + u₂ ^ 3 + u₃ ^ 3) := by ring
    have h2 : 6 * (v₁ * v₂ * v₃) = (v₁ + v₂ + v₃) ^ 3 - 3 * (v₁ + v₂ + v₃) * (v₁ ^ 2 + v₂ ^ 2 + v₃ ^ 2) +
        2 * (v₁ ^ 3 + v₂ ^ 3 + v₃ ^ 3) := by ring
    have hdiff : 6 * (u₁ * u₂ * u₃) = 6 * (v₁ * v₂ * v₃) := by
      rw [h1, h2, hS1, hS2, hS3]
    linarith
  let Pu : Polynomial ℤ :=
    (Polynomial.X - Polynomial.C u₁) * (Polynomial.X - Polynomial.C u₂) * (Polynomial.X - Polynomial.C u₃)
  let Pv : Polynomial ℤ :=
    (Polynomial.X - Polynomial.C v₁) * (Polynomial.X - Polynomial.C v₂) * (Polynomial.X - Polynomial.C v₃)
  have hP_eq : Pu = Pv := by
    have h_expand (x y z : ℤ) :
        (Polynomial.X - Polynomial.C x) * (Polynomial.X - Polynomial.C y) * (Polynomial.X - Polynomial.C z) =
          Polynomial.X ^ 3 - Polynomial.C (x + y + z) * Polynomial.X ^ 2 +
            Polynomial.C (x * y + x * z + y * z) * Polynomial.X - Polynomial.C (x * y * z) := by
      simp only [map_add, map_mul]
      ring
    dsimp [Pu, Pv]
    rw [h_expand u₁ u₂ u₃, h_expand v₁ v₂ v₃, he1, he2, he3]
  have hroots_u : Pu.roots = {u₁, u₂, u₃} := by
    dsimp [Pu]
    rw [Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (Polynomial.X_sub_C_ne_zero u₁)
        (Polynomial.X_sub_C_ne_zero u₂)) (Polynomial.X_sub_C_ne_zero u₃)),
      Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero u₁) (Polynomial.X_sub_C_ne_zero u₂)),
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    ext x
    simp
  have hroots_v : Pv.roots = {v₁, v₂, v₃} := by
    dsimp [Pv]
    rw [Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (Polynomial.X_sub_C_ne_zero v₁)
        (Polynomial.X_sub_C_ne_zero v₂)) (Polynomial.X_sub_C_ne_zero v₃)),
      Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero v₁) (Polynomial.X_sub_C_ne_zero v₂)),
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    ext x
    simp
  rw [← hroots_u, ← hroots_v, hP_eq]

theorem cubic_triple_rectangle_fiber_bound (P : Polynomial ℤ) (hdeg : P.natDegree = 3)
    (T00 T10 T01 T11 : ℤ) (hDelta : T11 - T10 - T01 + T00 ≠ 0)
    (S : Finset (ℤ × ℤ × ℤ × ℤ × ℤ))
    (hS : ∀ q ∈ S,
      let u1 := q.1; let u2 := q.2.1; let u3 := q.2.2.1; let h := q.2.2.2.1; let k := q.2.2.2.2
      h ≠ 0 ∧ k ≠ 0 ∧
      P.eval u1 + P.eval u2 + P.eval u3 = T00 ∧
      P.eval (u1 + h) + P.eval (u2 + h) + P.eval (u3 + h) = T10 ∧
      P.eval (u1 + k) + P.eval (u2 + k) + P.eval (u3 + k) = T01 ∧
      P.eval (u1 + h + k) + P.eval (u2 + h + k) + P.eval (u3 + h + k) = T11) :
    S.card ≤ 24 * (T11 - T10 - T01 + T00).natAbs.divisors.card ^ 2 := by
  classical
  let a := P.coeff 3
  let b := P.coeff 2
  let c := P.coeff 1
  let e := P.coeff 0
  have hP0 : P ≠ 0 := fun h0 => by simp [h0] at hdeg
  have ha0 : a ≠ 0 := by
    have hl := Polynomial.leadingCoeff_ne_zero.mpr hP0
    rw [Polynomial.leadingCoeff, hdeg] at hl
    exact hl
  let Delta : ℤ := T11 - T10 - T01 + T00
  let Dset := signedDivisors Delta
  let S_hk (hk : ℤ × ℤ) : Finset (ℤ × ℤ × ℤ × ℤ × ℤ) :=
    S.filter (fun q => q.2.2.2.1 = hk.1 ∧ q.2.2.2.2 = hk.2)
  have hS_sub : S ⊆ (Dset ×ˢ Dset).biUnion S_hk := by
    intro q hq
    rcases hS q hq with ⟨hh0, hk0, h00, h10, h01, h11⟩
    let u1 := q.1; let u2 := q.2.1; let u3 := q.2.2.1; let h := q.2.2.2.1; let k := q.2.2.2.2
    have hDelta_id : Delta = h * k * (6 * a * (u1 + u2 + u3) + 9 * a * (h + k) + 6 * b) := by
      dsimp [Delta]
      rw [← h00, ← h10, ← h01, ← h11]
      rw [cubic_eval_eq P hdeg u1, cubic_eval_eq P hdeg u2, cubic_eval_eq P hdeg u3,
        cubic_eval_eq P hdeg (u1 + h), cubic_eval_eq P hdeg (u2 + h), cubic_eval_eq P hdeg (u3 + h),
        cubic_eval_eq P hdeg (u1 + k), cubic_eval_eq P hdeg (u2 + k), cubic_eval_eq P hdeg (u3 + k),
        cubic_eval_eq P hdeg (u1 + h + k), cubic_eval_eq P hdeg (u2 + h + k), cubic_eval_eq P hdeg (u3 + h + k)]
      dsimp [a, b, c, e]
      ring
    have hh_dvd : h ∣ Delta := ⟨k * (6 * a * (u1 + u2 + u3) + 9 * a * (h + k) + 6 * b), by rw [hDelta_id]; ring⟩
    have hk_dvd : k ∣ Delta := ⟨h * (6 * a * (u1 + u2 + u3) + 9 * a * (h + k) + 6 * b), by rw [hDelta_id]; ring⟩
    exact Finset.mem_biUnion.mpr ⟨(h, k),
      Finset.mem_product.mpr ⟨signedDivisors_mem hDelta hh_dvd, signedDivisors_mem hDelta hk_dvd⟩,
      Finset.mem_filter.mpr ⟨hq, rfl, rfl⟩⟩
  have hfib (hk : ℤ × ℤ) : (S_hk hk).card ≤ 6 := by
    by_cases h_empty : S_hk hk = ∅
    · rw [h_empty, Finset.card_empty]; omega
    · obtain ⟨q₀, hq₀⟩ := Finset.nonempty_iff_ne_empty.mpr h_empty
      have hq₀S := (Finset.mem_filter.mp hq₀).1
      have hq₀_hk := (Finset.mem_filter.mp hq₀).2
      rcases hS q₀ hq₀S with ⟨hh0, hk0, h00₀, h10₀, h01₀, h11₀⟩
      have h_same_multiset : ∀ q ∈ S_hk hk,
          ({q.1, q.2.1, q.2.2.1} : Multiset ℤ) = {q₀.1, q₀.2.1, q₀.2.2.1} := by
        intro q hq
        have hqS := (Finset.mem_filter.mp hq).1
        have hq_hk := (Finset.mem_filter.mp hq).2
        rcases hS q hqS with ⟨_, _, h00, h10, h01, h11⟩
        have hh_eq : q.2.2.2.1 = q₀.2.2.2.1 := hq_hk.1.trans hq₀_hk.1.symm
        have hk_eq : q.2.2.2.2 = q₀.2.2.2.2 := hq_hk.2.trans hq₀_hk.2.symm
        have hDelta_q : Delta = q₀.2.2.2.1 * q₀.2.2.2.2 *
            (6 * a * (q.1 + q.2.1 + q.2.2.1) + 9 * a * (q₀.2.2.2.1 + q₀.2.2.2.2) + 6 * b) := by
          dsimp [Delta]
          rw [← h00, ← h10, ← h01, ← h11, hh_eq, hk_eq]
          rw [cubic_eval_eq P hdeg q.1, cubic_eval_eq P hdeg q.2.1, cubic_eval_eq P hdeg q.2.2.1,
            cubic_eval_eq P hdeg (q.1 + q₀.2.2.2.1), cubic_eval_eq P hdeg (q.2.1 + q₀.2.2.2.1),
            cubic_eval_eq P hdeg (q.2.2.1 + q₀.2.2.2.1),
            cubic_eval_eq P hdeg (q.1 + q₀.2.2.2.2), cubic_eval_eq P hdeg (q.2.1 + q₀.2.2.2.2),
            cubic_eval_eq P hdeg (q.2.2.1 + q₀.2.2.2.2),
            cubic_eval_eq P hdeg (q.1 + q₀.2.2.2.1 + q₀.2.2.2.2),
            cubic_eval_eq P hdeg (q.2.1 + q₀.2.2.2.1 + q₀.2.2.2.2),
            cubic_eval_eq P hdeg (q.2.2.1 + q₀.2.2.2.1 + q₀.2.2.2.2)]
          dsimp [a, b, c, e]; ring
        have hDelta_q0 : Delta = q₀.2.2.2.1 * q₀.2.2.2.2 *
            (6 * a * (q₀.1 + q₀.2.1 + q₀.2.2.1) + 9 * a * (q₀.2.2.2.1 + q₀.2.2.2.2) + 6 * b) := by
          dsimp [Delta]
          rw [← h00₀, ← h10₀, ← h01₀, ← h11₀]
          rw [cubic_eval_eq P hdeg q₀.1, cubic_eval_eq P hdeg q₀.2.1, cubic_eval_eq P hdeg q₀.2.2.1,
            cubic_eval_eq P hdeg (q₀.1 + q₀.2.2.2.1), cubic_eval_eq P hdeg (q₀.2.1 + q₀.2.2.2.1),
            cubic_eval_eq P hdeg (q₀.2.2.1 + q₀.2.2.2.1),
            cubic_eval_eq P hdeg (q₀.1 + q₀.2.2.2.2), cubic_eval_eq P hdeg (q₀.2.1 + q₀.2.2.2.2),
            cubic_eval_eq P hdeg (q₀.2.2.1 + q₀.2.2.2.2),
            cubic_eval_eq P hdeg (q₀.1 + q₀.2.2.2.1 + q₀.2.2.2.2),
            cubic_eval_eq P hdeg (q₀.2.1 + q₀.2.2.2.1 + q₀.2.2.2.2),
            cubic_eval_eq P hdeg (q₀.2.2.1 + q₀.2.2.2.1 + q₀.2.2.2.2)]
          dsimp [a, b, c, e]; ring
        have hhk_ne : q₀.2.2.2.1 * q₀.2.2.2.2 ≠ 0 := mul_ne_zero hh0 hk0
        have hlin1 : 6 * a * (q.1 + q.2.1 + q.2.2.1) = 6 * a * (q₀.1 + q₀.2.1 + q₀.2.2.1) := by
          have hmul := mul_left_cancel₀ hhk_ne (hDelta_q.symm.trans hDelta_q0)
          linarith
        have hS1 : q.1 + q.2.1 + q.2.2.1 = q₀.1 + q₀.2.1 + q₀.2.2.1 :=
          mul_left_cancel₀ (mul_ne_zero (by norm_num) ha0) hlin1
        have h10_q : T10 - T00 = q₀.2.2.2.1 * (3 * a * (q.1 ^ 2 + q.2.1 ^ 2 + q.2.2.1 ^ 2) +
            (3 * a * q₀.2.2.2.1 + 2 * b) * (q.1 + q.2.1 + q.2.2.1) +
            3 * (a * q₀.2.2.2.1 ^ 2 + b * q₀.2.2.2.1 + c)) := by
          rw [← h00, ← h10, hh_eq]
          rw [cubic_eval_eq P hdeg q.1, cubic_eval_eq P hdeg q.2.1, cubic_eval_eq P hdeg q.2.2.1,
            cubic_eval_eq P hdeg (q.1 + q₀.2.2.2.1), cubic_eval_eq P hdeg (q.2.1 + q₀.2.2.2.1),
            cubic_eval_eq P hdeg (q.2.2.1 + q₀.2.2.2.1)]
          dsimp [a, b, c, e]; ring
        have h10_q0 : T10 - T00 = q₀.2.2.2.1 * (3 * a * (q₀.1 ^ 2 + q₀.2.1 ^ 2 + q₀.2.2.1 ^ 2) +
            (3 * a * q₀.2.2.2.1 + 2 * b) * (q₀.1 + q₀.2.1 + q₀.2.2.1) +
            3 * (a * q₀.2.2.2.1 ^ 2 + b * q₀.2.2.2.1 + c)) := by
          rw [← h00₀, ← h10₀]
          rw [cubic_eval_eq P hdeg q₀.1, cubic_eval_eq P hdeg q₀.2.1, cubic_eval_eq P hdeg q₀.2.2.1,
            cubic_eval_eq P hdeg (q₀.1 + q₀.2.2.2.1), cubic_eval_eq P hdeg (q₀.2.1 + q₀.2.2.2.1),
            cubic_eval_eq P hdeg (q₀.2.2.1 + q₀.2.2.2.1)]
          dsimp [a, b, c, e]; ring
        have hlin2 : 3 * a * (q.1 ^ 2 + q.2.1 ^ 2 + q.2.2.1 ^ 2) =
            3 * a * (q₀.1 ^ 2 + q₀.2.1 ^ 2 + q₀.2.2.1 ^ 2) := by
          have hmul := mul_left_cancel₀ hh0 (h10_q.symm.trans h10_q0)
          rw [hS1] at hmul
          linarith
        have hS2 : q.1 ^ 2 + q.2.1 ^ 2 + q.2.2.1 ^ 2 = q₀.1 ^ 2 + q₀.2.1 ^ 2 + q₀.2.2.1 ^ 2 :=
          mul_left_cancel₀ (mul_ne_zero (by norm_num) ha0) hlin2
        have h00_q : T00 = a * (q.1 ^ 3 + q.2.1 ^ 3 + q.2.2.1 ^ 3) +
            b * (q.1 ^ 2 + q.2.1 ^ 2 + q.2.2.1 ^ 2) + c * (q.1 + q.2.1 + q.2.2.1) + 3 * e := by
          rw [← h00]
          rw [cubic_eval_eq P hdeg q.1, cubic_eval_eq P hdeg q.2.1, cubic_eval_eq P hdeg q.2.2.1]
          dsimp [a, b, c, e]; ring
        have h00_q0 : T00 = a * (q₀.1 ^ 3 + q₀.2.1 ^ 3 + q₀.2.2.1 ^ 3) +
            b * (q₀.1 ^ 2 + q₀.2.1 ^ 2 + q₀.2.2.1 ^ 2) + c * (q₀.1 + q₀.2.1 + q₀.2.2.1) + 3 * e := by
          rw [← h00₀]
          rw [cubic_eval_eq P hdeg q₀.1, cubic_eval_eq P hdeg q₀.2.1, cubic_eval_eq P hdeg q₀.2.2.1]
          dsimp [a, b, c, e]; ring
        have hlin3 : a * (q.1 ^ 3 + q.2.1 ^ 3 + q.2.2.1 ^ 3) =
            a * (q₀.1 ^ 3 + q₀.2.1 ^ 3 + q₀.2.2.1 ^ 3) := by
          have := h00_q.symm.trans h00_q0
          rw [hS1, hS2] at this
          linarith
        have hS3 : q.1 ^ 3 + q.2.1 ^ 3 + q.2.2.1 ^ 3 = q₀.1 ^ 3 + q₀.2.1 ^ 3 + q₀.2.2.1 ^ 3 :=
          mul_left_cancel₀ ha0 hlin3
        exact triple_newton_poly_eq q.1 q.2.1 q.2.2.1 q₀.1 q₀.2.1 q₀.2.2.1 hS1 hS2 hS3
      let perms : Finset (List ℤ) := ([q₀.1, q₀.2.1, q₀.2.2.1] : List ℤ).permutations.toFinset
      have hmaps : ∀ q ∈ S_hk hk, ([q.1, q.2.1, q.2.2.1] : List ℤ) ∈ perms := by
        intro q hq
        rw [List.mem_toFinset, List.mem_permutations]
        exact Multiset.coe_eq_coe.mp (h_same_multiset q hq)
      have hinj : Set.InjOn (fun q : ℤ × ℤ × ℤ × ℤ × ℤ => ([q.1, q.2.1, q.2.2.1] : List ℤ))
          (↑(S_hk hk) : Set (ℤ × ℤ × ℤ × ℤ × ℤ)) := by
        intro q₁ hq₁ q₂ hq₂ hlist
        have h1_hk := (Finset.mem_filter.mp hq₁).2
        have h2_hk := (Finset.mem_filter.mp hq₂).2
        simp only [List.cons.injEq, and_true] at hlist
        exact Prod.ext hlist.1 (Prod.ext hlist.2.1 (Prod.ext hlist.2.2
          (Prod.ext (h1_hk.1.trans h2_hk.1.symm) (h1_hk.2.trans h2_hk.2.symm))))
      have hperms_le : perms.card ≤ 6 := by
        calc
          perms.card ≤ ([q₀.1, q₀.2.1, q₀.2.2.1] : List ℤ).permutations.length :=
            List.toFinset_card_le _
          _ = ([q₀.1, q₀.2.1, q₀.2.2.1] : List ℤ).length.factorial := List.length_permutations _
          _ = 6 := by simp [Nat.factorial]
      exact (Finset.card_le_card_of_injOn _ hmaps hinj).trans hperms_le
  calc
    S.card ≤ ((Dset ×ˢ Dset).biUnion S_hk).card := Finset.card_le_card hS_sub
    _ ≤ ∑ hk ∈ Dset ×ˢ Dset, (S_hk hk).card := Finset.card_biUnion_le
    _ ≤ ∑ _hk ∈ Dset ×ˢ Dset, 6 := Finset.sum_le_sum (fun hk _ => hfib hk)
    _ = (Dset ×ˢ Dset).card * 6 := by simp [sum_const]
    _ = Dset.card * Dset.card * 6 := by rw [Finset.card_product]
    _ ≤ (2 * Delta.natAbs.divisors.card) * (2 * Delta.natAbs.divisors.card) * 6 := by
        exact Nat.mul_le_mul_right 6
          (Nat.mul_le_mul (signedDivisors_card Delta) (signedDivisors_card Delta))
    _ = 24 * Delta.natAbs.divisors.card ^ 2 := by ring

/-! #### The `F4` row: the two-parameter sixth moment (CMR `01_D8_*` §4)

CMR's derivation of the `F4` row fixes the ordinary sum `T = U₁+U₂+U₃` and the value sum
`Σ U_i³` of a triple (after the affine normalisation `U_i = 3a u_i + b`) and uses the Newton
identity `3(U₁+U₂)(U₁+U₃)(U₂+U₃) = T³ − Σ U_i³`: the three pairwise sums multiply to a fixed
integer, so each of them is a divisor of it, and the triple is recoverable from its pairwise
sums. Hence at most `(2τ)³` triples per fibre — the elementary proof of the sixth moment. -/

/-- **The Newton identity behind `F4`**: `3(U₁+U₂)(U₁+U₃)(U₂+U₃) = T³ − Σ U_i³`. -/
theorem triple_pairwise_product (x y z : ℤ) :
    3 * ((x + y) * (x + z) * (y + z))
      = (x + y + z) ^ 3 - (x ^ 3 + y ^ 3 + z ^ 3) := by ring

/-- A triple is recovered from its three pairwise sums. -/
theorem pairwise_sums_inj {x y z x' y' z' : ℤ}
    (h1 : x + y = x' + y') (h2 : x + z = x' + z') (h3 : y + z = y' + z') :
    x = x' ∧ y = y' ∧ z = z' := by
  have e : 2 * x = 2 * x' := by linarith
  have hx : x = x' := by
    have h0 : (2 : ℤ) * (x - x') = 0 := by linarith
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd h (by norm_num)
    · exact sub_eq_zero.mp h
  refine ⟨hx, ?_, ?_⟩
  · linarith
  · linarith

/-- A finite set of triples whose product is a fixed nonzero `C` has at most `(2τ(|C|))³`
elements: each coordinate divides `C`. -/
theorem triple_prod_card_le {C : ℤ} (hC : C ≠ 0) (P : Finset ((ℤ × ℤ) × ℤ))
    (hP : ∀ p ∈ P, p.1.1 * p.1.2 * p.2 = C) :
    P.card ≤ (2 * C.natAbs.divisors.card) ^ 3 := by
  classical
  set D := 2 * C.natAbs.divisors.card with hD
  have hdvd1 : ∀ p ∈ P, p.1.1 ∣ C := by
    intro p hp
    exact ⟨p.1.2 * p.2, by rw [← hP p hp]; ring⟩
  have hdvd2 : ∀ p ∈ P, p.1.2 ∣ C := by
    intro p hp
    exact ⟨p.1.1 * p.2, by rw [← hP p hp]; ring⟩
  have hdvd3 : ∀ p ∈ P, p.2 ∣ C := by
    intro p hp
    exact ⟨p.1.1 * p.1.2, by rw [← hP p hp]; ring⟩
  have hb1 : (P.image (fun p => p.1.1)).card ≤ D :=
    CubicSupport.int_dvd_card_le C hC _ (fun b hb => by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hb
      exact hdvd1 p hp)
  have hb2 : (P.image (fun p => p.1.2)).card ≤ D :=
    CubicSupport.int_dvd_card_le C hC _ (fun b hb => by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hb
      exact hdvd2 p hp)
  have hb3 : (P.image (fun p => p.2)).card ≤ D :=
    CubicSupport.int_dvd_card_le C hC _ (fun b hb => by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hb
      exact hdvd3 p hp)
  have hsub : P ⊆ (((P.image (fun p => p.1.1)) ×ˢ (P.image (fun p => p.1.2)))
      ×ˢ (P.image (fun p => p.2))) := by
    intro p hp
    exact Finset.mem_product.mpr
      ⟨Finset.mem_product.mpr
        ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩,
       Finset.mem_image_of_mem _ hp⟩
  calc P.card ≤ (((P.image (fun p => p.1.1)) ×ˢ (P.image (fun p => p.1.2)))
        ×ˢ (P.image (fun p => p.2))).card := Finset.card_le_card hsub
    _ = ((P.image (fun p => p.1.1)).card * (P.image (fun p => p.1.2)).card)
          * (P.image (fun p => p.2)).card := by
        rw [Finset.card_product, Finset.card_product]
    _ ≤ (D * D) * D := by
        refine Nat.mul_le_mul (Nat.mul_le_mul hb1 hb2) hb3
    _ = (2 * C.natAbs.divisors.card) ^ 3 := by rw [hD]; ring

/-- **The affine normalisation summed over a triple**: fixing `Σ P(u_i)` and `Σ u_i` fixes
`Σ U_i` and `Σ U_i³` (`U_i = 3a u_i + b`), which is what lets `triple_sixth_moment_le` be
applied to cubic value sums. -/
theorem triple_cubic_affine (a b c e : ℤ) (u : Fin 3 → ℤ) :
    27 * a ^ 2 * (∑ i, (a * (u i) ^ 3 + b * (u i) ^ 2 + c * (u i) + e))
      = (∑ i, (3 * a * (u i) + b) ^ 3)
        + (9 * a * c - 3 * b ^ 2) * (∑ i, (3 * a * (u i) + b))
        + 3 * (27 * a ^ 2 * e + 2 * b ^ 3 - 9 * a * b * c) := by
  rw [Finset.mul_sum]
  have hterm : ∀ i : Fin 3,
      27 * a ^ 2 * (a * (u i) ^ 3 + b * (u i) ^ 2 + c * (u i) + e)
        = (3 * a * (u i) + b) ^ 3
          + (9 * a * c - 3 * b ^ 2) * (3 * a * (u i) + b)
          + (27 * a ^ 2 * e + 2 * b ^ 3 - 9 * a * b * c) :=
    fun i => CubicSupport.cubic_affine a b c e (u i)
  calc ∑ i : Fin 3, 27 * a ^ 2 * (a * (u i) ^ 3 + b * (u i) ^ 2 + c * (u i) + e)
      = ∑ i : Fin 3, ((3 * a * (u i) + b) ^ 3
          + (9 * a * c - 3 * b ^ 2) * (3 * a * (u i) + b)
          + (27 * a ^ 2 * e + 2 * b ^ 3 - 9 * a * b * c)) :=
        Finset.sum_congr rfl (fun i _ => hterm i)
    _ = (∑ i : Fin 3, (3 * a * (u i) + b) ^ 3)
        + (∑ i : Fin 3, (9 * a * c - 3 * b ^ 2) * (3 * a * (u i) + b))
        + (∑ _i : Fin 3, (27 * a ^ 2 * e + 2 * b ^ 3 - 9 * a * b * c)) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ = (∑ i : Fin 3, (3 * a * (u i) + b) ^ 3)
        + (9 * a * c - 3 * b ^ 2) * (∑ i : Fin 3, (3 * a * (u i) + b))
        + 3 * (27 * a ^ 2 * e + 2 * b ^ 3 - 9 * a * b * c) := by
        rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        norm_num

/-- **The `F4` sixth moment** (CMR §4): with the total sum `T` and the value sum `S` fixed,
a triple is determined — up to `(2τ(|C|))³` possibilities — by the divisor structure of
`C = (T³ − S)/3`. -/
theorem triple_sixth_moment_le (A : Finset ℤ) (T S C : ℤ) (hC : C ≠ 0)
    (h3C : 3 * C = T ^ 3 - S) :
    ((Fintype.piFinset (fun _ : Fin 3 => A)).filter
        (fun u : Fin 3 → ℤ => (u 0 + u 1 + u 2 = T) ∧ (u 0 ^ 3 + u 1 ^ 3 + u 2 ^ 3 = S))).card
      ≤ (2 * C.natAbs.divisors.card) ^ 3 := by
  classical
  set X := (Fintype.piFinset (fun _ : Fin 3 => A)).filter
    (fun u : Fin 3 → ℤ => (u 0 + u 1 + u 2 = T) ∧ (u 0 ^ 3 + u 1 ^ 3 + u 2 ^ 3 = S)) with hX
  have hinj : ∀ u ∈ X, ∀ u' ∈ X,
      ((u 0 + u 1, u 0 + u 2), u 1 + u 2) = ((u' 0 + u' 1, u' 0 + u' 2), u' 1 + u' 2) → u = u'
    := by
    intro u _ u' _ heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨⟨h1, h2⟩, h3⟩ := heq
    obtain ⟨e0, e1, e2⟩ := pairwise_sums_inj h1 h2 h3
    funext i
    fin_cases i
    · exact e0
    · exact e1
    · exact e2
  have hprod : ∀ u ∈ X, (u 0 + u 1) * (u 0 + u 2) * (u 1 + u 2) = C := by
    intro u hu
    obtain ⟨-, hT, hS⟩ := Finset.mem_filter.mp hu
    have h := triple_pairwise_product (u 0) (u 1) (u 2)
    rw [hT, hS] at h
    -- `3 * (product) = 3 * C`
    have h3 : 3 * ((u 0 + u 1) * (u 0 + u 2) * (u 1 + u 2)) = 3 * C := by
      rw [h, h3C]
    have h3ne : (3 : ℤ) ≠ 0 := by norm_num
    exact mul_left_cancel₀ h3ne h3
  have hcard_le : X.card ≤ (X.image (fun u => ((u 0 + u 1, u 0 + u 2), u 1 + u 2))).card := by
    refine Finset.card_le_card_of_injOn (fun u => ((u 0 + u 1, u 0 + u 2), u 1 + u 2))
      (fun u _ => Finset.mem_image_of_mem _ ‹u ∈ X›) hinj
  have himg : (X.image (fun u => ((u 0 + u 1, u 0 + u 2), u 1 + u 2))).card
      ≤ (2 * C.natAbs.divisors.card) ^ 3 := by
    refine triple_prod_card_le hC _ (fun p hp => ?_)
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
    exact hprod u hu
  exact le_trans hcard_le himg

/-! #### The `F1` same-side row

A same-side coincidence `x i = x j` (`i ≠ j`) leaves only three of the four coordinates free, so
the combined key `(x, y 0, y 1)` ranges over at most `N⁵` values; `F0` then pins the two-variable
value sum of the remaining pair. This is CMR `01_D8_*` §4's `F1` same-side row. The cross-side row
reduces instead to a three-variable cubic energy, so it is kept separate (see
`violF1_card_le_add_cross`). -/

/-- Every index other than `i` is attained by `Fin.succAbove i`. -/
theorem exists_succAbove_eq (i j : Fin 4) (hij : i ≠ j) : ∃ k : Fin 3, Fin.succAbove i k = j := by
  classical
  have hsub : (Finset.univ.image (Fin.succAbove i)) ⊆ Finset.univ.erase i := by
    intro a ha
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_erase.mpr ⟨Fin.succAbove_ne i k, Finset.mem_univ _⟩
  have hcard : (Finset.univ.image (Fin.succAbove i)).card = (Finset.univ.erase i).card := by
    rw [Finset.card_image_of_injective _ Fin.succAbove_right_injective]
    simp
  have heq : Finset.univ.image (Fin.succAbove i) = Finset.univ.erase i :=
    Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
  have hj : j ∈ Finset.univ.image (Fin.succAbove i) := by
    rw [heq]
    exact Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩
  obtain ⟨k, -, hk⟩ := Finset.mem_image.mp hj
  exact ⟨k, hk⟩

/-- Split a sum over `Fin 4` into the `i`-th term and the terms indexed away from `i`. -/
theorem sum_univ_eq_add_sum_succAbove (i : Fin 4) (f : Fin 4 → ℤ) :
    (∑ m : Fin 4, f m) = f i + ∑ k : Fin 3, f (Fin.succAbove i k) := by
  classical
  have hdisj : i ∉ Finset.univ.image (Fin.succAbove i) := by
    intro h
    obtain ⟨k, -, hk⟩ := Finset.mem_image.mp h
    exact Fin.succAbove_ne i k hk
  have hcover : (Finset.univ : Finset (Fin 4)) = insert i (Finset.univ.image (Fin.succAbove i)) := by
    ext a
    constructor
    · intro _
      by_cases ha : a = i
      · exact Finset.mem_insert.mpr (Or.inl ha)
      · refine Finset.mem_insert.mpr (Or.inr ?_)
        obtain ⟨k, hk⟩ := exists_succAbove_eq i a (Ne.symm ha)
        exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, hk⟩
    · intro _
      exact Finset.mem_univ _
  rw [hcover, Finset.sum_insert hdisj]
  congr 1
  exact Finset.sum_image (fun a _ b _ hab => Fin.succAbove_right_injective hab)

/-- Deleting the `i`-th coordinate of a quadruple. -/
def dropAt (i : Fin 4) (x : Fin 4 → ℕ) : Fin 3 → ℕ := fun k => x (Fin.succAbove i k)

/-- A same-side repeat makes the quadruple recoverable from the dropped coordinates. -/
theorem dropAt_inj (i j : Fin 4) (hij : i ≠ j) {x y : Fin 4 → ℕ}
    (hx : x i = x j) (hy : y i = y j) (h : dropAt i x = dropAt i y) : x = y := by
  classical
  have hk : ∀ k, dropAt i x k = dropAt i y k := fun k => congrFun h k
  funext m
  by_cases hmi : m = i
  · rw [hmi]
    obtain ⟨k, hk'⟩ := exists_succAbove_eq i j hij
    have h1 : dropAt i x k = dropAt i y k := hk k
    simp only [dropAt, hk'] at h1
    calc x i = x j := hx
      _ = y j := h1
      _ = y i := hy.symm
  · obtain ⟨k, hk'⟩ := exists_succAbove_eq i m (Ne.symm hmi)
    have h1 : dropAt i x k = dropAt i y k := hk k
    simp only [dropAt, hk'] at h1
    exact h1

/-- The two-variable value-sum fibre: ordered pairs of `A` whose `P`-values sum to `t`. -/
noncomputable def pairValueFibre (A : Finset ℕ) (P : Polynomial ℤ) (t : ℤ) :
    Finset (ℕ × ℕ) :=
  (A ×ˢ A).filter
    (fun p => Polynomial.eval ((p.1 : ℤ)) P + Polynomial.eval ((p.2 : ℤ)) P = t)

/-- The chosen position of `j` among the coordinates away from `i`. -/
noncomputable def repIdx (i j : Fin 4) (hij : i ≠ j) : Fin 3 :=
  Classical.choose (exists_succAbove_eq i j hij)

theorem repIdx_spec (i j : Fin 4) (hij : i ≠ j) : Fin.succAbove i (repIdx i j hij) = j :=
  Classical.choose_spec (exists_succAbove_eq i j hij)

/-- **`F1` same-side row, first quadruple.** If `q.1 i = q.1 j` (`i ≠ j`), the collision count is
at most `N⁵` times the maximal two-variable value-sum fibre. -/
theorem sameSide_left_pair_card_le (i j : Fin 4) (hij : i ≠ j)
    (A : Finset ℕ) (P : Polynomial ℤ) (F : ℕ)
    (hF : ∀ t : ℤ, (pairValueFibre A P t).card ≤ F) :
    ((CubicSupport.D8.collisionSet A P).filter (fun q => q.1 i = q.1 j)).card
      ≤ A.card ^ 5 * F := by
  classical
  set V := (CubicSupport.D8.collisionSet A P).filter (fun q => q.1 i = q.1 j) with hV
  set g : (Fin 4 → ℕ) × (Fin 4 → ℕ) → (Fin 3 → ℕ) × (ℕ × ℕ) :=
    fun q => (dropAt i q.1, (q.2 0, q.2 1)) with hg
  have hkeys : (V.image g).card ≤ A.card ^ 3 * (A.card * A.card) := by
    have hsub : V.image g ⊆ (Fintype.piFinset (fun _ : Fin 3 => A)) ×ˢ (A ×ˢ A) := by
      intro k hk
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hk
      have hqcol : q ∈ CubicSupport.D8.collisionSet A P := (Finset.mem_filter.mp hq).1
      obtain ⟨hqbox, -⟩ := Finset.mem_filter.mp hqcol
      obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hqbox
      exact Finset.mem_product.mpr
        ⟨Fintype.mem_piFinset.mpr (fun k => Fintype.mem_piFinset.mp hq1 (Fin.succAbove i k)),
         Finset.mem_product.mpr
           ⟨Fintype.mem_piFinset.mp hq2 0, Fintype.mem_piFinset.mp hq2 1⟩⟩
    calc (V.image g).card
        ≤ ((Fintype.piFinset (fun _ : Fin 3 => A)) ×ˢ (A ×ˢ A)).card := Finset.card_le_card hsub
      _ = A.card ^ 3 * (A.card * A.card) := by
          rw [Finset.card_product, Finset.card_product, Fintype.card_piFinset]
          simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hfib : ∀ k ∈ V.image g, (V.filter (fun q => g q = k)).card ≤ F := by
    intro k _
    set t₀ : ℤ := (∑ m : Fin 3, Polynomial.eval ((k.1 m : ℤ)) P)
      + Polynomial.eval ((k.1 (repIdx i j hij) : ℤ)) P
      - Polynomial.eval ((k.2.1 : ℤ)) P - Polynomial.eval ((k.2.2 : ℤ)) P with ht0
    have hmem : ∀ q ∈ V.filter (fun q => g q = k), (q.2 2, q.2 3) ∈ pairValueFibre A P t₀ := by
      intro q hq
      obtain ⟨hqV, hqk⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqcol, hrepeat⟩ := Finset.mem_filter.mp hqV
      obtain ⟨hqbox, hF0⟩ := Finset.mem_filter.mp hqcol
      obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hqbox
      have hk1 : dropAt i q.1 = k.1 := by simpa [hg] using congrArg Prod.fst hqk
      have hk2 : q.2 0 = k.2.1 := by simpa [hg] using congrArg (fun z => z.2.1) hqk
      have hk3 : q.2 1 = k.2.2 := by simpa [hg] using congrArg (fun z => z.2.2) hqk
      have hA2 : q.2 2 ∈ A := Fintype.mem_piFinset.mp hq2 2
      have hA3 : q.2 3 ∈ A := Fintype.mem_piFinset.mp hq2 3
      have hF0' : CubicSupport.D8.psum P q.1 = CubicSupport.D8.psum P q.2 := hF0
      have hL : (∑ m : Fin 4, Polynomial.eval ((q.1 m : ℤ)) P)
          = Polynomial.eval ((q.1 i : ℤ)) P
            + ∑ m : Fin 3, Polynomial.eval (((dropAt i q.1) m : ℤ)) P :=
        sum_univ_eq_add_sum_succAbove i (fun m => Polynomial.eval ((q.1 m : ℤ)) P)
      have hji : q.1 j = k.1 (repIdx i j hij) := by
        have h := congrFun hk1 (repIdx i j hij)
        simp only [dropAt] at h
        rw [repIdx_spec i j hij] at h
        exact h
      have hR : (∑ m : Fin 4, Polynomial.eval ((q.2 m : ℤ)) P)
          = Polynomial.eval ((k.2.1 : ℤ)) P + Polynomial.eval ((k.2.2 : ℤ)) P
            + (Polynomial.eval ((q.2 2 : ℤ)) P + Polynomial.eval ((q.2 3 : ℤ)) P) := by
        simp only [Fin.sum_univ_four]
        rw [hk2, hk3]
        ring
      have hLs : (∑ m : Fin 4, Polynomial.eval ((q.1 m : ℤ)) P)
          = (∑ m : Fin 3, Polynomial.eval ((k.1 m : ℤ)) P)
            + Polynomial.eval ((k.1 (repIdx i j hij) : ℤ)) P := by
        rw [hL, hrepeat, hji, hk1]
        ring
      have heq : (∑ m : Fin 3, Polynomial.eval ((k.1 m : ℤ)) P)
            + Polynomial.eval ((k.1 (repIdx i j hij) : ℤ)) P
          = Polynomial.eval ((k.2.1 : ℤ)) P + Polynomial.eval ((k.2.2 : ℤ)) P
            + (Polynomial.eval ((q.2 2 : ℤ)) P + Polynomial.eval ((q.2 3 : ℤ)) P) := by
        rw [← hLs, ← hR]
        unfold CubicSupport.D8.psum at hF0'
        exact hF0'
      unfold pairValueFibre
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hA2, hA3⟩, ?_⟩
      rw [ht0]
      linarith
    have hinj : ∀ q ∈ V.filter (fun q => g q = k), ∀ q' ∈ V.filter (fun q => g q = k),
        (q.2 2, q.2 3) = (q'.2 2, q'.2 3) → q = q' := by
      intro q hq q' hq' heq2
      obtain ⟨hqV, hqk⟩ := Finset.mem_filter.mp hq
      obtain ⟨hq'V, hq'k⟩ := Finset.mem_filter.mp hq'
      have hrep : q.1 i = q.1 j := (Finset.mem_filter.mp hqV).2
      have hrep' : q'.1 i = q'.1 j := (Finset.mem_filter.mp hq'V).2
      have hx : q.1 = q'.1 := by
        refine dropAt_inj i j hij hrep hrep' ?_
        rw [show dropAt i q.1 = k.1 from by simpa [hg] using congrArg Prod.fst hqk,
            show dropAt i q'.1 = k.1 from by simpa [hg] using congrArg Prod.fst hq'k]
      have h0 : q.2 0 = q'.2 0 := by
        rw [show q.2 0 = k.2.1 from by simpa [hg] using congrArg (fun z => z.2.1) hqk,
            show q'.2 0 = k.2.1 from by simpa [hg] using congrArg (fun z => z.2.1) hq'k]
      have h1 : q.2 1 = q'.2 1 := by
        rw [show q.2 1 = k.2.2 from by simpa [hg] using congrArg (fun z => z.2.2) hqk,
            show q'.2 1 = k.2.2 from by simpa [hg] using congrArg (fun z => z.2.2) hq'k]
      have h2 : q.2 2 = q'.2 2 := congrArg Prod.fst heq2
      have h3 : q.2 3 = q'.2 3 := congrArg Prod.snd heq2
      have hy : q.2 = q'.2 := by
        funext m
        fin_cases m <;> assumption
      exact Prod.ext hx hy
    exact le_trans (Finset.card_le_card_of_injOn (fun q => (q.2 2, q.2 3)) hmem hinj)
      (hF t₀)
  calc V.card = ∑ k ∈ V.image g, (V.filter (fun q => g q = k)).card :=
        Finset.card_eq_sum_card_fiberwise (fun q hq => Finset.mem_image_of_mem _ hq)
    _ ≤ ∑ k ∈ V.image g, F := Finset.sum_le_sum hfib
    _ = (V.image g).card * F := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (A.card ^ 3 * (A.card * A.card)) * F := Nat.mul_le_mul_right _ hkeys
    _ = A.card ^ 5 * F := by ring

/-- **`F1` same-side row, second quadruple.** Mirror of `sameSide_left_pair_card_le`. -/
theorem sameSide_right_pair_card_le (i j : Fin 4) (hij : i ≠ j)
    (A : Finset ℕ) (P : Polynomial ℤ) (F : ℕ)
    (hF : ∀ t : ℤ, (pairValueFibre A P t).card ≤ F) :
    ((CubicSupport.D8.collisionSet A P).filter (fun q => q.2 i = q.2 j)).card
      ≤ A.card ^ 5 * F := by
  classical
  set V := (CubicSupport.D8.collisionSet A P).filter (fun q => q.2 i = q.2 j) with hV
  set g : (Fin 4 → ℕ) × (Fin 4 → ℕ) → (Fin 3 → ℕ) × (ℕ × ℕ) :=
    fun q => (dropAt i q.2, (q.1 0, q.1 1)) with hg
  have hkeys : (V.image g).card ≤ A.card ^ 3 * (A.card * A.card) := by
    have hsub : V.image g ⊆ (Fintype.piFinset (fun _ : Fin 3 => A)) ×ˢ (A ×ˢ A) := by
      intro k hk
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hk
      have hqcol : q ∈ CubicSupport.D8.collisionSet A P := (Finset.mem_filter.mp hq).1
      obtain ⟨hqbox, -⟩ := Finset.mem_filter.mp hqcol
      obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hqbox
      exact Finset.mem_product.mpr
        ⟨Fintype.mem_piFinset.mpr (fun k => Fintype.mem_piFinset.mp hq2 (Fin.succAbove i k)),
         Finset.mem_product.mpr
           ⟨Fintype.mem_piFinset.mp hq1 0, Fintype.mem_piFinset.mp hq1 1⟩⟩
    calc (V.image g).card
        ≤ ((Fintype.piFinset (fun _ : Fin 3 => A)) ×ˢ (A ×ˢ A)).card := Finset.card_le_card hsub
      _ = A.card ^ 3 * (A.card * A.card) := by
          rw [Finset.card_product, Finset.card_product, Fintype.card_piFinset]
          simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hfib : ∀ k ∈ V.image g, (V.filter (fun q => g q = k)).card ≤ F := by
    intro k _
    set t₀ : ℤ := (∑ m : Fin 3, Polynomial.eval ((k.1 m : ℤ)) P)
      + Polynomial.eval ((k.1 (repIdx i j hij) : ℤ)) P
      - Polynomial.eval ((k.2.1 : ℤ)) P - Polynomial.eval ((k.2.2 : ℤ)) P with ht0
    have hmem : ∀ q ∈ V.filter (fun q => g q = k), (q.1 2, q.1 3) ∈ pairValueFibre A P t₀ := by
      intro q hq
      obtain ⟨hqV, hqk⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqcol, hrepeat⟩ := Finset.mem_filter.mp hqV
      obtain ⟨hqbox, hF0⟩ := Finset.mem_filter.mp hqcol
      obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hqbox
      have hk1 : dropAt i q.2 = k.1 := by simpa [hg] using congrArg Prod.fst hqk
      have hk2 : q.1 0 = k.2.1 := by simpa [hg] using congrArg (fun z => z.2.1) hqk
      have hk3 : q.1 1 = k.2.2 := by simpa [hg] using congrArg (fun z => z.2.2) hqk
      have hA2 : q.1 2 ∈ A := Fintype.mem_piFinset.mp hq1 2
      have hA3 : q.1 3 ∈ A := Fintype.mem_piFinset.mp hq1 3
      have hF0' : CubicSupport.D8.psum P q.1 = CubicSupport.D8.psum P q.2 := hF0
      have hL : (∑ m : Fin 4, Polynomial.eval ((q.2 m : ℤ)) P)
          = Polynomial.eval ((q.2 i : ℤ)) P
            + ∑ m : Fin 3, Polynomial.eval (((dropAt i q.2) m : ℤ)) P :=
        sum_univ_eq_add_sum_succAbove i (fun m => Polynomial.eval ((q.2 m : ℤ)) P)
      have hji : q.2 j = k.1 (repIdx i j hij) := by
        have h := congrFun hk1 (repIdx i j hij)
        simp only [dropAt] at h
        rw [repIdx_spec i j hij] at h
        exact h
      have hR : (∑ m : Fin 4, Polynomial.eval ((q.1 m : ℤ)) P)
          = Polynomial.eval ((k.2.1 : ℤ)) P + Polynomial.eval ((k.2.2 : ℤ)) P
            + (Polynomial.eval ((q.1 2 : ℤ)) P + Polynomial.eval ((q.1 3 : ℤ)) P) := by
        simp only [Fin.sum_univ_four]
        rw [hk2, hk3]
        ring
      have hLs : (∑ m : Fin 4, Polynomial.eval ((q.2 m : ℤ)) P)
          = (∑ m : Fin 3, Polynomial.eval ((k.1 m : ℤ)) P)
            + Polynomial.eval ((k.1 (repIdx i j hij) : ℤ)) P := by
        rw [hL, hrepeat, hji, hk1]
        ring
      have heq : (∑ m : Fin 3, Polynomial.eval ((k.1 m : ℤ)) P)
            + Polynomial.eval ((k.1 (repIdx i j hij) : ℤ)) P
          = Polynomial.eval ((k.2.1 : ℤ)) P + Polynomial.eval ((k.2.2 : ℤ)) P
            + (Polynomial.eval ((q.1 2 : ℤ)) P + Polynomial.eval ((q.1 3 : ℤ)) P) := by
        rw [← hLs, ← hR]
        unfold CubicSupport.D8.psum at hF0'
        exact hF0'.symm
      unfold pairValueFibre
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hA2, hA3⟩, ?_⟩
      rw [ht0]
      linarith
    have hinj : ∀ q ∈ V.filter (fun q => g q = k), ∀ q' ∈ V.filter (fun q => g q = k),
        (q.1 2, q.1 3) = (q'.1 2, q'.1 3) → q = q' := by
      intro q hq q' hq' heq2
      obtain ⟨hqV, hqk⟩ := Finset.mem_filter.mp hq
      obtain ⟨hq'V, hq'k⟩ := Finset.mem_filter.mp hq'
      have hrep : q.2 i = q.2 j := (Finset.mem_filter.mp hqV).2
      have hrep' : q'.2 i = q'.2 j := (Finset.mem_filter.mp hq'V).2
      have hy : q.2 = q'.2 := by
        refine dropAt_inj i j hij hrep hrep' ?_
        rw [show dropAt i q.2 = k.1 from by simpa [hg] using congrArg Prod.fst hqk,
            show dropAt i q'.2 = k.1 from by simpa [hg] using congrArg Prod.fst hq'k]
      have h0 : q.1 0 = q'.1 0 := by
        rw [show q.1 0 = k.2.1 from by simpa [hg] using congrArg (fun z => z.2.1) hqk,
            show q'.1 0 = k.2.1 from by simpa [hg] using congrArg (fun z => z.2.1) hq'k]
      have h1 : q.1 1 = q'.1 1 := by
        rw [show q.1 1 = k.2.2 from by simpa [hg] using congrArg (fun z => z.2.2) hqk,
            show q'.1 1 = k.2.2 from by simpa [hg] using congrArg (fun z => z.2.2) hq'k]
      have h2 : q.1 2 = q'.1 2 := congrArg Prod.fst heq2
      have h3 : q.1 3 = q'.1 3 := congrArg Prod.snd heq2
      have hx : q.1 = q'.1 := by
        funext m
        fin_cases m <;> assumption
      exact Prod.ext hx hy
    exact le_trans (Finset.card_le_card_of_injOn (fun q => (q.1 2, q.1 3)) hmem hinj)
      (hF t₀)
  calc V.card = ∑ k ∈ V.image g, (V.filter (fun q => g q = k)).card :=
        Finset.card_eq_sum_card_fiberwise (fun q hq => Finset.mem_image_of_mem _ hq)
    _ ≤ ∑ k ∈ V.image g, F := Finset.sum_le_sum hfib
    _ = (V.image g).card * F := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (A.card ^ 3 * (A.card * A.card)) * F := Nat.mul_le_mul_right _ hkeys
    _ = A.card ^ 5 * F := by ring

/-- The same-side-repeat patterns, first quadruple. -/
noncomputable def violF1SameL (A : Finset ℕ) (P : Polynomial ℤ) :
    Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ)) :=
  (Finset.univ.filter (fun p : Fin 4 × Fin 4 => p.1 ≠ p.2)).biUnion
    (fun p => (CubicSupport.D8.collisionSet A P).filter (fun q => q.1 p.1 = q.1 p.2))

/-- The same-side-repeat patterns, second quadruple. -/
noncomputable def violF1SameR (A : Finset ℕ) (P : Polynomial ℤ) :
    Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ)) :=
  (Finset.univ.filter (fun p : Fin 4 × Fin 4 => p.1 ≠ p.2)).biUnion
    (fun p => (CubicSupport.D8.collisionSet A P).filter (fun q => q.2 p.1 = q.2 p.2))

theorem violF1SameL_card_le (A : Finset ℕ) (P : Polynomial ℤ) (F : ℕ)
    (hF : ∀ t : ℤ, (pairValueFibre A P t).card ≤ F) :
    (violF1SameL A P).card ≤ 16 * (A.card ^ 5 * F) := by
  classical
  set S := Finset.univ.filter (fun p : Fin 4 × Fin 4 => p.1 ≠ p.2) with hS
  have hS16 : S.card ≤ 16 := by
    calc S.card ≤ (Finset.univ : Finset (Fin 4 × Fin 4)).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
      _ = 16 := by simp [Fintype.card_prod, Fintype.card_fin]
  calc (violF1SameL A P).card
      ≤ ∑ p ∈ S, ((CubicSupport.D8.collisionSet A P).filter (fun q => q.1 p.1 = q.1 p.2)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ S, A.card ^ 5 * F :=
        Finset.sum_le_sum (fun p hp => sameSide_left_pair_card_le p.1 p.2
          (Finset.mem_filter.mp hp).2 A P F hF)
    _ = S.card * (A.card ^ 5 * F) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 16 * (A.card ^ 5 * F) := Nat.mul_le_mul_right _ hS16

theorem violF1SameR_card_le (A : Finset ℕ) (P : Polynomial ℤ) (F : ℕ)
    (hF : ∀ t : ℤ, (pairValueFibre A P t).card ≤ F) :
    (violF1SameR A P).card ≤ 16 * (A.card ^ 5 * F) := by
  classical
  set S := Finset.univ.filter (fun p : Fin 4 × Fin 4 => p.1 ≠ p.2) with hS
  have hS16 : S.card ≤ 16 := by
    calc S.card ≤ (Finset.univ : Finset (Fin 4 × Fin 4)).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
      _ = 16 := by simp [Fintype.card_prod, Fintype.card_fin]
  calc (violF1SameR A P).card
      ≤ ∑ p ∈ S, ((CubicSupport.D8.collisionSet A P).filter (fun q => q.2 p.1 = q.2 p.2)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ S, A.card ^ 5 * F :=
        Finset.sum_le_sum (fun p hp => sameSide_right_pair_card_le p.1 p.2
          (Finset.mem_filter.mp hp).2 A P F hF)
    _ = S.card * (A.card ^ 5 * F) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 16 * (A.card ^ 5 * F) := Nat.mul_le_mul_right _ hS16

/-- **`F1` splits**: a violation is either a cross-side coincidence or a same-side repeat. -/
theorem violF1_subset_violCross_union_same (A : Finset ℕ) (P : Polynomial ℤ) :
    CubicSupport.D8.violF1 A P ⊆
      CubicSupport.D8.violCross A P ∪ (violF1SameL A P ∪ violF1SameR A P) := by
  classical
  intro q hq
  obtain ⟨hcol, hnF1⟩ := Finset.mem_filter.mp hq
  by_cases hcross : CubicSupport.D8.F1cross q
  · refine Finset.mem_union_right _ ?_
    by_contra hnot
    have hnotL : q ∉ violF1SameL A P := fun h => hnot (Finset.mem_union_left _ h)
    have hnotR : q ∉ violF1SameR A P := fun h => hnot (Finset.mem_union_right _ h)
    have hinj1 : ∀ a b : Fin 4, a ≠ b → q.1 a ≠ q.1 b := by
      intro a b hab hab_eq
      apply hnotL
      unfold violF1SameL
      exact Finset.mem_biUnion.mpr
        ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩,
         Finset.mem_filter.mpr ⟨hcol, hab_eq⟩⟩
    have hinj2 : ∀ a b : Fin 4, a ≠ b → q.2 a ≠ q.2 b := by
      intro a b hab hab_eq
      apply hnotR
      unfold violF1SameR
      exact Finset.mem_biUnion.mpr
        ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩,
         Finset.mem_filter.mpr ⟨hcol, hab_eq⟩⟩
    exact hnF1 (CubicSupport.D8.F1_of_distinct q hcross hinj1 hinj2)
  · refine Finset.mem_union_left _ ?_
    exact Finset.mem_filter.mpr ⟨hcol, hcross⟩

/-- **`F1` row, conditional form**: the violation count is the cross-side part plus at most
`32 N⁵` times the maximal two-variable value-sum fibre. -/
theorem violF1_card_le_add_cross (A : Finset ℕ) (P : Polynomial ℤ) (F G : ℕ)
    (hF : ∀ t : ℤ, (pairValueFibre A P t).card ≤ F)
    (hG : (CubicSupport.D8.violCross A P).card ≤ G) :
    (CubicSupport.D8.violF1 A P).card ≤ G + 32 * (A.card ^ 5 * F) := by
  classical
  have h1 : (CubicSupport.D8.violF1 A P).card
      ≤ (CubicSupport.D8.violCross A P ∪ (violF1SameL A P ∪ violF1SameR A P)).card :=
    Finset.card_le_card (violF1_subset_violCross_union_same A P)
  have h2 : (CubicSupport.D8.violCross A P ∪ (violF1SameL A P ∪ violF1SameR A P)).card
      ≤ (CubicSupport.D8.violCross A P).card
        + (violF1SameL A P ∪ violF1SameR A P).card := Finset.card_union_le _ _
  have h3 : (violF1SameL A P ∪ violF1SameR A P).card
      ≤ (violF1SameL A P).card + (violF1SameR A P).card := Finset.card_union_le _ _
  have h4 : (violF1SameL A P).card ≤ 16 * (A.card ^ 5 * F) := violF1SameL_card_le A P F hF
  have h5 : (violF1SameR A P).card ≤ 16 * (A.card ^ 5 * F) := violF1SameR_card_le A P F hF
  omega

/-! #### The `F4` row's fibre structure

For a configuration of `violF4`, fixing the five coordinates `(x₀,x₁,x₂,x₃,y₃)` leaves the
triple `(y₀,y₁,y₂)` subject to **two** constraints: its `P`-value sum is determined exactly
(by `F0`), and its ordinary sum is determined up to the five possibilities allowed by `¬F4`.
That is the `N⁵ × (triple fibre)` decomposition of CMR's `F4` row. -/

/-- **`F4` fibre structure**: the triple `(y₀,y₁,y₂)` of an `F4`-violating configuration has its
value sum pinned exactly and its ordinary sum pinned within `5` possibilities. -/
theorem violF4_fibre_structure (A : Finset ℕ) (P : Polynomial ℤ)
    {q : (Fin 4 → ℕ) × (Fin 4 → ℕ)} (hq : q ∈ CubicSupport.D8.violF4 A P) :
    (∑ i : Fin 3, Polynomial.eval ((q.2 (Fin.castSucc i) : ℤ)) P)
        = (∑ i : Fin 4, Polynomial.eval ((q.1 i : ℤ)) P)
          - Polynomial.eval ((q.2 3 : ℤ)) P
      ∧ ∃ δ : ℤ, |δ| ≤ 2 ∧ (∑ i : Fin 3, ((q.2 (Fin.castSucc i) : ℤ)))
          = (∑ i : Fin 4, ((q.1 i : ℤ))) - ((q.2 3 : ℤ)) + δ := by
  classical
  -- `violF4 ⊆ collisionSet`, which carries `F0`; and `violF4` carries `¬ F4`
  have hcol : q ∈ CubicSupport.D8.collisionSet A P := (Finset.mem_filter.mp hq).1
  have hF0 : CubicSupport.D8.F0 P q := (Finset.mem_filter.mp hcol).2
  have hnF4 : ¬ CubicSupport.D8.F4 q := (Finset.mem_filter.mp hq).2
  unfold CubicSupport.D8.F0 CubicSupport.D8.psum at hF0
  unfold CubicSupport.D8.F4 at hnF4
  push_neg at hnF4
  -- split the four-term sums into triple plus fourth coordinate
  have hsplitP : (∑ i : Fin 4, Polynomial.eval ((q.1 i : ℤ)) P)
      = (∑ i : Fin 3, Polynomial.eval ((q.1 (Fin.castSucc i) : ℤ)) P)
        + Polynomial.eval ((q.1 3 : ℤ)) P := by
    simp [Fin.sum_univ_castSucc]
  have hsplitQ : (∑ i : Fin 4, Polynomial.eval ((q.2 i : ℤ)) P)
      = (∑ i : Fin 3, Polynomial.eval ((q.2 (Fin.castSucc i) : ℤ)) P)
        + Polynomial.eval ((q.2 3 : ℤ)) P := by
    simp [Fin.sum_univ_castSucc]
  have hsplitS : (∑ i : Fin 4, ((q.1 i : ℤ)))
      = (∑ i : Fin 3, ((q.1 (Fin.castSucc i) : ℤ))) + ((q.1 3 : ℤ)) := by
    simp [Fin.sum_univ_castSucc]
  have hsplitT : (∑ i : Fin 4, ((q.2 i : ℤ)))
      = (∑ i : Fin 3, ((q.2 (Fin.castSucc i) : ℤ))) + ((q.2 3 : ℤ)) := by
    simp [Fin.sum_univ_castSucc]
  constructor
  · -- the value sum is pinned exactly
    have := hF0
    rw [hsplitP, hsplitQ] at this
    linarith
  · -- the ordinary sum is pinned within the `±2` allowed by `¬F4`
    refine ⟨(∑ i : Fin 4, ((q.2 i : ℤ))) - (∑ i : Fin 4, ((q.1 i : ℤ))), ?_, ?_⟩
    · have h := abs_le.mp hnF4
      rw [abs_le]
      constructor <;> linarith [h.1, h.2]
    · rw [hsplitT]
      ring

/-- The first three coordinates of a quadruple. -/
def tripleOf (v : Fin 4 → ℕ) : Fin 3 → ℕ := fun i => v (Fin.castSucc i)

/-- The triple fibre: triples of `A` with prescribed ordinary sum and `P`-value sum. -/
noncomputable def tripleFibre (A : Finset ℕ) (P : Polynomial ℤ) (T S : ℤ) :
    Finset (Fin 3 → ℕ) :=
  (Fintype.piFinset (fun _ : Fin 3 => A)).filter
    (fun u => (∑ i, ((u i : ℤ))) = T ∧ (∑ i, Polynomial.eval ((u i : ℤ)) P) = S)

/-- `#(A⁴) = N⁴`. -/
theorem boxN_card' (A : Finset ℕ) : (CubicSupport.D8.boxN A).card = A.card ^ 4 := by
  unfold CubicSupport.D8.boxN
  rw [Fintype.card_piFinset]
  simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- A quadruple is determined by its triple and its last coordinate. -/
theorem quadruple_ext {v v' : Fin 4 → ℕ}
    (h1 : tripleOf v = tripleOf v') (h2 : v (Fin.last 3) = v' (Fin.last 3)) : v = v' := by
  funext i
  refine Fin.lastCases ?_ ?_ i
  · exact h2
  · intro j
    have := congrFun h1 j
    simpa only [tripleOf] using this

/-- **The `F4` row** (CMR `01_D8_*` §4): the `F4`-violation count is at most `N⁵` times the
maximal number of triples with a prescribed ordinary and `P`-value sum. -/
theorem violF4_card_le (A : Finset ℕ) (P : Polynomial ℤ) (F : ℕ)
    (hF : ∀ T S : ℤ, (tripleFibre A P T S).card ≤ F) :
    (CubicSupport.D8.violF4 A P).card ≤ 5 * A.card ^ 5 * F := by
  classical
  set V := CubicSupport.D8.violF4 A P with hV
  set g : (Fin 4 → ℕ) × (Fin 4 → ℕ) → (Fin 4 → ℕ) × ℕ :=
    fun q => (q.1, q.2 (Fin.last 3)) with hg
  have hfib : ∀ k ∈ V.image g, (V.filter (fun q => g q = k)).card ≤ 5 * F := by
    intro k _
    set T₀ : ℤ := (∑ i : Fin 4, ((k.1 i : ℤ))) - ((k.2 : ℤ)) with hT0
    set S₀ : ℤ := (∑ i : Fin 4, Polynomial.eval ((k.1 i : ℤ)) P)
      - Polynomial.eval ((k.2 : ℤ)) P with hS0
    have hmem : ∀ q ∈ V.filter (fun q => g q = k),
        tripleOf q.2 ∈ (Finset.Icc (T₀ - 2) (T₀ + 2)).biUnion
          (fun tt => tripleFibre A P tt S₀) := by
      intro q hq
      obtain ⟨hqV, hqk⟩ := Finset.mem_filter.mp hq
      obtain ⟨hvP, δ, hδ, hvS⟩ := violF4_fibre_structure A P hqV
      have hk1 : q.1 = k.1 := by simpa [hg] using congrArg Prod.fst hqk
      have hk2 : q.2 (Fin.last 3) = k.2 := by simpa [hg] using congrArg Prod.snd hqk
      -- convert the hypotheses into the goal's exact shape, by definitional equality
      have hvS' : (∑ i : Fin 3, ((tripleOf q.2 i : ℤ)))
          = (∑ i : Fin 4, ((q.1 i : ℤ))) - ((q.2 (Fin.last 3) : ℤ)) + δ := hvS
      have hvP' : (∑ i : Fin 3, Polynomial.eval ((tripleOf q.2 i : ℤ)) P)
          = (∑ i : Fin 4, Polynomial.eval ((q.1 i : ℤ)) P)
            - Polynomial.eval ((q.2 (Fin.last 3) : ℤ)) P := hvP
      have hsum : (∑ i : Fin 3, ((tripleOf q.2 i : ℤ))) = T₀ + δ := by
        rw [hvS', hk1, hk2, hT0]
      have hval : (∑ i : Fin 3, Polynomial.eval ((tripleOf q.2 i : ℤ)) P) = S₀ := by
        rw [hvP', hk1, hk2, hS0]
      have hqA : ∀ i : Fin 3, tripleOf q.2 i ∈ A := by
        have hcol : q ∈ CubicSupport.D8.collisionSet A P := (Finset.mem_filter.mp hqV).1
        obtain ⟨hqbox, -⟩ := Finset.mem_filter.mp hcol
        intro i
        exact Fintype.mem_piFinset.mp (Finset.mem_product.mp hqbox).2 (Fin.castSucc i)
      refine Finset.mem_biUnion.mpr ⟨T₀ + δ, ?_, ?_⟩
      · rw [Finset.mem_Icc]
        constructor <;> linarith [abs_le.mp hδ]
      · exact Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr hqA, hsum, hval⟩
    have hinj : ∀ q ∈ V.filter (fun q => g q = k), ∀ q' ∈ V.filter (fun q => g q = k),
        tripleOf q.2 = tripleOf q'.2 → q = q' := by
      intro q hq q' hq' heq
      obtain ⟨-, hqk⟩ := Finset.mem_filter.mp hq
      obtain ⟨-, hq'k⟩ := Finset.mem_filter.mp hq'
      have hk1 : q.1 = q'.1 := by
        rw [show q.1 = k.1 from by simpa [hg] using congrArg Prod.fst hqk,
          show q'.1 = k.1 from by simpa [hg] using congrArg Prod.fst hq'k]
      have hk2 : q.2 (Fin.last 3) = q'.2 (Fin.last 3) := by
        rw [show q.2 (Fin.last 3) = k.2 from by simpa [hg] using congrArg Prod.snd hqk,
          show q'.2 (Fin.last 3) = k.2 from by simpa [hg] using congrArg Prod.snd hq'k]
      exact Prod.ext hk1 (quadruple_ext heq hk2)
    have hcard_le : (V.filter (fun q => g q = k)).card
        ≤ ((Finset.Icc (T₀ - 2) (T₀ + 2)).biUnion (fun tt => tripleFibre A P tt S₀)).card :=
      Finset.card_le_card_of_injOn (fun q => tripleOf q.2) hmem hinj
    have hunion : ((Finset.Icc (T₀ - 2) (T₀ + 2)).biUnion
        (fun tt => tripleFibre A P tt S₀)).card
        ≤ ∑ tt ∈ Finset.Icc (T₀ - 2) (T₀ + 2), (tripleFibre A P tt S₀).card :=
      Finset.card_biUnion_le
    have hIcc : (Finset.Icc (T₀ - 2) (T₀ + 2)).card = 5 := by
      rw [Int.card_Icc]
      omega
    calc (V.filter (fun q => g q = k)).card
        ≤ ((Finset.Icc (T₀ - 2) (T₀ + 2)).biUnion (fun tt => tripleFibre A P tt S₀)).card :=
          hcard_le
      _ ≤ ∑ tt ∈ Finset.Icc (T₀ - 2) (T₀ + 2), (tripleFibre A P tt S₀).card := hunion
      _ ≤ ∑ tt ∈ Finset.Icc (T₀ - 2) (T₀ + 2), F :=
          Finset.sum_le_sum (fun tt _ => hF tt S₀)
      _ = (Finset.Icc (T₀ - 2) (T₀ + 2)).card * F := by
          rw [Finset.sum_const, smul_eq_mul]
      _ = 5 * F := by rw [hIcc]
  have himage : (V.image g).card ≤ A.card ^ 4 * A.card := by
    have hsub : V.image g ⊆ CubicSupport.D8.boxN A ×ˢ A := by
      intro k hk
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hk
      have hcol : q ∈ CubicSupport.D8.collisionSet A P := (Finset.mem_filter.mp hq).1
      obtain ⟨hqbox, -⟩ := Finset.mem_filter.mp hcol
      obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hqbox
      exact Finset.mem_product.mpr ⟨hq1, Fintype.mem_piFinset.mp hq2 (Fin.last 3)⟩
    calc (V.image g).card ≤ (CubicSupport.D8.boxN A ×ˢ A).card := Finset.card_le_card hsub
      _ = A.card ^ 4 * A.card := by rw [Finset.card_product, boxN_card']
  calc V.card = ∑ k ∈ V.image g, (V.filter (fun q => g q = k)).card :=
        Finset.card_eq_sum_card_fiberwise (fun q hq => Finset.mem_image_of_mem _ hq)
    _ ≤ ∑ k ∈ V.image g, (5 * F) := Finset.sum_le_sum hfib
    _ = (V.image g).card * (5 * F) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (A.card ^ 4 * A.card) * (5 * F) := Nat.mul_le_mul_right _ himage
    _ = 5 * A.card ^ 5 * F := by ring

/-- `natDegree = 3` forces the leading coefficient to be nonzero. -/
theorem coeff_three_ne_zero {P : Polynomial ℤ} (hdeg : P.natDegree = 3) : P.coeff 3 ≠ 0 := by
  intro h
  have hle : P.natDegree <= 2 := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr ?_
    intro n hn
    rcases Nat.lt_or_ge 3 n with h3 | h3
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    · have hn3 : n = 3 := by omega
      rw [hn3]; exact h
  omega

/-- **The `F4` triple fibre** (CMR §4): for a cubic `P`, the triples of `A` with prescribed
ordinary and `P`-value sum number at most `(2τ(|C|))³`, where `C` is the integer attached to the
affine-normalised sixth moment by `3C = (3aT+3b)³ − ΣU³`. -/
theorem tripleFibre_card_le (A : Finset ℕ) (P : Polynomial ℤ) (hdeg : P.natDegree = 3)
    (T S C : ℤ) (hCn : C ≠ 0)
    (h3C : 3 * C = (3 * P.coeff 3 * T + 3 * P.coeff 2) ^ 3
        - (27 * (P.coeff 3) ^ 2 * S
            - (9 * P.coeff 3 * P.coeff 1 - 3 * (P.coeff 2) ^ 2)
              * (3 * P.coeff 3 * T + 3 * P.coeff 2)
            - 3 * (27 * (P.coeff 3) ^ 2 * P.coeff 0 + 2 * (P.coeff 2) ^ 3
              - 9 * P.coeff 3 * P.coeff 2 * P.coeff 1))) :
    (tripleFibre A P T S).card ≤ (2 * C.natAbs.divisors.card) ^ 3 := by
  classical
  set a := P.coeff 3 with ha_def
  set b := P.coeff 2 with hb_def
  set c := P.coeff 1 with hc_def
  set e := P.coeff 0 with he_def
  have ha : a ≠ 0 := by
    rw [ha_def]; exact coeff_three_ne_zero hdeg
  set A' : Finset ℤ := A.image (fun n : ℕ => 3 * a * (n : ℤ) + b) with hA'
  set T' : ℤ := 3 * a * T + 3 * b with hT'
  set S' : ℤ := 27 * a ^ 2 * S - (9 * a * c - 3 * b ^ 2) * T'
    - 3 * (27 * a ^ 2 * e + 2 * b ^ 3 - 9 * a * b * c) with hS'
  -- injectivity of `u ↦ (3a u_i + b)`
  have hinj : ∀ u ∈ tripleFibre A P T S, ∀ u' ∈ tripleFibre A P T S,
      (fun i => 3 * a * (u i : ℤ) + b) = (fun i => 3 * a * (u' i : ℤ) + b) → u = u' := by
    intro u _ u' _ heq
    have h3a : (3 * a : ℤ) ≠ 0 := by
      intro h; exact ha (by linarith [h])
    funext i
    have hi := congrFun heq i
    have h0 : 3 * a * ((u i : ℤ) - (u' i : ℤ)) = 0 := by linarith
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd h h3a
    · have : (u i : ℤ) = (u' i : ℤ) := sub_eq_zero.mp h
      exact_mod_cast this
  -- the image lands in the sixth-moment set
  have hmem : ∀ u ∈ tripleFibre A P T S,
      (fun i => 3 * a * (u i : ℤ) + b)
        ∈ (Fintype.piFinset (fun _ : Fin 3 => A')).filter
            (fun U : Fin 3 → ℤ => (U 0 + U 1 + U 2) = T'
              ∧ (U 0 ^ 3 + U 1 ^ 3 + U 2 ^ 3) = S') := by
    intro u hu
    obtain ⟨-, huT, huS⟩ := Finset.mem_filter.mp hu
    have huA : ∀ i : Fin 3, u i ∈ A :=
      fun i => Fintype.mem_piFinset.mp (Finset.mem_filter.mp hu).1 i
    have hPeval : ∀ i : Fin 3, Polynomial.eval ((u i : ℤ)) P
        = a * (u i : ℤ) ^ 3 + b * (u i : ℤ) ^ 2 + c * (u i : ℤ) + e := by
      intro i
      have := cubic_eval_eq P hdeg ((u i : ℤ))
      rw [ha_def, hb_def, hc_def, he_def]
      exact this
    have hsumP : (∑ i : Fin 3, (a * (u i : ℤ) ^ 3 + b * (u i : ℤ) ^ 2
        + c * (u i : ℤ) + e)) = S := by
      rw [← huS]
      exact Finset.sum_congr rfl (fun i _ => (hPeval i).symm)
    have haff := triple_cubic_affine a b c e (fun i => (u i : ℤ))
    rw [hsumP] at haff
    have hUsum' : (∑ i : Fin 3, (3 * a * (u i : ℤ) + b)) = T' := by
      rw [hT', Finset.sum_add_distrib, ← Finset.mul_sum, huT]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      ring
    have hUsum : ((3 * a * (u 0 : ℤ) + b) + (3 * a * (u 1 : ℤ) + b)
        + (3 * a * (u 2 : ℤ) + b)) = T' := by
      rw [← Fin.sum_univ_three (f := fun j : Fin 3 => 3 * a * (u j : ℤ) + b)]
      exact hUsum'
    have hUcube' : (∑ i : Fin 3, (3 * a * (u i : ℤ) + b) ^ 3) = S' := by
      rw [hS', ← hUsum']
      linarith [haff]
    have hUcube : ((3 * a * (u 0 : ℤ) + b) ^ 3 + (3 * a * (u 1 : ℤ) + b) ^ 3
        + (3 * a * (u 2 : ℤ) + b) ^ 3) = S' := by
      rw [← Fin.sum_univ_three (f := fun j : Fin 3 => (3 * a * (u j : ℤ) + b) ^ 3)]
      exact hUcube'
    exact Finset.mem_filter.mpr
      ⟨Fintype.mem_piFinset.mpr (fun i => Finset.mem_image.mpr
        ⟨u i, huA i, by ring⟩), hUsum, hUcube⟩
  calc (tripleFibre A P T S).card
      ≤ ((Fintype.piFinset (fun _ : Fin 3 => A')).filter
            (fun U : Fin 3 → ℤ => (U 0 + U 1 + U 2) = T'
              ∧ (U 0 ^ 3 + U 1 ^ 3 + U 2 ^ 3) = S')).card :=
        Finset.card_le_card_of_injOn _ hmem hinj
    _ ≤ (2 * C.natAbs.divisors.card) ^ 3 := by
        refine triple_sixth_moment_le A' T' S' C hCn ?_
        rw [h3C]

/-! #### The `F4` row: the explicit coefficient

`tripleFibre_card_le` bounds a triple fibre by `(2τ(|C|))³`, where `C` is determined by `(T,S)`
through `3C = (3aT+3b)³ − ΣU³`. Below we exhibit that `C` explicitly, so the bound can be used
without any division by `3`.

*Not closed here:* the branch `C = 0`. It means a pairwise sum of the `U i = 3a u i + b` vanishes,
and then the fibre degenerates to the pairs with a fixed ordinary sum, so it can reach `N` instead
of `M^ε`. A single `F` in `violF4_card_le` therefore cannot be `M^ε`; closing that branch needs a
key count for the degenerate pairs (a degree-three equation in the free coordinate), which is not
yet formalised. -/

/-- The integer `C` of the affine-normalised sixth-moment identity, as a function of `(T,S)`. -/
def violF4Coeff (P : Polynomial ℤ) (T S : ℤ) : ℤ :=
  9 * (P.coeff 3 * T + P.coeff 2) ^ 3
    - 9 * (P.coeff 3) ^ 2 * S
    + 3 * (3 * P.coeff 3 * P.coeff 1 - (P.coeff 2) ^ 2) * (P.coeff 3 * T + P.coeff 2)
    + (27 * (P.coeff 3) ^ 2 * P.coeff 0 + 2 * (P.coeff 2) ^ 3
        - 9 * P.coeff 3 * P.coeff 2 * P.coeff 1)

/-- `violF4Coeff` is exactly the `C` demanded by `tripleFibre_card_le`. -/
theorem three_mul_violF4Coeff (P : Polynomial ℤ) (T S : ℤ) :
    3 * violF4Coeff P T S
      = (3 * P.coeff 3 * T + 3 * P.coeff 2) ^ 3
        - (27 * (P.coeff 3) ^ 2 * S
            - (9 * P.coeff 3 * P.coeff 1 - 3 * (P.coeff 2) ^ 2)
              * (3 * P.coeff 3 * T + 3 * P.coeff 2)
            - 3 * (27 * (P.coeff 3) ^ 2 * P.coeff 0 + 2 * (P.coeff 2) ^ 3
              - 9 * P.coeff 3 * P.coeff 2 * P.coeff 1)) := by
  unfold violF4Coeff
  ring

/-- **The `F4` triple fibre, with the explicit coefficient.** -/
theorem tripleFibre_card_le_coeff (A : Finset ℕ) (P : Polynomial ℤ) (hdeg : P.natDegree = 3)
    (T S : ℤ) (hC : violF4Coeff P T S ≠ 0) :
    (tripleFibre A P T S).card
      ≤ (2 * (violF4Coeff P T S).natAbs.divisors.card) ^ 3 :=
  tripleFibre_card_le A P hdeg T S (violF4Coeff P T S) hC (three_mul_violF4Coeff P T S)

/-- **Degenerate sixth-moment fibre.** When `T ^ 3 = S` (the image of the `C = 0` branch), a
vanishing pairwise sum forces the triple to be pinned by a single free coordinate: two of the three
coordinates are determined by the third, so the fibre is at most `3 * |A|` instead of `M^ε`. -/
theorem triple_sixth_moment_degenerate (A : Finset ℤ) (T S : ℤ) (hTS : T ^ 3 = S) :
    ((Fintype.piFinset (fun _ : Fin 3 => A)).filter
        (fun u : Fin 3 → ℤ => (∑ i, u i) = T ∧ (∑ i, u i ^ 3) = S)).card
      ≤ 3 * A.card := by
  classical
  set F := (Fintype.piFinset (fun _ : Fin 3 => A)).filter
    (fun u : Fin 3 → ℤ => (∑ i, u i) = T ∧ (∑ i, u i ^ 3) = S) with hF
  have hzero : ∀ u ∈ F, u 0 + u 1 = 0 ∨ u 0 + u 2 = 0 ∨ u 1 + u 2 = 0 := by
    intro u hu
    obtain ⟨-, huT, huS⟩ := Finset.mem_filter.mp hu
    have hsum : u 0 + u 1 + u 2 = T := by
      rw [← huT, Fin.sum_univ_three]
    have hcube : u 0 ^ 3 + u 1 ^ 3 + u 2 ^ 3 = S := by
      rw [← huS, Fin.sum_univ_three]
    have h := triple_pairwise_product (u 0) (u 1) (u 2)
    rw [hsum, hcube, hTS] at h
    have h0 : (u 0 + u 1) * (u 0 + u 2) * (u 1 + u 2) = 0 := by linarith
    rcases mul_eq_zero.mp h0 with h1 | h1
    · rcases mul_eq_zero.mp h1 with h2 | h2
      · exact Or.inl h2
      · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h1)
  have hcover : F ⊆ (F.filter (fun u => u 0 + u 1 = 0))
      ∪ ((F.filter (fun u => u 0 + u 2 = 0)) ∪ (F.filter (fun u => u 1 + u 2 = 0))) := by
    intro u hu
    rcases hzero u hu with h | h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu, h⟩)
    · exact Finset.mem_union_right _ <|
        Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu, h⟩)
    · exact Finset.mem_union_right _ <|
        Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu, h⟩)
  have hpiece1 : (F.filter (fun u => u 0 + u 1 = 0)).card ≤ A.card := by
    have hinj : ∀ u ∈ F.filter (fun u => u 0 + u 1 = 0),
        ∀ v ∈ F.filter (fun u => u 0 + u 1 = 0), u 0 = v 0 → u = v := by
      intro u hu v hv h0
      obtain ⟨huF, hu1⟩ := Finset.mem_filter.mp hu
      obtain ⟨hvF, hv1⟩ := Finset.mem_filter.mp hv
      have huT : u 0 + u 1 + u 2 = T := by
        rw [← (Finset.mem_filter.mp huF).2.1, Fin.sum_univ_three]
      have hvT : v 0 + v 1 + v 2 = T := by
        rw [← (Finset.mem_filter.mp hvF).2.1, Fin.sum_univ_three]
      have h1 : u 1 = v 1 := by linarith
      have h2 : u 2 = v 2 := by linarith
      funext i
      fin_cases i <;> simp_all
    have hmem : ∀ u ∈ F.filter (fun u => u 0 + u 1 = 0), u 0 ∈ A := by
      intro u hu
      have huF := (Finset.mem_filter.mp hu).1
      exact Fintype.mem_piFinset.mp (Finset.mem_filter.mp huF).1 0
    exact Finset.card_le_card_of_injOn (fun u => u 0) hmem hinj
  have hpiece2 : (F.filter (fun u => u 0 + u 2 = 0)).card ≤ A.card := by
    have hinj : ∀ u ∈ F.filter (fun u => u 0 + u 2 = 0),
        ∀ v ∈ F.filter (fun u => u 0 + u 2 = 0), u 0 = v 0 → u = v := by
      intro u hu v hv h0
      obtain ⟨huF, hu1⟩ := Finset.mem_filter.mp hu
      obtain ⟨hvF, hv1⟩ := Finset.mem_filter.mp hv
      have huT : u 0 + u 1 + u 2 = T := by
        rw [← (Finset.mem_filter.mp huF).2.1, Fin.sum_univ_three]
      have hvT : v 0 + v 1 + v 2 = T := by
        rw [← (Finset.mem_filter.mp hvF).2.1, Fin.sum_univ_three]
      have h2 : u 2 = v 2 := by linarith
      have h1 : u 1 = v 1 := by linarith
      funext i
      fin_cases i <;> simp_all
    have hmem : ∀ u ∈ F.filter (fun u => u 0 + u 2 = 0), u 0 ∈ A := by
      intro u hu
      have huF := (Finset.mem_filter.mp hu).1
      exact Fintype.mem_piFinset.mp (Finset.mem_filter.mp huF).1 0
    exact Finset.card_le_card_of_injOn (fun u => u 0) hmem hinj
  have hpiece3 : (F.filter (fun u => u 1 + u 2 = 0)).card ≤ A.card := by
    have hinj : ∀ u ∈ F.filter (fun u => u 1 + u 2 = 0),
        ∀ v ∈ F.filter (fun u => u 1 + u 2 = 0), u 1 = v 1 → u = v := by
      intro u hu v hv h1
      obtain ⟨huF, hu1⟩ := Finset.mem_filter.mp hu
      obtain ⟨hvF, hv1⟩ := Finset.mem_filter.mp hv
      have huT : u 0 + u 1 + u 2 = T := by
        rw [← (Finset.mem_filter.mp huF).2.1, Fin.sum_univ_three]
      have hvT : v 0 + v 1 + v 2 = T := by
        rw [← (Finset.mem_filter.mp hvF).2.1, Fin.sum_univ_three]
      have h2 : u 2 = v 2 := by linarith
      have h0 : u 0 = v 0 := by linarith
      funext i
      fin_cases i <;> simp_all
    have hmem : ∀ u ∈ F.filter (fun u => u 1 + u 2 = 0), u 1 ∈ A := by
      intro u hu
      have huF := (Finset.mem_filter.mp hu).1
      exact Fintype.mem_piFinset.mp (Finset.mem_filter.mp huF).1 1
    exact Finset.card_le_card_of_injOn (fun u => u 1) hmem hinj
  calc F.card ≤ ((F.filter (fun u => u 0 + u 1 = 0))
        ∪ ((F.filter (fun u => u 0 + u 2 = 0)) ∪ (F.filter (fun u => u 1 + u 2 = 0)))).card :=
        Finset.card_le_card hcover
    _ ≤ (F.filter (fun u => u 0 + u 1 = 0)).card
        + ((F.filter (fun u => u 0 + u 2 = 0)) ∪ (F.filter (fun u => u 1 + u 2 = 0))).card :=
        Finset.card_union_le _ _
    _ ≤ (F.filter (fun u => u 0 + u 1 = 0)).card
        + ((F.filter (fun u => u 0 + u 2 = 0)).card + (F.filter (fun u => u 1 + u 2 = 0)).card) := by
        have hle := Finset.card_union_le (F.filter (fun u => u 0 + u 2 = 0))
          (F.filter (fun u => u 1 + u 2 = 0))
        omega
    _ ≤ 3 * A.card := by omega

/-- **Root counting**: a nonzero integer polynomial of degree at most three has at most three integer
roots inside a finite set. This is the tool that turns the degenerate-key condition
`P y + (c1 - y)^3 = c2` into at most three candidates for `y`. -/
theorem int_roots_le_three (p : Polynomial ℤ) (hp : p ≠ 0) (hdeg : p.natDegree ≤ 3)
    (A : Finset ℤ) :
    (A.filter (fun y => p.eval y = 0)).card ≤ 3 := by
  classical
  have hsub : A.filter (fun y => p.eval y = 0) ⊆ p.roots.toFinset := by
    intro y hy
    obtain ⟨-, hy0⟩ := Finset.mem_filter.mp hy
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp]
    exact hy0
  calc (A.filter (fun y => p.eval y = 0)).card ≤ p.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ p.roots.card := Multiset.toFinset_card_le _
    _ ≤ p.natDegree := Polynomial.card_roots' p
    _ ≤ 3 := hdeg

/-- The polynomial whose roots are the `y` with `P y + (c1 - y)^3 = c2`. -/
noncomputable def degenPoly (P : Polynomial ℤ) (c1 c2 : ℤ) : Polynomial ℤ :=
  P + (Polynomial.C c1 - Polynomial.X) ^ 3 - Polynomial.C c2

theorem degenPoly_eval (P : Polynomial ℤ) (c1 c2 y : ℤ) :
    (degenPoly P c1 c2).eval y = P.eval y + (c1 - y) ^ 3 - c2 := by
  unfold degenPoly
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X]

/-- Explicit expansion of the degenerate cube, written so that `ring` sees a single scalar shape. -/
theorem cube_expand (c1 : ℤ) :
    ((Polynomial.C c1 : Polynomial ℤ) - Polynomial.X) ^ 3
      = (Polynomial.C c1) ^ 3 - (3 : Polynomial ℤ) * (Polynomial.C c1) ^ 2 * Polynomial.X
        + (3 : Polynomial ℤ) * Polynomial.C c1 * Polynomial.X ^ 2 - Polynomial.X ^ 3 := by
  ring

/-- The cubic coefficient of the degenerate cube is `-1`, independent of `c1`. -/
theorem cube_coeff_three (c1 : ℤ) :
    (((Polynomial.C c1 : Polynomial ℤ) - Polynomial.X) ^ 3).coeff 3 = -1 := by
  rw [cube_expand]
  have e1 : ((Polynomial.C c1 : Polynomial ℤ) ^ 3).coeff 3 = 0 := by
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    compute_degree
    omega
  have e2 : ((3 : Polynomial ℤ) * (Polynomial.C c1) ^ 2 * Polynomial.X).coeff 3 = 0 := by
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    compute_degree
    omega
  have e3 : ((3 : Polynomial ℤ) * Polynomial.C c1 * Polynomial.X ^ 2).coeff 3 = 0 := by
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    compute_degree
    omega
  rw [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_sub, e1, e2, e3]
  simp [Polynomial.coeff_X_pow]

theorem degenPoly_coeff_three (P : Polynomial ℤ) (c1 c2 : ℤ) :
    (degenPoly P c1 c2).coeff 3 = P.coeff 3 - 1 := by
  unfold degenPoly
  have e4 : ((Polynomial.C c2 : Polynomial ℤ)).coeff 3 = 0 := by
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    compute_degree
    omega
  rw [Polynomial.coeff_sub, Polynomial.coeff_add, cube_coeff_three, e4]
  ring

theorem degenPoly_natDegree_le (P : Polynomial ℤ) (hdeg : P.natDegree ≤ 3) (c1 c2 : ℤ) :
    (degenPoly P c1 c2).natDegree ≤ 3 := by
  unfold degenPoly
  rw [cube_expand]
  compute_degree
  omega

/-- The degenerate polynomial is nonzero as soon as `P.coeff 3 ≠ 1`: its cubic coefficient is
`P.coeff 3 − 1`. This is what makes the root count apply. -/
theorem degenPoly_ne_zero (P : Polynomial ℤ) (hcoeff : P.coeff 3 ≠ 1) (c1 c2 : ℤ) :
    degenPoly P c1 c2 ≠ 0 := by
  intro hp
  have h3 : (degenPoly P c1 c2).coeff 3 = 0 := by rw [hp]; simp
  rw [degenPoly_coeff_three] at h3
  exact hcoeff (by linarith)

/-- **Degenerate key bound.** When `P.coeff 3 ≠ 1`, the `y` solving `P y + (c1 - y)^3 = c2` form at
most three values. Applied with `c1 = Σx + δ` and `c2 = ΣP(x)`, this bounds the number of `y₃` that
can make the `C = 0` branch fire. -/
theorem degen_roots_le_three (P : Polynomial ℤ) (hdeg : P.natDegree ≤ 3)
    (hcoeff : P.coeff 3 ≠ 1) (c1 c2 : ℤ) (A : Finset ℤ) :
    (A.filter (fun y => P.eval y + (c1 - y) ^ 3 = c2)).card ≤ 3 := by
  classical
  have hset : A.filter (fun y => P.eval y + (c1 - y) ^ 3 = c2)
      = A.filter (fun y => (degenPoly P c1 c2).eval y = 0) := by
    apply Finset.filter_congr
    intro y _
    rw [degenPoly_eval]
    constructor <;> intro h <;> linarith
  rw [hset]
  exact int_roots_le_three _ (degenPoly_ne_zero P hcoeff c1 c2)
    (degenPoly_natDegree_le P hdeg c1 c2) A

/-- General root count: a nonzero integer polynomial has at most `natDegree` integer roots. This
supersedes the degree-three form and is what the quadratic degenerate-key equation needs. -/
theorem int_roots_card_le_natDegree (p : Polynomial ℤ) (hp : p ≠ 0) (A : Finset ℤ) :
    (A.filter (fun y => p.eval y = 0)).card ≤ p.natDegree := by
  classical
  have hsub : A.filter (fun y => p.eval y = 0) ⊆ p.roots.toFinset := by
    intro y hy
    obtain ⟨-, hy0⟩ := Finset.mem_filter.mp hy
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp]
    exact hy0
  calc (A.filter (fun y => p.eval y = 0)).card ≤ p.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ p.roots.card := Multiset.toFinset_card_le _
    _ ≤ p.natDegree := Polynomial.card_roots' p

/-- Quadruples of `A` with a prescribed ordinary sum number at most `|A| ^ 3`. This bounds the number
of `x` for which the degenerate leading coefficient `3a(Σx + δ) + 4b` can vanish. -/
theorem card_boxN_sum_le (A : Finset ℕ) (s : ℤ) :
    ((Fintype.piFinset (fun _ : Fin 4 => A)).filter
        (fun x : Fin 4 → ℕ => (∑ i, ((x i : ℤ))) = s)).card ≤ A.card ^ 3 := by
  classical
  set F := (Fintype.piFinset (fun _ : Fin 4 => A)).filter
    (fun x : Fin 4 → ℕ => (∑ i, ((x i : ℤ))) = s) with hF
  have hinj : ∀ x ∈ F, ∀ y ∈ F, (x 0, x 1, x 2) = (y 0, y 1, y 2) → x = y := by
    intro x hx y hy heq
    obtain ⟨hxF, hxT⟩ := Finset.mem_filter.mp hx
    obtain ⟨hyF, hyT⟩ := Finset.mem_filter.mp hy
    have hx4 : ((x 0 : ℤ) + x 1 + x 2 + x 3) = s := by
      rw [← hxT, Fin.sum_univ_four]
    have hy4 : ((y 0 : ℤ) + y 1 + y 2 + y 3) = s := by
      rw [← hyT, Fin.sum_univ_four]
    have h0 : x 0 = y 0 := by simpa using congrArg Prod.fst heq
    have h1 : x 1 = y 1 := by simpa using congrArg (fun p : ℕ × ℕ × ℕ => p.2.1) heq
    have h2 : x 2 = y 2 := by simpa using congrArg (fun p : ℕ × ℕ × ℕ => p.2.2) heq
    have h3 : x 3 = y 3 := by
      have hz : (x 3 : ℤ) = (y 3 : ℤ) := by
        rw [h0, h1, h2] at hx4
        linarith
      exact_mod_cast hz
    funext i
    fin_cases i <;> assumption
  have hmem : ∀ x ∈ F, (x 0, x 1, x 2) ∈ A ×ˢ A ×ˢ A := by
    intro x hx
    obtain ⟨hxF, -⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_product.mpr
      ⟨Fintype.mem_piFinset.mp hxF 0,
       Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mp hxF 1,
         Fintype.mem_piFinset.mp hxF 2⟩⟩
  calc F.card ≤ (A ×ˢ A ×ˢ A).card := Finset.card_le_card_of_injOn _ hmem hinj
    _ = A.card ^ 3 := by
        rw [Finset.card_product, Finset.card_product]; ring

/-- **The degenerate-key polynomial.** Substituting `T = A₀ − y` and `S = sP − P(y)` into
`violF4Coeff` gives a polynomial in `y`; we write it by its explicit coefficients. Its `y²`
coefficient is `9a²(3aA₀ + 4b)`, so it is nonzero unless that factor vanishes. -/
noncomputable def degenKeyPoly (P : Polynomial ℤ) (A₀ sP : ℤ) : Polynomial ℤ :=
  Polynomial.C (9 * (P.coeff 3) ^ 2 * (3 * P.coeff 3 * A₀ + 4 * P.coeff 2))
      * Polynomial.X ^ 2
    + Polynomial.C (-(3 * P.coeff 3) * (3 * P.coeff 3 * A₀ + 2 * P.coeff 2)
        * (3 * P.coeff 3 * A₀ + 4 * P.coeff 2)) * Polynomial.X
    + Polynomial.C (9 * (P.coeff 3) ^ 3 * A₀ ^ 3
        + 27 * (P.coeff 3) ^ 2 * P.coeff 2 * A₀ ^ 2
        + 9 * (P.coeff 3) ^ 2 * P.coeff 1 * A₀
        + 24 * P.coeff 3 * (P.coeff 2) ^ 2 * A₀
        + 36 * (P.coeff 3) ^ 2 * P.coeff 0 - 9 * (P.coeff 3) ^ 2 * sP
        + 8 * (P.coeff 2) ^ 3)

/-- `degenKeyPoly` evaluates to the coefficient of the degenerate branch. -/
theorem degenKeyPoly_eval (P : Polynomial ℤ) (hdeg : P.natDegree = 3) (A₀ sP y : ℤ) :
    (degenKeyPoly P A₀ sP).eval y = violF4Coeff P (A₀ - y) (sP - P.eval y) := by
  rw [cubic_eval_eq P hdeg y]
  unfold degenKeyPoly violF4Coeff
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X]
  ring_nf

theorem degenKeyPoly_coeff_two (P : Polynomial ℤ) (A₀ sP : ℤ) :
    (degenKeyPoly P A₀ sP).coeff 2
      = 9 * (P.coeff 3) ^ 2 * (3 * P.coeff 3 * A₀ + 4 * P.coeff 2) := by
  unfold degenKeyPoly
  rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
  norm_num

theorem degenKeyPoly_natDegree_le (P : Polynomial ℤ) (A₀ sP : ℤ) :
    (degenKeyPoly P A₀ sP).natDegree ≤ 3 := by
  unfold degenKeyPoly
  compute_degree; omega

/-- The degenerate-key polynomial is nonzero when the leading factor does not vanish. -/
theorem degenKeyPoly_ne_zero (P : Polynomial ℤ) (A₀ sP : ℤ)
    (ha : P.coeff 3 ≠ 0) (hlead : 3 * P.coeff 3 * A₀ + 4 * P.coeff 2 ≠ 0) :
    degenKeyPoly P A₀ sP ≠ 0 := by
  intro hp
  have h3 : (degenKeyPoly P A₀ sP).coeff 2 = 0 := by rw [hp]; simp
  rw [degenKeyPoly_coeff_two] at h3
  rcases mul_eq_zero.mp h3 with h | h
  · rcases mul_eq_zero.mp h with h9 | hsq
    · norm_num at h9
    · by_contra hc
      have hpos : 0 < P.coeff 3 ^ 2 := by positivity
      linarith
  · exact hlead h

/-- **At most two degenerate `y` per key**, when the leading factor is nonzero. -/
theorem degenKey_roots_le_three (P : Polynomial ℤ) (hdeg : P.natDegree = 3)
    (ha : P.coeff 3 ≠ 0) (A₀ sP : ℤ)
    (hlead : 3 * P.coeff 3 * A₀ + 4 * P.coeff 2 ≠ 0) (Y : Finset ℤ) :
    (Y.filter (fun y => violF4Coeff P (A₀ - y) (sP - P.eval y) = 0)).card ≤ 3 := by
  classical
  have hset : Y.filter (fun y => violF4Coeff P (A₀ - y) (sP - P.eval y) = 0)
      = Y.filter (fun y => (degenKeyPoly P A₀ sP).eval y = 0) := by
    apply Finset.filter_congr
    intro y _
    rw [degenKeyPoly_eval P hdeg]
  rw [hset]
  exact le_trans (int_roots_card_le_natDegree _ (degenKeyPoly_ne_zero P A₀ sP ha hlead) Y)
    (degenKeyPoly_natDegree_le P A₀ sP)

/-- The natural-number set `A` viewed inside `ℤ`. -/
abbrev castA (A : Finset ℕ) : Finset ℤ := A.image (fun n : ℕ => (n : ℤ))

theorem castA_card (A : Finset ℕ) : (castA A).card = A.card :=
  Finset.card_image_of_injective _ (fun a b h => by exact_mod_cast h)

/-- **The degenerate key count**: the number of `(x, y, δ)` with `δ` in the `±2` window for which
the `F4` coefficient vanishes is at most `20 N⁴`. The `x` for which the leading factor
`3a(Σx+δ)+4b` can vanish number at most `N³` (`card_boxN_sum_le`); for every other `x` the
degenerate equation is a nonzero polynomial in `y`, giving at most three `y` per `(x, δ)`. -/
theorem degenKeys_card_le (A : Finset ℕ) (P : Polynomial ℤ) (hdeg : P.natDegree = 3) :
    ((Finset.Icc (-2 : ℤ) 2).biUnion (fun δ =>
      ((Fintype.piFinset (fun _ : Fin 4 => A)) ×ˢ (castA A)).filter
        (fun q : (Fin 4 → ℕ) × ℤ =>
          violF4Coeff P ((∑ i, ((q.1 i : ℤ))) - q.2 + δ)
            ((∑ i, Polynomial.eval ((q.1 i : ℤ)) P) - Polynomial.eval q.2 P) = 0))).card
      ≤ 20 * A.card ^ 4 := by
  classical
  set D : Finset ℤ := Finset.Icc (-2 : ℤ) 2 with hD
  set B := Fintype.piFinset (fun _ : Fin 4 => A) with hB
  set C := castA A with hC
  have hCc : C.card = A.card := castA_card A
  have ha : P.coeff 3 ≠ 0 := coeff_three_ne_zero hdeg
  have hIcc : D.card = 5 := by rw [hD, Int.card_Icc]; norm_num
  have hBc : B.card = A.card ^ 4 := by
    rw [hB, Fintype.card_piFinset]
    simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  set G : ℤ → Finset ((Fin 4 → ℕ) × ℤ) := fun δ =>
    (B ×ˢ C).filter
      (fun q : (Fin 4 → ℕ) × ℤ =>
        violF4Coeff P ((∑ i, ((q.1 i : ℤ))) - q.2 + δ)
          ((∑ i, Polynomial.eval ((q.1 i : ℤ)) P) - Polynomial.eval q.2 P) = 0) with hG
  change (D.biUnion G).card ≤ 20 * A.card ^ 4
  have hstep : ∀ δ : ℤ, (G δ).card ≤ 4 * A.card ^ 4 := by
    intro δ
    set S := (B ×ˢ C).filter
      (fun q : (Fin 4 → ℕ) × ℤ =>
        violF4Coeff P ((∑ i, ((q.1 i : ℤ))) - q.2 + δ)
          ((∑ i, Polynomial.eval ((q.1 i : ℤ)) P) - Polynomial.eval q.2 P) = 0) with hS
    set Z : Finset (Fin 4 → ℕ) := B.filter
      (fun x : Fin 4 → ℕ => 3 * P.coeff 3 * ((∑ i, ((x i : ℤ))) + δ) + 4 * P.coeff 2 = 0)
      with hZ
    have hZc : Z.card ≤ A.card ^ 3 := by
      by_cases hne : Z.Nonempty
      · obtain ⟨x₀, hx₀⟩ := hne
        have hsub : Z ⊆ B.filter
            (fun x : Fin 4 → ℕ => (∑ i, ((x i : ℤ))) = (∑ i, ((x₀ i : ℤ)))) := by
          intro x hx
          obtain ⟨hxB, hxeq⟩ := Finset.mem_filter.mp hx
          obtain ⟨-, hx₀eq⟩ := Finset.mem_filter.mp hx₀
          refine Finset.mem_filter.mpr ⟨hxB, ?_⟩
          have h : 3 * P.coeff 3 * (((∑ i, ((x i : ℤ))) + δ)
              - ((∑ i, ((x₀ i : ℤ))) + δ)) = 0 := by linarith
          rcases mul_eq_zero.mp h with h' | h'
          · rcases mul_eq_zero.mp h' with h'' | h''
            · norm_num at h''
            · exact absurd h'' ha
          · linarith
        calc Z.card ≤ (B.filter
              (fun x : Fin 4 → ℕ => (∑ i, ((x i : ℤ))) = (∑ i, ((x₀ i : ℤ))))).card :=
              Finset.card_le_card hsub
          _ ≤ A.card ^ 3 := by rw [hB]; exact card_boxN_sum_le A _
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
    have hsplit : S.card
        ≤ (S.filter (fun q => 3 * P.coeff 3 * ((∑ i, ((q.1 i : ℤ))) + δ) + 4 * P.coeff 2 = 0)).card
          + (S.filter (fun q => ¬ (3 * P.coeff 3 * ((∑ i, ((q.1 i : ℤ))) + δ) + 4 * P.coeff 2 = 0))).card := by
      have h : (S.filter (fun q : (Fin 4 → ℕ) × ℤ =>
            3 * P.coeff 3 * ((∑ i, ((q.1 i : ℤ))) + δ) + 4 * P.coeff 2 = 0)).card
          + (S.filter (fun q : (Fin 4 → ℕ) × ℤ =>
              ¬ (3 * P.coeff 3 * ((∑ i, ((q.1 i : ℤ))) + δ) + 4 * P.coeff 2 = 0))).card
          = S.card :=
        Finset.card_filter_add_card_filter_not _
      omega
    have hbad : (S.filter (fun q => 3 * P.coeff 3 * ((∑ i, ((q.1 i : ℤ))) + δ) + 4 * P.coeff 2 = 0)).card
        ≤ Z.card * C.card := by
      have hsub : S.filter (fun q : (Fin 4 → ℕ) × ℤ =>
          3 * P.coeff 3 * ((∑ i, ((q.1 i : ℤ))) + δ) + 4 * P.coeff 2 = 0) ⊆ Z ×ˢ C := by
        intro q hq
        obtain ⟨hqS, hqx⟩ := Finset.mem_filter.mp hq
        obtain ⟨hqBC, -⟩ := Finset.mem_filter.mp hqS
        obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hqBC
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hq1, hqx⟩, hq2⟩
      calc (S.filter (fun q : (Fin 4 → ℕ) × ℤ =>
            3 * P.coeff 3 * ((∑ i, ((q.1 i : ℤ))) + δ) + 4 * P.coeff 2 = 0)).card
          ≤ (Z ×ˢ C).card := Finset.card_le_card hsub
        _ = Z.card * C.card := Finset.card_product _ _
    have hgood : (S.filter (fun q => ¬ (3 * P.coeff 3 * ((∑ i, ((q.1 i : ℤ))) + δ) + 4 * P.coeff 2 = 0))).card
        ≤ A.card ^ 4 * 3 := by
      set S' := S.filter (fun q : (Fin 4 → ℕ) × ℤ =>
        ¬ (3 * P.coeff 3 * ((∑ i, ((q.1 i : ℤ))) + δ) + 4 * P.coeff 2 = 0)) with hS'
      have hmaps : ∀ q ∈ S', q.1 ∈ B := by
        intro q hq
        obtain ⟨hqS, -⟩ := Finset.mem_filter.mp hq
        exact (Finset.mem_product.mp (Finset.mem_filter.mp hqS).1).1
      have hfib : ∀ x ∈ B, (S'.filter (fun q => q.1 = x)).card ≤ 3 := by
        intro x hxB
        by_cases hemp : (S'.filter (fun q => q.1 = x)).Nonempty
        · obtain ⟨q₀, hq₀⟩ := hemp
          have hlead : 3 * P.coeff 3 * ((∑ i, ((x i : ℤ))) + δ) + 4 * P.coeff 2 ≠ 0 := by
            have h := (Finset.mem_filter.mp (Finset.mem_filter.mp hq₀).1).2
            have hx0 : q₀.1 = x := (Finset.mem_filter.mp hq₀).2
            rwa [hx0] at h
          have hinj : ∀ q ∈ S'.filter (fun q => q.1 = x), ∀ q' ∈ S'.filter (fun q => q.1 = x),
              q.2 = q'.2 → q = q' := by
            intro q hq q' hq' heq
            have h1 : q.1 = x := (Finset.mem_filter.mp hq).2
            have h2 : q'.1 = x := (Finset.mem_filter.mp hq').2
            exact Prod.ext (h1.trans h2.symm) heq
          have hkey : ∀ q ∈ S'.filter (fun q => q.1 = x),
              q.2 ∈ (C.filter (fun y => violF4Coeff P (((∑ i, ((x i : ℤ))) + δ) - y)
                (((∑ i, Polynomial.eval ((x i : ℤ)) P)) - Polynomial.eval y P) = 0)) := by
            intro q hq
            obtain ⟨hqS', hqx⟩ := Finset.mem_filter.mp hq
            obtain ⟨hqS, -⟩ := Finset.mem_filter.mp hqS'
            obtain ⟨hqBC, hqcoeff⟩ := Finset.mem_filter.mp hqS
            obtain ⟨-, hq2⟩ := Finset.mem_product.mp hqBC
            have hx1 : q.1 = x := hqx
            refine Finset.mem_filter.mpr ⟨hq2, ?_⟩
            rw [hx1] at hqcoeff
            have harg : (∑ i, ((x i : ℤ))) + δ - q.2 = (∑ i, ((x i : ℤ))) - q.2 + δ := by ring
            rw [harg]
            exact hqcoeff
          calc (S'.filter (fun q => q.1 = x)).card
              ≤ (C.filter (fun y => violF4Coeff P (((∑ i, ((x i : ℤ))) + δ) - y)
                  (((∑ i, Polynomial.eval ((x i : ℤ)) P)) - Polynomial.eval y P) = 0)).card :=
                Finset.card_le_card_of_injOn (fun q => q.2) hkey hinj
            _ ≤ 3 := degenKey_roots_le_three P hdeg ha _ _ hlead C
        · rw [Finset.not_nonempty_iff_eq_empty.mp hemp]; simp
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      calc ∑ x ∈ B, (S'.filter (fun q => q.1 = x)).card
          ≤ ∑ _x ∈ B, 3 := Finset.sum_le_sum hfib
        _ = B.card * 3 := by rw [Finset.sum_const, smul_eq_mul]
        _ = A.card ^ 4 * 3 := by rw [hBc]
    calc S.card ≤ _ + _ := hsplit
      _ ≤ Z.card * C.card + A.card ^ 4 * 3 := Nat.add_le_add hbad hgood
      _ ≤ A.card ^ 3 * A.card + A.card ^ 4 * 3 :=
          Nat.add_le_add (Nat.mul_le_mul hZc (le_of_eq hCc)) (le_refl _)
      _ = 4 * A.card ^ 4 := by ring
  calc (D.biUnion G).card
      ≤ ∑ δ ∈ D, (G δ).card := Finset.card_biUnion_le
    _ ≤ ∑ _δ ∈ D, 4 * A.card ^ 4 := Finset.sum_le_sum (fun δ _ => hstep δ)
    _ = D.card * (4 * A.card ^ 4) := by rw [Finset.sum_const, smul_eq_mul]
    _ = 20 * A.card ^ 4 := by rw [hIcc]; ring

/-- **The `ℕ`-`ℤ` bridge**: filtering inside `A` and filtering inside `castA A` give the same
cardinality. Needed because the root count lives over `ℤ` while the violation sets live over `ℕ`. -/
theorem card_filter_nat_eq_card_filter (A : Finset ℕ) (q : ℤ → Prop) [DecidablePred q] :
    (A.filter (fun y : ℕ => q (y : ℤ))).card = ((castA A).filter q).card := by
  classical
  have himg : (A.filter (fun y : ℕ => q (y : ℤ))).image (fun n : ℕ => (n : ℤ))
      = (castA A).filter q := by
    ext z
    simp only [Finset.mem_image, Finset.mem_filter, castA]
    constructor
    · rintro ⟨y, ⟨hy, hq⟩, rfl⟩
      exact ⟨⟨y, hy, rfl⟩, hq⟩
    · rintro ⟨⟨y, hy, rfl⟩, hq⟩
      exact ⟨y, ⟨hy, hq⟩, rfl⟩
  rw [← himg]
  exact (Finset.card_image_of_injective _ (fun a b h => by exact_mod_cast h)).symm

/-- **The degenerate `F4` triple fibre.** When the coefficient vanishes, the affine image of the
triple lands in the degenerate sixth-moment set, whose size is at most `3|A'| = 3|A|`. -/
theorem tripleFibre_card_le_degenerate (A : Finset ℕ) (P : Polynomial ℤ) (hdeg : P.natDegree = 3)
    (T S : ℤ) (hzero : violF4Coeff P T S = 0) :
    (tripleFibre A P T S).card ≤ 3 * A.card := by
  classical
  set a := P.coeff 3 with ha_def
  set b := P.coeff 2 with hb_def
  set c := P.coeff 1 with hc_def
  set e := P.coeff 0 with he_def
  have ha : a ≠ 0 := by
    rw [ha_def]; exact coeff_three_ne_zero hdeg
  set A' : Finset ℤ := A.image (fun n : ℕ => 3 * a * (n : ℤ) + b) with hA'
  set T' : ℤ := 3 * a * T + 3 * b with hT'
  set S' : ℤ := 27 * a ^ 2 * S - (9 * a * c - 3 * b ^ 2) * T'
    - 3 * (27 * a ^ 2 * e + 2 * b ^ 3 - 9 * a * b * c) with hS'
  have hT'S' : T' ^ 3 = S' := by
    have h := three_mul_violF4Coeff P T S
    rw [← ha_def, ← hb_def, ← hc_def, ← he_def] at h
    rw [hzero, mul_zero] at h
    have h2 : T' ^ 3 - S' = 0 := by
      rw [hS']
      rw [hT']
      linarith
    linarith
  have hAcard : A'.card = A.card := by
    rw [hA']
    refine Finset.card_image_of_injective _ ?_
    intro x y hxy
    have h3a : (3 * a : ℤ) ≠ 0 := by
      intro h; exact ha (by linarith [h])
    have hsub : 3 * a * ((x : ℤ) - (y : ℤ)) = 0 := by linarith
    rcases mul_eq_zero.mp hsub with h | h
    · exact absurd h h3a
    · have h' : (x : ℤ) = (y : ℤ) := sub_eq_zero.mp h
      exact_mod_cast h'
  have hinj : ∀ u ∈ tripleFibre A P T S, ∀ u' ∈ tripleFibre A P T S,
      (fun i => 3 * a * (u i : ℤ) + b) = (fun i => 3 * a * (u' i : ℤ) + b) → u = u' := by
    intro u _ u' _ heq
    have h3a : (3 * a : ℤ) ≠ 0 := by
      intro h; exact ha (by linarith [h])
    funext i
    have hi := congrFun heq i
    have h0 : 3 * a * ((u i : ℤ) - (u' i : ℤ)) = 0 := by linarith
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd h h3a
    · have h1 : (u i : ℤ) = (u' i : ℤ) := sub_eq_zero.mp h
      exact_mod_cast h1
  have hmem : ∀ u ∈ tripleFibre A P T S,
      (fun i => 3 * a * (u i : ℤ) + b)
        ∈ (Fintype.piFinset (fun _ : Fin 3 => A')).filter
            (fun U : Fin 3 → ℤ => (U 0 + U 1 + U 2) = T'
              ∧ (U 0 ^ 3 + U 1 ^ 3 + U 2 ^ 3) = S') := by
    intro u hu
    obtain ⟨-, huT, huS⟩ := Finset.mem_filter.mp hu
    have huA : ∀ i : Fin 3, u i ∈ A :=
      fun i => Fintype.mem_piFinset.mp (Finset.mem_filter.mp hu).1 i
    have hPeval : ∀ i : Fin 3, Polynomial.eval ((u i : ℤ)) P
        = a * (u i : ℤ) ^ 3 + b * (u i : ℤ) ^ 2 + c * (u i : ℤ) + e := by
      intro i
      have hcv := cubic_eval_eq P hdeg ((u i : ℤ))
      rw [ha_def, hb_def, hc_def, he_def]
      exact hcv
    have hsumP : (∑ i : Fin 3, (a * (u i : ℤ) ^ 3 + b * (u i : ℤ) ^ 2
        + c * (u i : ℤ) + e)) = S := by
      rw [← huS]
      exact Finset.sum_congr rfl (fun i _ => (hPeval i).symm)
    have haff := triple_cubic_affine a b c e (fun i => (u i : ℤ))
    rw [hsumP] at haff
    have hUsum' : (∑ i : Fin 3, (3 * a * (u i : ℤ) + b)) = T' := by
      rw [hT', Finset.sum_add_distrib, ← Finset.mul_sum, huT]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      ring
    have hUsum : ((3 * a * (u 0 : ℤ) + b) + (3 * a * (u 1 : ℤ) + b)
        + (3 * a * (u 2 : ℤ) + b)) = T' := by
      rw [← Fin.sum_univ_three (f := fun j : Fin 3 => 3 * a * (u j : ℤ) + b)]
      exact hUsum'
    have hUcube' : (∑ i : Fin 3, (3 * a * (u i : ℤ) + b) ^ 3) = S' := by
      rw [hS', ← hUsum']
      linarith [haff]
    have hUcube : ((3 * a * (u 0 : ℤ) + b) ^ 3 + (3 * a * (u 1 : ℤ) + b) ^ 3
        + (3 * a * (u 2 : ℤ) + b) ^ 3) = S' := by
      rw [← Fin.sum_univ_three (f := fun j : Fin 3 => (3 * a * (u j : ℤ) + b) ^ 3)]
      exact hUcube'
    exact Finset.mem_filter.mpr
      ⟨Fintype.mem_piFinset.mpr (fun i => Finset.mem_image.mpr
        ⟨u i, huA i, by ring⟩), hUsum, hUcube⟩
  have hseteq : (Fintype.piFinset (fun _ : Fin 3 => A')).filter
        (fun U : Fin 3 → ℤ => (U 0 + U 1 + U 2) = T' ∧ (U 0 ^ 3 + U 1 ^ 3 + U 2 ^ 3) = S')
      = (Fintype.piFinset (fun _ : Fin 3 => A')).filter
        (fun U : Fin 3 → ℤ => (∑ i, U i) = T' ∧ (∑ i, U i ^ 3) = S') := by
    apply Finset.filter_congr
    intro U _
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
  calc (tripleFibre A P T S).card
      ≤ ((Fintype.piFinset (fun _ : Fin 3 => A')).filter
            (fun U : Fin 3 → ℤ => (U 0 + U 1 + U 2) = T'
              ∧ (U 0 ^ 3 + U 1 ^ 3 + U 2 ^ 3) = S')).card :=
        Finset.card_le_card_of_injOn _ hmem hinj
    _ = ((Fintype.piFinset (fun _ : Fin 3 => A')).filter
            (fun U : Fin 3 → ℤ => (∑ i, U i) = T'
              ∧ (∑ i, U i ^ 3) = S')).card := by rw [hseteq]
    _ ≤ 3 * A'.card := triple_sixth_moment_degenerate A' T' S' hT'S'
    _ = 3 * A.card := by rw [hAcard]

/-- The keys `(x, y₃)` whose `±2` window can contain a vanishing `F4` coefficient. -/
noncomputable def degenKeySet (A : Finset ℕ) (P : Polynomial ℤ) : Finset ((Fin 4 → ℕ) × ℕ) := by
  classical
  exact ((Fintype.piFinset (fun _ : Fin 4 => A)) ×ˢ A).filter
    (fun k : (Fin 4 → ℕ) × ℕ =>
      ∃ δ : ℤ, -2 ≤ δ ∧ δ ≤ 2 ∧
        violF4Coeff P ((∑ i, ((k.1 i : ℤ))) - (k.2 : ℤ) + δ)
          ((∑ i, Polynomial.eval ((k.1 i : ℤ)) P) - Polynomial.eval ((k.2 : ℤ)) P) = 0)

/-- **The degenerate key set** numbers at most `20 N⁴`: choose one witnessing `δ` per key and map to
the counted triples `(x, y, δ)`, which is injective on the keys. -/
theorem degenKeySet_card_le (A : Finset ℕ) (P : Polynomial ℤ) (hdeg : P.natDegree = 3) :
    (degenKeySet A P).card ≤ 20 * A.card ^ 4 := by
  classical
  set S := degenKeySet A P with hS
  set df : ((Fin 4 → ℕ) × ℕ) → ℤ := fun k =>
    if h : ∃ δ : ℤ, -2 ≤ δ ∧ δ ≤ 2 ∧
        violF4Coeff P ((∑ i, ((k.1 i : ℤ))) - (k.2 : ℤ) + δ)
          ((∑ i, Polynomial.eval ((k.1 i : ℤ)) P) - Polynomial.eval ((k.2 : ℤ)) P) = 0
    then Classical.choose h else 0 with hdf
  have hspec : ∀ k ∈ S, df k ∈ Finset.Icc (-2 : ℤ) 2 ∧
      violF4Coeff P ((∑ i, ((k.1 i : ℤ))) - (k.2 : ℤ) + df k)
        ((∑ i, Polynomial.eval ((k.1 i : ℤ)) P) - Polynomial.eval ((k.2 : ℤ)) P) = 0 := by
    intro k hk
    have hk' := hk
    rw [hS] at hk'
    obtain ⟨δ, hlo, hhi, hc⟩ := (Finset.mem_filter.mp hk').2
    have hex : ∃ δ : ℤ, -2 ≤ δ ∧ δ ≤ 2 ∧
        violF4Coeff P ((∑ i, ((k.1 i : ℤ))) - (k.2 : ℤ) + δ)
          ((∑ i, Polynomial.eval ((k.1 i : ℤ)) P) - Polynomial.eval ((k.2 : ℤ)) P) = 0 :=
      ⟨δ, hlo, hhi, hc⟩
    have hs := Classical.choose_spec hex
    rw [hdf]
    simp only [dif_pos hex]
    exact ⟨Finset.mem_Icc.mpr ⟨hs.1, hs.2.1⟩, hs.2.2⟩
  have hmem : ∀ k ∈ S, (k.1, (k.2 : ℤ)) ∈
      (Finset.Icc (-2 : ℤ) 2).biUnion (fun δ =>
        ((Fintype.piFinset (fun _ : Fin 4 => A)) ×ˢ (castA A)).filter
          (fun q : (Fin 4 → ℕ) × ℤ =>
            violF4Coeff P ((∑ i, ((q.1 i : ℤ))) - q.2 + δ)
              ((∑ i, Polynomial.eval ((q.1 i : ℤ)) P) - Polynomial.eval q.2 P) = 0)) := by
    intro k hk
    obtain ⟨hbox, hcoeff⟩ := hspec k hk
    have hk' := hk
    rw [hS] at hk'
    obtain ⟨hk1, hk2⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hk').1
    refine Finset.mem_biUnion.mpr ⟨df k, hbox, ?_⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hk1, Finset.mem_image.mpr ⟨k.2, hk2, rfl⟩⟩, hcoeff⟩
  have hinj : ∀ k ∈ S, ∀ k' ∈ S, (k.1, (k.2 : ℤ)) = (k'.1, (k'.2 : ℤ)) → k = k' := by
    intro k _ k' _ heq
    have h2 : k.1 = k'.1 := congrArg (fun z : (Fin 4 → ℕ) × ℤ => z.1) heq
    have h3 : (k.2 : ℤ) = (k'.2 : ℤ) := congrArg (fun z : (Fin 4 → ℕ) × ℤ => z.2) heq
    have h4 : k.2 = k'.2 := by exact_mod_cast h3
    exact Prod.ext h2 h4
  calc S.card
      ≤ ((Finset.Icc (-2 : ℤ) 2).biUnion (fun δ =>
          ((Fintype.piFinset (fun _ : Fin 4 => A)) ×ˢ (castA A)).filter
            (fun q : (Fin 4 → ℕ) × ℤ =>
              violF4Coeff P ((∑ i, ((q.1 i : ℤ))) - q.2 + δ)
                ((∑ i, Polynomial.eval ((q.1 i : ℤ)) P) - Polynomial.eval q.2 P) = 0))).card :=
        Finset.card_le_card_of_injOn _ hmem hinj
    _ ≤ 20 * A.card ^ 4 := degenKeys_card_le A P hdeg

/-! #### The `F4` row: the two-piece assembly

Splitting the keys by whether their `±2` window contains a vanishing coefficient gives
`violF4 ≤ 5N⁵F + 100N⁴F + 300N⁵`: on the good piece every window entry is bounded by `F`, and on
the degenerate piece the key count is at most `20N⁴` while each window entry costs at most
`F + 3N`. -/

/-- The fibre over one `F4` key `(x, y₃)`, given a uniform bound on each entry of its window. -/
theorem violF4_fibre_card_le (A : Finset ℕ) (P : Polynomial ℤ) (B : ℕ)
    (x : Fin 4 → ℕ) (y₃ : ℕ)
    (hB : ∀ T : ℤ, T ∈ Finset.Icc ((∑ i, ((x i : ℤ))) - (y₃ : ℤ) - 2)
        ((∑ i, ((x i : ℤ))) - (y₃ : ℤ) + 2) →
        (tripleFibre A P T ((∑ i, Polynomial.eval ((x i : ℤ)) P)
          - Polynomial.eval ((y₃ : ℤ)) P)).card ≤ B) :
    ((CubicSupport.D8.violF4 A P).filter
      (fun q => (q.1, q.2 (Fin.last 3)) = (x, y₃))).card ≤ 5 * B := by
  classical
  set T₀ : ℤ := (∑ i, ((x i : ℤ))) - (y₃ : ℤ) with hT0
  set S₀ : ℤ := (∑ i, Polynomial.eval ((x i : ℤ)) P) - Polynomial.eval ((y₃ : ℤ)) P with hS0
  have hkappa : ∀ q : (Fin 4 → ℕ) × (Fin 4 → ℕ), (q.1, q.2 (Fin.last 3)) = (x, y₃) →
      q.1 = x ∧ q.2 (Fin.last 3) = y₃ := by
    intro q hq
    exact ⟨congrArg Prod.fst hq, congrArg Prod.snd hq⟩
  have hmem : ∀ q ∈ (CubicSupport.D8.violF4 A P).filter
      (fun q => (q.1, q.2 (Fin.last 3)) = (x, y₃)),
      tripleOf q.2 ∈ (Finset.Icc (T₀ - 2) (T₀ + 2)).biUnion (fun tt => tripleFibre A P tt S₀) := by
    intro q hq
    obtain ⟨hqV, hqk⟩ := Finset.mem_filter.mp hq
    obtain ⟨h1, h2⟩ := hkappa q hqk
    obtain ⟨hvP, δ, hδ, hvS⟩ := violF4_fibre_structure A P hqV
    have hvS' : (∑ i : Fin 3, ((tripleOf q.2 i : ℤ)))
        = (∑ i : Fin 4, ((q.1 i : ℤ))) - ((q.2 (Fin.last 3) : ℤ)) + δ := hvS
    have hvP' : (∑ i : Fin 3, Polynomial.eval ((tripleOf q.2 i : ℤ)) P)
        = (∑ i : Fin 4, Polynomial.eval ((q.1 i : ℤ)) P)
          - Polynomial.eval ((q.2 (Fin.last 3) : ℤ)) P := hvP
    have hsum : (∑ i : Fin 3, ((tripleOf q.2 i : ℤ))) = T₀ + δ := by
      rw [hvS', h1, h2, hT0]
    have hval : (∑ i : Fin 3, Polynomial.eval ((tripleOf q.2 i : ℤ)) P) = S₀ := by
      rw [hvP', h1, h2, hS0]
    have hqA : ∀ i : Fin 3, tripleOf q.2 i ∈ A := by
      have hcol : q ∈ CubicSupport.D8.collisionSet A P := (Finset.mem_filter.mp hqV).1
      obtain ⟨hqbox, -⟩ := Finset.mem_filter.mp hcol
      intro i
      exact Fintype.mem_piFinset.mp (Finset.mem_product.mp hqbox).2 (Fin.castSucc i)
    refine Finset.mem_biUnion.mpr ⟨T₀ + δ, ?_, ?_⟩
    · rw [Finset.mem_Icc]
      constructor <;> linarith [abs_le.mp hδ]
    · exact Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr hqA, hsum, hval⟩
  have hinj : ∀ q ∈ (CubicSupport.D8.violF4 A P).filter
        (fun q => (q.1, q.2 (Fin.last 3)) = (x, y₃)),
      ∀ q' ∈ (CubicSupport.D8.violF4 A P).filter
        (fun q => (q.1, q.2 (Fin.last 3)) = (x, y₃)),
      tripleOf q.2 = tripleOf q'.2 → q = q' := by
    intro q hq q' hq' heq
    obtain ⟨-, hqk⟩ := Finset.mem_filter.mp hq
    obtain ⟨-, hq'k⟩ := Finset.mem_filter.mp hq'
    have hk1 : q.1 = q'.1 := by
      rw [show q.1 = x from (hkappa q hqk).1, show q'.1 = x from (hkappa q' hq'k).1]
    have hk2 : q.2 (Fin.last 3) = q'.2 (Fin.last 3) := by
      rw [show q.2 (Fin.last 3) = y₃ from (hkappa q hqk).2,
        show q'.2 (Fin.last 3) = y₃ from (hkappa q' hq'k).2]
    exact Prod.ext hk1 (quadruple_ext heq hk2)
  have hcard_le : ((CubicSupport.D8.violF4 A P).filter
      (fun q => (q.1, q.2 (Fin.last 3)) = (x, y₃))).card
      ≤ ((Finset.Icc (T₀ - 2) (T₀ + 2)).biUnion (fun tt => tripleFibre A P tt S₀)).card :=
    Finset.card_le_card_of_injOn (fun q => tripleOf q.2) hmem hinj
  have hunion : ((Finset.Icc (T₀ - 2) (T₀ + 2)).biUnion
      (fun tt => tripleFibre A P tt S₀)).card
      ≤ ∑ tt ∈ Finset.Icc (T₀ - 2) (T₀ + 2), (tripleFibre A P tt S₀).card :=
    Finset.card_biUnion_le
  have hIcc : (Finset.Icc (T₀ - 2) (T₀ + 2)).card = 5 := by
    rw [Int.card_Icc]; omega
  calc ((CubicSupport.D8.violF4 A P).filter
        (fun q => (q.1, q.2 (Fin.last 3)) = (x, y₃))).card
      ≤ ((Finset.Icc (T₀ - 2) (T₀ + 2)).biUnion (fun tt => tripleFibre A P tt S₀)).card := hcard_le
    _ ≤ ∑ tt ∈ Finset.Icc (T₀ - 2) (T₀ + 2), (tripleFibre A P tt S₀).card := hunion
    _ ≤ ∑ tt ∈ Finset.Icc (T₀ - 2) (T₀ + 2), B :=
        Finset.sum_le_sum (fun tt ht => hB tt ht)
    _ = (Finset.Icc (T₀ - 2) (T₀ + 2)).card * B := by rw [Finset.sum_const, smul_eq_mul]
    _ = 5 * B := by rw [hIcc]

/-- **The `F4` row, closed**: the violation count is `5N⁵F + 100N⁴F + 300N⁵`, where `F` bounds the
nondegenerate triple fibre. -/
theorem violF4_card_le_split (A : Finset ℕ) (P : Polynomial ℤ) (hdeg : P.natDegree = 3)
    (F : ℕ) (hF : ∀ T S : ℤ, violF4Coeff P T S ≠ 0 → (tripleFibre A P T S).card ≤ F) :
    (CubicSupport.D8.violF4 A P).card
      ≤ 20 * A.card ^ 4 * (5 * (F + 3 * A.card)) + 5 * A.card ^ 5 * F := by
  classical
  set V := CubicSupport.D8.violF4 A P with hV
  set g : (Fin 4 → ℕ) × (Fin 4 → ℕ) → (Fin 4 → ℕ) × ℕ := fun q => (q.1, q.2 (Fin.last 3)) with hg
  set Vbad := V.filter (fun q => g q ∈ degenKeySet A P) with hVbad
  set Vgood := V.filter (fun q => g q ∉ degenKeySet A P) with hVgood
  have hcover : V ⊆ Vbad ∪ Vgood := by
    intro q hq
    by_cases h : g q ∈ degenKeySet A P
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq, h⟩)
  have himageg : ∀ (W : Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ))), W ⊆ V →
      (W.image g).card ≤ A.card ^ 4 * A.card := by
    intro W hWV
    have hsub : W.image g ⊆ CubicSupport.D8.boxN A ×ˢ A := by
      intro k hk
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hk
      have hcol : q ∈ CubicSupport.D8.collisionSet A P :=
        (Finset.mem_filter.mp (hWV hq)).1
      obtain ⟨hqbox, -⟩ := Finset.mem_filter.mp hcol
      obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hqbox
      exact Finset.mem_product.mpr ⟨hq1, Fintype.mem_piFinset.mp hq2 (Fin.last 3)⟩
    calc (W.image g).card ≤ (CubicSupport.D8.boxN A ×ˢ A).card := Finset.card_le_card hsub
      _ = A.card ^ 4 * A.card := by rw [Finset.card_product, boxN_card']
  have hsum_eq : ∀ (W : Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ))), W ⊆ V →
      W.card = ∑ k ∈ W.image g, (W.filter (fun q => g q = k)).card := by
    intro W _
    exact Finset.card_eq_sum_card_fiberwise (fun q hq => Finset.mem_image_of_mem _ hq)
  -- the good piece
  have hgood : Vgood.card ≤ 5 * A.card ^ 5 * F := by
    have hfib : ∀ k ∈ Vgood.image g, (Vgood.filter (fun q => g q = k)).card ≤ 5 * F := by
      intro k hk
      obtain ⟨q₀, hq₀, rfl⟩ := Finset.mem_image.mp hk
      have hknot : (q₀.1, q₀.2 (Fin.last 3)) ∉ degenKeySet A P :=
        (Finset.mem_filter.mp hq₀).2
      have hB : ∀ T : ℤ, T ∈ Finset.Icc ((∑ i, ((q₀.1 i : ℤ))) - ((q₀.2 (Fin.last 3) : ℤ)) - 2)
          ((∑ i, ((q₀.1 i : ℤ))) - ((q₀.2 (Fin.last 3) : ℤ)) + 2) →
          (tripleFibre A P T ((∑ i, Polynomial.eval ((q₀.1 i : ℤ)) P)
            - Polynomial.eval ((q₀.2 (Fin.last 3) : ℤ)) P)).card ≤ F := by
        intro T hT
        refine hF T _ ?_
        intro hzero
        apply hknot
        unfold degenKeySet
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
        · have hcol : q₀ ∈ CubicSupport.D8.collisionSet A P :=
            (Finset.mem_filter.mp (Finset.mem_filter.mp hq₀).1).1
          exact (Finset.mem_product.mp (Finset.mem_filter.mp hcol).1).1
        · have hcol : q₀ ∈ CubicSupport.D8.collisionSet A P :=
            (Finset.mem_filter.mp (Finset.mem_filter.mp hq₀).1).1
          exact Fintype.mem_piFinset.mp (Finset.mem_product.mp (Finset.mem_filter.mp hcol).1).2
            (Fin.last 3)
        · refine ⟨T - ((∑ i, ((q₀.1 i : ℤ))) - ((q₀.2 (Fin.last 3) : ℤ))), ?_, ?_, ?_⟩
          · have := (Finset.mem_Icc.mp hT).1; linarith
          · have := (Finset.mem_Icc.mp hT).2; linarith
          · have hT' : ((∑ i, ((q₀.1 i : ℤ))) - ((q₀.2 (Fin.last 3) : ℤ)))
                + (T - ((∑ i, ((q₀.1 i : ℤ))) - ((q₀.2 (Fin.last 3) : ℤ)))) = T := by ring
            rw [hT']
            exact hzero
      calc (Vgood.filter (fun q => g q = (q₀.1, q₀.2 (Fin.last 3)))).card
          ≤ (V.filter (fun q => (q.1, q.2 (Fin.last 3)) = (q₀.1, q₀.2 (Fin.last 3)))).card :=
            Finset.card_le_card (by
              intro q hq
              obtain ⟨hqW, hqk⟩ := Finset.mem_filter.mp hq
              exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hqW).1, by simpa [hg] using hqk⟩)
        _ ≤ 5 * F := violF4_fibre_card_le A P F q₀.1 (q₀.2 (Fin.last 3)) hB
    calc Vgood.card = ∑ k ∈ Vgood.image g, (Vgood.filter (fun q => g q = k)).card :=
          hsum_eq Vgood (Finset.filter_subset _ _)
      _ ≤ ∑ _k ∈ Vgood.image g, 5 * F := Finset.sum_le_sum hfib
      _ = (Vgood.image g).card * (5 * F) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (A.card ^ 4 * A.card) * (5 * F) :=
          Nat.mul_le_mul_right _ (himageg Vgood (Finset.filter_subset _ _))
      _ = 5 * A.card ^ 5 * F := by ring
  -- the degenerate piece
  have hbad : Vbad.card ≤ 20 * A.card ^ 4 * (5 * (F + 3 * A.card)) := by
    have hfib : ∀ k ∈ Vbad.image g, (Vbad.filter (fun q => g q = k)).card ≤ 5 * (F + 3 * A.card) := by
      intro k hk
      obtain ⟨q₀, hq₀, rfl⟩ := Finset.mem_image.mp hk
      have hB : ∀ T : ℤ, T ∈ Finset.Icc ((∑ i, ((q₀.1 i : ℤ))) - ((q₀.2 (Fin.last 3) : ℤ)) - 2)
          ((∑ i, ((q₀.1 i : ℤ))) - ((q₀.2 (Fin.last 3) : ℤ)) + 2) →
          (tripleFibre A P T ((∑ i, Polynomial.eval ((q₀.1 i : ℤ)) P)
            - Polynomial.eval ((q₀.2 (Fin.last 3) : ℤ)) P)).card ≤ F + 3 * A.card := by
        intro T hT
        by_cases hz : violF4Coeff P T ((∑ i, Polynomial.eval ((q₀.1 i : ℤ)) P)
            - Polynomial.eval ((q₀.2 (Fin.last 3) : ℤ)) P) = 0
        · have hdeg := tripleFibre_card_le_degenerate A P hdeg T _ hz
          omega
        · have hle := hF T _ hz
          omega
      calc (Vbad.filter (fun q => g q = (q₀.1, q₀.2 (Fin.last 3)))).card
          ≤ (V.filter (fun q => (q.1, q.2 (Fin.last 3)) = (q₀.1, q₀.2 (Fin.last 3)))).card :=
            Finset.card_le_card (by
              intro q hq
              obtain ⟨hqW, hqk⟩ := Finset.mem_filter.mp hq
              exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hqW).1, by simpa [hg] using hqk⟩)
        _ ≤ 5 * (F + 3 * A.card) := violF4_fibre_card_le A P _ q₀.1 (q₀.2 (Fin.last 3)) hB
    have hsub : Vbad.image g ⊆ degenKeySet A P := by
      intro k hk
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hk
      exact (Finset.mem_filter.mp hq).2
    calc Vbad.card = ∑ k ∈ Vbad.image g, (Vbad.filter (fun q => g q = k)).card :=
          hsum_eq Vbad (Finset.filter_subset _ _)
      _ ≤ ∑ _k ∈ Vbad.image g, 5 * (F + 3 * A.card) := Finset.sum_le_sum hfib
      _ = (Vbad.image g).card * (5 * (F + 3 * A.card)) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (20 * A.card ^ 4) * (5 * (F + 3 * A.card)) :=
          Nat.mul_le_mul_right _ (le_trans (Finset.card_le_card hsub) (degenKeySet_card_le A P hdeg))
  calc V.card ≤ (Vbad ∪ Vgood).card := Finset.card_le_card hcover
    _ ≤ Vbad.card + Vgood.card := Finset.card_union_le _ _
    _ ≤ 20 * A.card ^ 4 * (5 * (F + 3 * A.card)) + 5 * A.card ^ 5 * F :=
        Nat.add_le_add hbad hgood

/-! #### The `F4` row: the product form of the coefficient

For a triple `u` of the fibre, `violF4Coeff` is literally the product of the three pairwise sums of
`U i = 3a u i + b`. This gives the size constant directly from `|U i| ≤ 3|a|M + |b|`, without
expanding the coefficient polynomial. -/

/-- **The product form**: on a fibre element, the coefficient is the product of the pairwise sums. -/
theorem violF4Coeff_eq_prod (A : Finset ℕ) (P : Polynomial ℤ) (hdeg : P.natDegree = 3)
    (T S : ℤ) {u : Fin 3 → ℕ} (hu : u ∈ tripleFibre A P T S) :
    violF4Coeff P T S
      = ((3 * P.coeff 3 * (u 0 : ℤ) + P.coeff 2) + (3 * P.coeff 3 * (u 1 : ℤ) + P.coeff 2))
        * ((3 * P.coeff 3 * (u 0 : ℤ) + P.coeff 2) + (3 * P.coeff 3 * (u 2 : ℤ) + P.coeff 2))
        * ((3 * P.coeff 3 * (u 1 : ℤ) + P.coeff 2) + (3 * P.coeff 3 * (u 2 : ℤ) + P.coeff 2)) := by
  classical
  obtain ⟨-, huT, huS⟩ := Finset.mem_filter.mp hu
  have hPeval : ∀ i : Fin 3, Polynomial.eval ((u i : ℤ)) P
      = P.coeff 3 * (u i : ℤ) ^ 3 + P.coeff 2 * (u i : ℤ) ^ 2
        + P.coeff 1 * (u i : ℤ) + P.coeff 0 :=
    fun i => cubic_eval_eq P hdeg _
  have hsumP : (∑ i : Fin 3, (P.coeff 3 * (u i : ℤ) ^ 3 + P.coeff 2 * (u i : ℤ) ^ 2
      + P.coeff 1 * (u i : ℤ) + P.coeff 0)) = S := by
    rw [← huS]
    exact Finset.sum_congr rfl (fun i _ => (hPeval i).symm)
  have haff := triple_cubic_affine (P.coeff 3) (P.coeff 2) (P.coeff 1) (P.coeff 0)
    (fun i => (u i : ℤ))
  rw [hsumP] at haff
  have hUsum : (∑ i : Fin 3, (3 * P.coeff 3 * (u i : ℤ) + P.coeff 2))
      = 3 * P.coeff 3 * T + 3 * P.coeff 2 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, huT]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    ring
  have hU3 : (3 * P.coeff 3 * (u 0 : ℤ) + P.coeff 2) + (3 * P.coeff 3 * (u 1 : ℤ) + P.coeff 2)
      + (3 * P.coeff 3 * (u 2 : ℤ) + P.coeff 2) = 3 * P.coeff 3 * T + 3 * P.coeff 2 := by
    rw [← Fin.sum_univ_three (f := fun j : Fin 3 => 3 * P.coeff 3 * (u j : ℤ) + P.coeff 2)]
    exact hUsum
  have hUc3 : (3 * P.coeff 3 * (u 0 : ℤ) + P.coeff 2) ^ 3
        + (3 * P.coeff 3 * (u 1 : ℤ) + P.coeff 2) ^ 3
        + (3 * P.coeff 3 * (u 2 : ℤ) + P.coeff 2) ^ 3
      = 27 * (P.coeff 3) ^ 2 * S
        - (9 * P.coeff 3 * P.coeff 1 - 3 * (P.coeff 2) ^ 2) * (3 * P.coeff 3 * T + 3 * P.coeff 2)
        - 3 * (27 * (P.coeff 3) ^ 2 * P.coeff 0 + 2 * (P.coeff 2) ^ 3
          - 9 * P.coeff 3 * P.coeff 2 * P.coeff 1) := by
    rw [← Fin.sum_univ_three (f := fun j : Fin 3 => (3 * P.coeff 3 * (u j : ℤ) + P.coeff 2) ^ 3)]
    rw [← hUsum]
    linarith [haff]
  have h1 := three_mul_violF4Coeff P T S
  have h2 := triple_pairwise_product (3 * P.coeff 3 * (u 0 : ℤ) + P.coeff 2)
    (3 * P.coeff 3 * (u 1 : ℤ) + P.coeff 2) (3 * P.coeff 3 * (u 2 : ℤ) + P.coeff 2)
  rw [hU3, hUc3] at h2
  exact mul_left_cancel₀ (by norm_num : (3 : ℤ) ≠ 0) (h1.trans h2.symm)

/-- **The size bound**: on a triple of `A ⊆ [1,M]`, the coefficient is at most `(2·(3|a|M + |b|))³`.
The constant has no nested expansion, which is what made the direct route time out. -/
theorem violF4Coeff_abs_le_prod (A : Finset ℕ) (P : Polynomial ℤ) (hdeg : P.natDegree = 3)
    {M : ℕ} (hM : 1 ≤ M) (hA : A ⊆ Finset.Icc 1 M)
    (T S : ℤ) {u : Fin 3 → ℕ} (hu : u ∈ tripleFibre A P T S) :
    |violF4Coeff P T S| ≤ (2 * (3 * |P.coeff 3| * (M : ℤ) + |P.coeff 2|)) ^ 3 := by
  classical
  rw [violF4Coeff_eq_prod A P hdeg T S hu]
  have huA : ∀ i : Fin 3, u i ∈ A :=
    fun i => Fintype.mem_piFinset.mp (Finset.mem_filter.mp hu).1 i
  have hb : ∀ i : Fin 3, |3 * P.coeff 3 * (u i : ℤ) + P.coeff 2|
      ≤ 3 * |P.coeff 3| * (M : ℤ) + |P.coeff 2| := by
    intro i
    have hi := hA (huA i)
    have hi2 : (u i : ℤ) ≤ (M : ℤ) := by
      have := (Finset.mem_Icc.mp hi).2
      exact_mod_cast this
    have h0 : (0 : ℤ) ≤ (u i : ℤ) := by
      have := (Finset.mem_Icc.mp hi).1
      have := Nat.one_le_iff_ne_zero.mp this
      positivity
    have habs : |(u i : ℤ)| ≤ (M : ℤ) := abs_le.mpr ⟨by linarith, hi2⟩
    have htri : |3 * P.coeff 3 * (u i : ℤ) + P.coeff 2|
        ≤ |3 * P.coeff 3 * (u i : ℤ)| + |P.coeff 2| := by
      refine abs_le.mpr ⟨?_, ?_⟩
      · have a := neg_abs_le (3 * P.coeff 3 * (u i : ℤ))
        have b := neg_abs_le (P.coeff 2)
        linarith
      · have a := le_abs_self (3 * P.coeff 3 * (u i : ℤ))
        have b := le_abs_self (P.coeff 2)
        linarith
    calc |3 * P.coeff 3 * (u i : ℤ) + P.coeff 2|
        ≤ |3 * P.coeff 3 * (u i : ℤ)| + |P.coeff 2| := htri
      _ = 3 * |P.coeff 3| * |(u i : ℤ)| + |P.coeff 2| := by
          rw [abs_mul, abs_mul]; norm_num
      _ ≤ 3 * |P.coeff 3| * (M : ℤ) + |P.coeff 2| := by
          nlinarith [abs_nonneg (P.coeff 3), habs]
  have hfac : ∀ i j : Fin 3,
      |(3 * P.coeff 3 * (u i : ℤ) + P.coeff 2) + (3 * P.coeff 3 * (u j : ℤ) + P.coeff 2)|
        ≤ 2 * (3 * |P.coeff 3| * (M : ℤ) + |P.coeff 2|) := by
    intro i j
    have hi := hb i
    have hj := hb j
    refine abs_le.mpr ⟨?_, ?_⟩
    · have a := neg_abs_le (3 * P.coeff 3 * (u i : ℤ) + P.coeff 2)
      have b := neg_abs_le (3 * P.coeff 3 * (u j : ℤ) + P.coeff 2)
      linarith
    · have a := le_abs_self (3 * P.coeff 3 * (u i : ℤ) + P.coeff 2)
      have b := le_abs_self (3 * P.coeff 3 * (u j : ℤ) + P.coeff 2)
      linarith
  set D := 3 * |P.coeff 3| * (M : ℤ) + |P.coeff 2| with hD
  have hD0 : (0 : ℤ) ≤ D := by
    rw [hD]
    have ha' := abs_nonneg (P.coeff 3)
    have hb' := abs_nonneg (P.coeff 2)
    nlinarith [Int.natCast_nonneg M]
  have hd : (0 : ℤ) ≤ 2 * D := by linarith
  rw [abs_mul, abs_mul]
  have hA01 := hfac 0 1
  have hA02 := hfac 0 2
  have hA12 := hfac 1 2
  have hs1 : |(3 * P.coeff 3 * (u 0 : ℤ) + P.coeff 2) + (3 * P.coeff 3 * (u 1 : ℤ) + P.coeff 2)|
      * |(3 * P.coeff 3 * (u 0 : ℤ) + P.coeff 2) + (3 * P.coeff 3 * (u 2 : ℤ) + P.coeff 2)|
      ≤ (2 * D) * (2 * D) := mul_le_mul hA01 hA02 (abs_nonneg _) hd
  have hs2 : |(3 * P.coeff 3 * (u 0 : ℤ) + P.coeff 2) + (3 * P.coeff 3 * (u 1 : ℤ) + P.coeff 2)|
      * |(3 * P.coeff 3 * (u 0 : ℤ) + P.coeff 2) + (3 * P.coeff 3 * (u 2 : ℤ) + P.coeff 2)|
      * |(3 * P.coeff 3 * (u 1 : ℤ) + P.coeff 2) + (3 * P.coeff 3 * (u 2 : ℤ) + P.coeff 2)|
      ≤ ((2 * D) * (2 * D)) * (2 * D) :=
    mul_le_mul hs1 hA12 (abs_nonneg _) (by positivity)
  calc |(3 * P.coeff 3 * (u 0 : ℤ) + P.coeff 2) + (3 * P.coeff 3 * (u 1 : ℤ) + P.coeff 2)|
        * |(3 * P.coeff 3 * (u 0 : ℤ) + P.coeff 2) + (3 * P.coeff 3 * (u 2 : ℤ) + P.coeff 2)|
        * |(3 * P.coeff 3 * (u 1 : ℤ) + P.coeff 2) + (3 * P.coeff 3 * (u 2 : ℤ) + P.coeff 2)|
      ≤ ((2 * D) * (2 * D)) * (2 * D) := hs2
    _ = (2 * (3 * |P.coeff 3| * (M : ℤ) + |P.coeff 2|)) ^ 3 := by rw [← hD]; ring

/-- **The `F4` row is `N5Bound`.** The degenerate branch is handled by `violF4_card_le_split`; the
nondegenerate fibre is `(2τ(|C|))³` with `|C| ≤ (2(3|a|M+|b|))³`, and `τ(n) ≪ n^δ` absorbs it. -/
theorem violF4_N5Bound (P : Polynomial ℤ) (hdeg : P.natDegree = 3) :
    CubicSupport.D8.N5Bound (fun A => CubicSupport.D8.violF4 A P) := by
  intro ε hε
  obtain ⟨Cτ, hCτpos, hCτ⟩ := tau_le_rpow (ε / 9) (by positivity)
  set a3 := P.coeff 3 with ha3
  set b2 := P.coeff 2 with hb2
  set K : ℤ := 2 * (3 * |a3| + |b2|) with hK
  have hK0 : (0 : ℤ) ≤ K := by
    rw [hK]
    have h1 := abs_nonneg a3
    have h2 := abs_nonneg b2
    nlinarith
  have hK0R : (0 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK0
  set C1 : ℝ := 8 * Cτ ^ 3 * (K : ℝ) ^ ε with hC1
  have hC1nn : (0 : ℝ) ≤ C1 := by
    rw [hC1]
    positivity
  refine ⟨105 * C1 + 405, by positivity, ?_⟩
  intro M hM A hA
  have hM1 : 1 ≤ M := by omega
  have hMR : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
  have hMr : (0 : ℝ) ≤ (M : ℝ) := by positivity
  set F : ℕ := Nat.ceil (C1 * (M : ℝ) ^ ε) with hF
  have hFnn : (0 : ℝ) ≤ C1 * (M : ℝ) ^ ε := by positivity
  have hFR : (F : ℝ) ≤ C1 * (M : ℝ) ^ ε + 1 := by
    have h := Nat.ceil_lt_add_one hFnn
    rw [hF]
    linarith
  have hFge : C1 * (M : ℝ) ^ ε ≤ (F : ℝ) := by
    rw [hF]
    exact Nat.le_ceil _
  -- the per-fibre bound feeding the split
  have hFb : ∀ T S : ℤ, violF4Coeff P T S ≠ 0 → (tripleFibre A P T S).card ≤ F := by
    intro T S hC
    by_cases hemp : (tripleFibre A P T S).Nonempty
    · obtain ⟨u, hu⟩ := hemp
      set Cc : ℤ := violF4Coeff P T S with hCc
      have hCne : Cc ≠ 0 := by rw [hCc]; exact hC
      have hcard : (tripleFibre A P T S).card ≤ (2 * Cc.natAbs.divisors.card) ^ 3 := by
        have h := tripleFibre_card_le_coeff A P hdeg T S hC
        rw [← hCc] at h
        exact h
      have hCabs : |Cc| ≤ (2 * (3 * |a3| * (M : ℤ) + |b2|)) ^ 3 := by
        have h := violF4Coeff_abs_le_prod A P hdeg hM1 hA T S hu
        rw [← hCc] at h
        exact h
      have hKM : (2 * (3 * |a3| * (M : ℤ) + |b2|)) ^ 3 ≤ (K * (M : ℤ)) ^ 3 := by
        have hle : 2 * (3 * |a3| * (M : ℤ) + |b2|) ≤ K * (M : ℤ) := by
          rw [hK]
          have h1 := abs_nonneg a3
          have h2 := abs_nonneg b2
          have hMZ : (1 : ℤ) ≤ (M : ℤ) := by exact_mod_cast hM1
          nlinarith
        have h0 : (0 : ℤ) ≤ 2 * (3 * |a3| * (M : ℤ) + |b2|) := by
          have h1 := abs_nonneg a3
          have h2 := abs_nonneg b2
          have hMZ : (0 : ℤ) ≤ (M : ℤ) := by positivity
          nlinarith
        exact pow_le_pow_left₀ h0 hle 3
      have h2 : |Cc| ≤ (K * (M : ℤ)) ^ 3 := le_trans hCabs hKM
      have hC3 : ((Cc.natAbs : ℕ) : ℝ) ≤ ((K : ℝ) * (M : ℝ)) ^ 3 := by
        have ha : ((Cc.natAbs : ℕ) : ℝ) = (((Cc.natAbs : ℕ) : ℤ) : ℝ) := by push_cast; norm_num
        have hb : (((Cc.natAbs : ℕ) : ℤ) : ℝ) = ((|Cc| : ℤ) : ℝ) := by
          rw [Int.natCast_natAbs]
        have hc : ((|Cc| : ℤ) : ℝ) ≤ (((K * (M : ℤ)) ^ 3 : ℤ) : ℝ) := by exact_mod_cast h2
        have hd : (((K * (M : ℤ)) ^ 3 : ℤ) : ℝ) = ((K : ℝ) * (M : ℝ)) ^ 3 := by
          push_cast; ring
        calc ((Cc.natAbs : ℕ) : ℝ) = (((Cc.natAbs : ℕ) : ℤ) : ℝ) := ha
          _ = ((|Cc| : ℤ) : ℝ) := hb
          _ ≤ (((K * (M : ℤ)) ^ 3 : ℤ) : ℝ) := hc
          _ = ((K : ℝ) * (M : ℝ)) ^ 3 := hd
      have hCpos : (0 : ℝ) < ((Cc.natAbs : ℕ) : ℝ) := by
        have h1 : 0 < Cc.natAbs := by
          rw [Int.natAbs_pos]
          exact hCne
        exact_mod_cast h1
      have hx0 : (0 : ℝ) ≤ (K : ℝ) * (M : ℝ) := by positivity
      have htau := hCτ Cc.natAbs (by omega : 1 ≤ Cc.natAbs)
      have hstep1 : ((Cc.natAbs : ℕ) : ℝ) ^ (ε / 9) ≤ ((K : ℝ) * (M : ℝ)) ^ (ε / 3) := by
        have h1 : ((Cc.natAbs : ℕ) : ℝ) ^ (ε / 9) ≤ ((((K : ℝ) * (M : ℝ)) ^ 3)) ^ (ε / 9) :=
          Real.rpow_le_rpow (le_of_lt hCpos) hC3 (by positivity)
        have h2 : ((((K : ℝ) * (M : ℝ)) ^ 3)) ^ (ε / 9) = ((K : ℝ) * (M : ℝ)) ^ (ε / 3) := by
          rw [← Real.rpow_natCast ((K : ℝ) * (M : ℝ)) 3, ← Real.rpow_mul hx0]
          congr 1
          ring
        linarith [h1, h2.le, h2.ge]
      have hcube : (2 * ((Cc.natAbs.divisors.card : ℕ) : ℝ)) ^ 3 ≤ C1 * (M : ℝ) ^ ε := by
        have h1 : ((Cc.natAbs.divisors.card : ℕ) : ℝ)
            ≤ Cτ * ((K : ℝ) * (M : ℝ)) ^ (ε / 3) := by
          calc ((Cc.natAbs.divisors.card : ℕ) : ℝ)
              ≤ Cτ * ((Cc.natAbs : ℕ) : ℝ) ^ (ε / 9) := htau
            _ ≤ Cτ * ((K : ℝ) * (M : ℝ)) ^ (ε / 3) :=
                mul_le_mul_of_nonneg_left hstep1 hCτpos.le
        have h3 : (((K : ℝ) * (M : ℝ)) ^ (ε / 3)) ^ 3 = ((K : ℝ) * (M : ℝ)) ^ ε := by
          have hcast3 : (((K : ℝ) * (M : ℝ)) ^ (ε / 3)) ^ 3
              = (((K : ℝ) * (M : ℝ)) ^ (ε / 3)) ^ (3 : ℝ) := (Real.rpow_natCast _ 3).symm
          rw [hcast3, ← Real.rpow_mul hx0]
          congr 1
          ring
        have h4 : ((K : ℝ) * (M : ℝ)) ^ ε = (K : ℝ) ^ ε * (M : ℝ) ^ ε := Real.mul_rpow hK0R hMr
        have h2 : (2 * (Cτ * ((K : ℝ) * (M : ℝ)) ^ (ε / 3))) ^ 3 = C1 * (M : ℝ) ^ ε := by
          rw [hC1]
          calc (2 * (Cτ * ((K : ℝ) * (M : ℝ)) ^ (ε / 3))) ^ 3
              = 8 * Cτ ^ 3 * (((K : ℝ) * (M : ℝ)) ^ (ε / 3)) ^ 3 := by ring
            _ = 8 * Cτ ^ 3 * ((K : ℝ) * (M : ℝ)) ^ ε := by rw [h3]
            _ = 8 * Cτ ^ 3 * ((K : ℝ) ^ ε * (M : ℝ) ^ ε) := by rw [h4]
            _ = 8 * Cτ ^ 3 * (K : ℝ) ^ ε * (M : ℝ) ^ ε := by ring
        have h2a : (0 : ℝ) ≤ 2 * ((Cc.natAbs.divisors.card : ℕ) : ℝ) := by positivity
        have h2b : (0 : ℝ) ≤ 2 * (Cτ * ((K : ℝ) * (M : ℝ)) ^ (ε / 3)) := by positivity
        have hle2 : 2 * ((Cc.natAbs.divisors.card : ℕ) : ℝ)
            ≤ 2 * (Cτ * ((K : ℝ) * (M : ℝ)) ^ (ε / 3)) := by linarith [h1]
        rw [← h2]
        exact pow_le_pow_left₀ h2a hle2 3
      have hc3 : ((tripleFibre A P T S).card : ℝ) ≤ (F : ℝ) := by
        have h1 : ((tripleFibre A P T S).card : ℝ)
            ≤ (((2 * Cc.natAbs.divisors.card) ^ 3 : ℕ) : ℝ) := by exact_mod_cast hcard
        have h2 : (((2 * Cc.natAbs.divisors.card) ^ 3 : ℕ) : ℝ)
            = (2 * ((Cc.natAbs.divisors.card : ℕ) : ℝ)) ^ 3 := by push_cast; ring
        linarith [h1, h2.le, h2.ge, hcube, hFge]
      exact_mod_cast hc3
    · rw [Finset.not_nonempty_iff_eq_empty.mp hemp]
      exact Nat.zero_le _
  have hsplit := violF4_card_le_split A P hdeg F hFb
  by_cases hN : A.card = 0
  · have h0 : 20 * A.card ^ 4 * (5 * (F + 3 * A.card)) + 5 * A.card ^ 5 * F = 0 := by
      rw [hN]; ring
    have hz : ((CubicSupport.D8.violF4 A P).card : ℝ) ≤ 0 := by
      have h1 := hsplit
      rw [h0] at h1
      exact_mod_cast h1
    have hr : (105 * C1 + 405) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5 = 0 := by
      rw [hN]; ring
    linarith
  · have hN1 : 1 ≤ A.card := Nat.one_le_iff_ne_zero.mpr hN
    have hNr : (1 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hN1
    have hNnn : (0 : ℝ) ≤ (A.card : ℝ) := by positivity
    have hpow1 : (1 : ℝ) ≤ (M : ℝ) ^ ε := Real.one_le_rpow hMR hε.le
    have hN45 : (A.card : ℝ) ^ 4 ≤ (A.card : ℝ) ^ 5 := by
      calc (A.card : ℝ) ^ 4 = (A.card : ℝ) ^ 4 * 1 := by ring
        _ ≤ (A.card : ℝ) ^ 4 * (A.card : ℝ) := by nlinarith [pow_nonneg hNnn 4]
        _ = (A.card : ℝ) ^ 5 := by ring
    have hcast : ((CubicSupport.D8.violF4 A P).card : ℝ)
        ≤ ((20 * A.card ^ 4 * (5 * (F + 3 * A.card)) + 5 * A.card ^ 5 * F : ℕ) : ℝ) := by
      exact_mod_cast hsplit
    have hexp : ((20 * A.card ^ 4 * (5 * (F + 3 * A.card)) + 5 * A.card ^ 5 * F : ℕ) : ℝ)
        = 100 * (A.card : ℝ) ^ 4 * (F : ℝ) + 300 * (A.card : ℝ) ^ 5
          + 5 * (A.card : ℝ) ^ 5 * (F : ℝ) := by
      push_cast
      ring
    rw [hexp] at hcast
    have hFn : (0 : ℝ) ≤ (F : ℝ) := by positivity
    have h5n : (0 : ℝ) ≤ (A.card : ℝ) ^ 5 := pow_nonneg hNnn 5
    have t1 : 100 * (A.card : ℝ) ^ 4 * (F : ℝ) ≤ 100 * (A.card : ℝ) ^ 5 * (F : ℝ) := by
      have h : 100 * (A.card : ℝ) ^ 4 ≤ 100 * (A.card : ℝ) ^ 5 := by nlinarith [hN45]
      exact mul_le_mul_of_nonneg_right h hFn
    have t2 : 100 * (A.card : ℝ) ^ 5 * (F : ℝ)
        ≤ 100 * (A.card : ℝ) ^ 5 * (C1 * (M : ℝ) ^ ε + 1) :=
      mul_le_mul_of_nonneg_left hFR (by positivity)
    have t3 : 5 * (A.card : ℝ) ^ 5 * (F : ℝ)
        ≤ 5 * (A.card : ℝ) ^ 5 * (C1 * (M : ℝ) ^ ε + 1) :=
      mul_le_mul_of_nonneg_left hFR (by positivity)
    have heq : 100 * (A.card : ℝ) ^ 5 * (C1 * (M : ℝ) ^ ε + 1)
        + 300 * (A.card : ℝ) ^ 5 + 5 * (A.card : ℝ) ^ 5 * (C1 * (M : ℝ) ^ ε + 1)
        = 105 * (A.card : ℝ) ^ 5 * (C1 * (M : ℝ) ^ ε) + 405 * (A.card : ℝ) ^ 5 := by ring
    have hmid : 100 * (A.card : ℝ) ^ 4 * (F : ℝ) + 300 * (A.card : ℝ) ^ 5
        + 5 * (A.card : ℝ) ^ 5 * (F : ℝ)
        ≤ 105 * (A.card : ℝ) ^ 5 * (C1 * (M : ℝ) ^ ε) + 405 * (A.card : ℝ) ^ 5 := by
      have s1 : 100 * (A.card : ℝ) ^ 4 * (F : ℝ) + 300 * (A.card : ℝ) ^ 5
            + 5 * (A.card : ℝ) ^ 5 * (F : ℝ)
          ≤ 100 * (A.card : ℝ) ^ 5 * (C1 * (M : ℝ) ^ ε + 1) + 300 * (A.card : ℝ) ^ 5
            + 5 * (A.card : ℝ) ^ 5 * (C1 * (M : ℝ) ^ ε + 1) := by
        linarith [t1, t2, t3]
      rw [heq] at s1
      exact s1
    have h405 : 405 * (A.card : ℝ) ^ 5 ≤ 405 * ((M : ℝ) ^ ε * (A.card : ℝ) ^ 5) := by
      have h := mul_le_mul_of_nonneg_left hpow1 h5n
      nlinarith [h]
    have hfin : 105 * (A.card : ℝ) ^ 5 * (C1 * (M : ℝ) ^ ε) + 405 * (A.card : ℝ) ^ 5
        ≤ (105 * C1 + 405) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5 := by
      have he : (105 * C1 + 405) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5
          = 105 * (A.card : ℝ) ^ 5 * (C1 * (M : ℝ) ^ ε)
            + 405 * ((M : ℝ) ^ ε * (A.card : ℝ) ^ 5) := by ring
      rw [he]
      linarith [h405]
    linarith [hcast, hmid, hfin]

/-! #### The `F5` row: the degenerate equation is cubic, hence at most three roots

For a fixed `(i, j)` the `F5` violation pins the ordinary sum `T = Σx − x_i` of the remaining
`y`-triple, while the collision condition pins its `P`-sum to `V − P(y_j)`. So the degenerate
condition `violF4Coeff P T (V − P(y)) = 0` is a *cubic equation in `y`*, and costs at most three
values of `y_j` — no separate degenerate-key count is needed (unlike the `F4` row). -/

/-- The constant part of `violF4Coeff` at `S = 0`. -/
noncomputable def f5Const (P : Polynomial ℤ) (T : ℤ) : ℤ :=
  9 * (P.coeff 3 * T + P.coeff 2) ^ 3
    + 3 * (3 * P.coeff 3 * P.coeff 1 - (P.coeff 2) ^ 2) * (P.coeff 3 * T + P.coeff 2)
    + (27 * (P.coeff 3) ^ 2 * P.coeff 0 + 2 * (P.coeff 2) ^ 3 - 9 * P.coeff 3 * P.coeff 2 * P.coeff 1)

/-- The cubic whose roots are the `y` with vanishing coefficient at fixed `(T, V)`. -/
noncomputable def f5Poly (P : Polynomial ℤ) (T V : ℤ) : Polynomial ℤ :=
  Polynomial.C (9 * (P.coeff 3) ^ 2) * P - Polynomial.C (9 * (P.coeff 3) ^ 2 * V - f5Const P T)

theorem f5Poly_eval (P : Polynomial ℤ) (T V z : ℤ) :
    (f5Poly P T V).eval z = violF4Coeff P T (V - Polynomial.eval z P) := by
  unfold f5Poly f5Const violF4Coeff
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
  ring

theorem f5Poly_natDegree_le (P : Polynomial ℤ) (hdeg : P.natDegree = 3) (T V : ℤ) :
    (f5Poly P T V).natDegree ≤ 3 := by
  have h1 : (Polynomial.C (9 * (P.coeff 3) ^ 2) * P).natDegree ≤ 3 := by
    refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
    rw [hdeg]
  have h2 : (Polynomial.C (9 * (P.coeff 3) ^ 2 * V - f5Const P T)).natDegree ≤ 3 := by
    compute_degree; norm_num
  unfold f5Poly
  exact le_trans (Polynomial.natDegree_sub_le _ _) (by rw [max_le_iff]; exact ⟨h1, h2⟩)

theorem f5Poly_ne_zero (P : Polynomial ℤ) (hdeg : P.natDegree = 3) (T V : ℤ) :
    f5Poly P T V ≠ 0 := by
  intro h
  have ha : P.coeff 3 ≠ 0 := coeff_three_ne_zero hdeg
  have h3 : (f5Poly P T V).coeff 3 = 0 := by rw [h]; simp
  unfold f5Poly at h3
  rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_C] at h3
  simp only [show (3 : ℕ) ≠ 0 by norm_num, if_false, sub_zero] at h3
  have h9 : 9 * (P.coeff 3) ^ 2 * P.coeff 3 = 0 := h3
  rcases mul_eq_zero.mp h9 with h4 | h4
  · rcases mul_eq_zero.mp h4 with h5 | h5
    · norm_num at h5
    · by_contra hc
      have hpos : 0 < (P.coeff 3) ^ 2 := by positivity
      linarith
  · exact ha h4

/-- **At most three degenerate `y`** at fixed `(T, V)`. -/
theorem f5_degenerate_card_le (A : Finset ℕ) (P : Polynomial ℤ) (hdeg : P.natDegree = 3)
    (T V : ℤ) :
    (A.filter (fun y : ℕ => violF4Coeff P T (V - Polynomial.eval ((y : ℤ)) P) = 0)).card ≤ 3 := by
  classical
  rw [card_filter_nat_eq_card_filter A
    (fun z : ℤ => violF4Coeff P T (V - Polynomial.eval z P) = 0)]
  have hset : (castA A).filter (fun z : ℤ => violF4Coeff P T (V - Polynomial.eval z P) = 0)
      = (castA A).filter (fun z : ℤ => (f5Poly P T V).eval z = 0) := by
    apply Finset.filter_congr
    intro z _
    rw [f5Poly_eval]
  rw [hset]
  exact le_trans (int_roots_card_le_natDegree _ (f5Poly_ne_zero P hdeg T V) (castA A))
    (f5Poly_natDegree_le P hdeg T V)

/-- One `F5` pattern: the `(i, j)` piece of `¬F5`. -/
noncomputable def f5Bad (A : Finset ℕ) (P : Polynomial ℤ) (i j : Fin 4) :
    Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ)) := by
  classical
  exact (CubicSupport.D8.collisionSet A P).filter (fun q =>
    (∑ k, (↑(q.1 k) : ℤ)) - (↑(q.1 i) : ℤ) = (∑ k, (↑(q.2 k) : ℤ)) - (↑(q.2 j) : ℤ))

/-- `violF5` is covered by the sixteen `(i, j)` patterns. -/
theorem violF5_subset_biUnion (A : Finset ℕ) (P : Polynomial ℤ) :
    CubicSupport.D8.violF5 A P ⊆ (Finset.univ.product Finset.univ).biUnion
      (fun p : Fin 4 × Fin 4 => f5Bad A P p.1 p.2) := by
  classical
  intro q hq
  obtain ⟨hqcol, hqnot⟩ := Finset.mem_filter.mp hq
  simp only [CubicSupport.D8.F5, not_forall, not_ne_iff] at hqnot
  obtain ⟨i, j, hij⟩ := hqnot
  exact Finset.mem_biUnion.mpr
    ⟨(i, j), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
      Finset.mem_filter.mpr ⟨hqcol, hij⟩⟩

/-- Cardinality form: sixteen patterns suffice. -/
theorem violF5_card_le_sum (A : Finset ℕ) (P : Polynomial ℤ) :
    (CubicSupport.D8.violF5 A P).card
      ≤ ∑ p ∈ Finset.univ.product Finset.univ, (f5Bad A P p.1 p.2).card :=
  le_trans (Finset.card_le_card (violF5_subset_biUnion A P)) Finset.card_biUnion_le

/-- **One `(i, j)` pattern costs `N⁴(9N + NF)`.** Over `x ∈ A⁴` the `y`-side splits by `y_j`; each
slice injects into a `tripleFibre` at `(T x, ΣPx − P(y_j))`, at most three `y_j` are degenerate
(`f5_degenerate_card_le`, costing `3N` each) and the rest cost `F`. -/
theorem f5Bad_card_le (A : Finset ℕ) (P : Polynomial ℤ) (hdeg : P.natDegree = 3)
    (F : ℕ) (hF : ∀ T S : ℤ, violF4Coeff P T S ≠ 0 → (tripleFibre A P T S).card ≤ F)
    (i j : Fin 4) :
    (f5Bad A P i j).card ≤ A.card ^ 4 * (9 * A.card + A.card * F) := by
  classical
  set Tx : (Fin 4 → ℕ) → ℤ := fun x => (∑ k, (↑(x k) : ℤ)) - (↑(x i) : ℤ) with hTx
  set S0x : (Fin 4 → ℕ) → ℤ := fun x => ∑ k, Polynomial.eval ((x k : ℤ)) P with hS0x
  have hBc : (CubicSupport.D8.boxN A).card = A.card ^ 4 := boxN_card' A
  have hmapsTo : ∀ q ∈ f5Bad A P i j, q.1 ∈ CubicSupport.D8.boxN A := by
    intro q hq
    obtain ⟨hqcol, -⟩ := Finset.mem_filter.mp hq
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hqcol).1).1
  rw [Finset.card_eq_sum_card_fiberwise hmapsTo]
  have hfib : ∀ x ∈ CubicSupport.D8.boxN A,
      ((f5Bad A P i j).filter (fun q => q.1 = x)).card ≤ 9 * A.card + A.card * F := by
    intro x hx
    set T : ℤ := Tx x with hT
    set S0 : ℤ := S0x x with hS0
    have hmapsTo2 : ∀ q ∈ (f5Bad A P i j).filter (fun q => q.1 = x), q.2 j ∈ A := by
      intro q hq
      obtain ⟨hqB, -⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqcol, -⟩ := Finset.mem_filter.mp hqB
      have hq2 : q.2 ∈ CubicSupport.D8.boxN A :=
        (Finset.mem_product.mp (Finset.mem_filter.mp hqcol).1).2
      exact Fintype.mem_piFinset.mp hq2 j
    rw [Finset.card_eq_sum_card_fiberwise hmapsTo2]
    have hslice : ∀ w ∈ A,
        (((f5Bad A P i j).filter (fun q => q.1 = x)).filter (fun q => q.2 j = w)).card
          ≤ (tripleFibre A P T (S0 - Polynomial.eval ((w : ℤ)) P)).card := by
      intro w hw
      have hmemOn : ∀ q ∈ ((f5Bad A P i j).filter (fun q => q.1 = x)).filter (fun q => q.2 j = w),
          dropAt j q.2 ∈ tripleFibre A P T (S0 - Polynomial.eval ((w : ℤ)) P) := by
        intro q hq
        obtain ⟨hqF, hqw⟩ := Finset.mem_filter.mp hq
        obtain ⟨hqB, hqx⟩ := Finset.mem_filter.mp hqF
        obtain ⟨hqcol, hqeq⟩ := Finset.mem_filter.mp hqB
        obtain ⟨hqbox, hqF0⟩ := Finset.mem_filter.mp hqcol
        have hq2 : q.2 ∈ CubicSupport.D8.boxN A := (Finset.mem_product.mp hqbox).2
        have hq2A : ∀ k : Fin 4, q.2 k ∈ A := fun k => Fintype.mem_piFinset.mp hq2 k
        have hsum : (∑ k : Fin 3, ((dropAt j q.2 k : ℕ) : ℤ)) = T := by
          have h2 : (∑ k : Fin 4, ((q.2 k : ℕ) : ℤ))
              = ((q.2 j : ℕ) : ℤ)
                + (∑ k : Fin 3, ((q.2 (Fin.succAbove j k) : ℕ) : ℤ)) :=
            Fin.sum_univ_succAbove (fun k : Fin 4 => ((q.2 k : ℕ) : ℤ)) j
          have h3 : (∑ k : Fin 4, ((q.2 k : ℕ) : ℤ)) - ((q.2 j : ℕ) : ℤ)
              = (∑ k : Fin 4, ((q.1 k : ℕ) : ℤ)) - ((q.1 i : ℕ) : ℤ) := hqeq.symm
          have e1 : (∑ k : Fin 3, ((dropAt j q.2 k : ℕ) : ℤ))
              = (∑ k : Fin 4, ((q.2 k : ℕ) : ℤ)) - ((q.2 j : ℕ) : ℤ) := by
            rw [show (∑ k : Fin 3, ((dropAt j q.2 k : ℕ) : ℤ))
                = (∑ k : Fin 3, ((q.2 (Fin.succAbove j k) : ℕ) : ℤ)) from rfl]
            rw [h2]
            ring
          rw [hT]
          show (∑ k : Fin 3, ((dropAt j q.2 k : ℕ) : ℤ))
              = (∑ k : Fin 4, ((x k : ℕ) : ℤ)) - ((x i : ℕ) : ℤ)
          rw [← hqx]
          linarith [e1, h3]
        have hval : (∑ k : Fin 3, Polynomial.eval ((dropAt j q.2 k : ℕ) : ℤ) P)
            = S0 - Polynomial.eval ((w : ℤ)) P := by
          have h2 : (∑ k : Fin 4, Polynomial.eval ((q.2 k : ℕ) : ℤ) P)
              = Polynomial.eval ((q.2 j : ℕ) : ℤ) P
                + (∑ k : Fin 3, Polynomial.eval ((q.2 (Fin.succAbove j k) : ℕ) : ℤ) P) :=
            Fin.sum_univ_succAbove (fun k : Fin 4 => Polynomial.eval ((q.2 k : ℕ) : ℤ) P) j
          have h3 : (∑ k : Fin 4, Polynomial.eval ((q.2 k : ℕ) : ℤ) P)
              = (∑ k : Fin 4, Polynomial.eval ((q.1 k : ℕ) : ℤ) P) := by
            simpa [CubicSupport.D8.F0, CubicSupport.D8.psum] using hqF0.symm
          have h5 : Polynomial.eval ((q.2 j : ℕ) : ℤ) P = Polynomial.eval ((w : ℕ) : ℤ) P := by
            rw [hqw]
          have e2 : (∑ k : Fin 3, Polynomial.eval ((dropAt j q.2 k : ℕ) : ℤ) P)
              = (∑ k : Fin 4, Polynomial.eval ((q.2 k : ℕ) : ℤ) P)
                - Polynomial.eval ((q.2 j : ℕ) : ℤ) P := by
            rw [show (∑ k : Fin 3, Polynomial.eval ((dropAt j q.2 k : ℕ) : ℤ) P)
                = (∑ k : Fin 3, Polynomial.eval ((q.2 (Fin.succAbove j k) : ℕ) : ℤ) P) from rfl]
            rw [h2]
            ring
          rw [hS0]
          show (∑ k : Fin 3, Polynomial.eval ((dropAt j q.2 k : ℕ) : ℤ) P)
              = (∑ k : Fin 4, Polynomial.eval ((x k : ℤ)) P) - Polynomial.eval ((w : ℤ)) P
          rw [← hqx]
          linarith [e2, h3, h5]
        refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun k => hq2A _), hsum, hval⟩
      have hinjOn : ∀ q ∈ ((f5Bad A P i j).filter (fun q => q.1 = x)).filter (fun q => q.2 j = w),
          ∀ q' ∈ ((f5Bad A P i j).filter (fun q => q.1 = x)).filter (fun q => q.2 j = w),
          dropAt j q.2 = dropAt j q'.2 → q = q' := by
        intro q hq q' hq' hdrop
        have hx1 : q.1 = q'.1 := by
          rw [(Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2,
            (Finset.mem_filter.mp (Finset.mem_filter.mp hq').1).2]
        have hwj : q.2 j = q'.2 j := by
          rw [(Finset.mem_filter.mp hq).2, (Finset.mem_filter.mp hq').2]
        have hrec : ∀ y : Fin 4 → ℕ, Fin.insertNth j (y j) (dropAt j y) = y := by
          intro y
          rw [Fin.insertNth_eq_iff]
          exact ⟨rfl, by funext k; rfl⟩
        have hy : q.2 = q'.2 := by
          calc q.2 = Fin.insertNth j (q.2 j) (dropAt j q.2) := (hrec q.2).symm
            _ = Fin.insertNth j (q'.2 j) (dropAt j q'.2) := by rw [hwj, hdrop]
            _ = q'.2 := hrec q'.2
        exact Prod.ext hx1 hy
      exact Finset.card_le_card_of_injOn (fun q => dropAt j q.2) hmemOn hinjOn
    set Dg : Finset ℕ := A.filter
      (fun w => violF4Coeff P T (S0 - Polynomial.eval ((w : ℤ)) P) = 0) with hDg
    have hDgc : Dg.card ≤ 3 := f5_degenerate_card_le A P hdeg T S0
    have hunion : A = Dg ∪ A.filter
        (fun w : ℕ => ¬ (violF4Coeff P T (S0 - Polynomial.eval ((w : ℤ)) P) = 0)) := by
      rw [hDg]
      ext w
      simp only [Finset.mem_union, Finset.mem_filter]
      tauto
    have hdisj : Disjoint Dg (A.filter
        (fun w : ℕ => ¬ (violF4Coeff P T (S0 - Polynomial.eval ((w : ℤ)) P) = 0))) := by
      rw [Finset.disjoint_left]
      intro w h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    calc ∑ w ∈ A, (((f5Bad A P i j).filter (fun q => q.1 = x)).filter (fun q => q.2 j = w)).card
        ≤ ∑ w ∈ A, (tripleFibre A P T (S0 - Polynomial.eval ((w : ℤ)) P)).card :=
          Finset.sum_le_sum hslice
      _ = ∑ w ∈ Dg, (tripleFibre A P T (S0 - Polynomial.eval ((w : ℤ)) P)).card
            + ∑ w ∈ A.filter
                (fun w : ℕ => ¬ (violF4Coeff P T (S0 - Polynomial.eval ((w : ℤ)) P) = 0)),
                (tripleFibre A P T (S0 - Polynomial.eval ((w : ℤ)) P)).card := by
          rw [← Finset.sum_union hdisj, ← hunion]
      _ ≤ ∑ _w ∈ Dg, (3 * A.card)
            + ∑ _w ∈ A.filter
                (fun w : ℕ => ¬ (violF4Coeff P T (S0 - Polynomial.eval ((w : ℤ)) P) = 0)), F := by
          refine add_le_add ?_ ?_
          · refine Finset.sum_le_sum (fun w hw => ?_)
            exact tripleFibre_card_le_degenerate A P hdeg T _ (Finset.mem_filter.mp hw).2
          · refine Finset.sum_le_sum (fun w hw => ?_)
            exact hF T _ (Finset.mem_filter.mp hw).2
      _ = Dg.card * (3 * A.card) + (A.filter
              (fun w : ℕ => ¬ (violF4Coeff P T (S0 - Polynomial.eval ((w : ℤ)) P) = 0))).card * F := by
          rw [Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
      _ ≤ 3 * (3 * A.card) + A.card * F := by
          have h2 : (A.filter
              (fun w : ℕ => ¬ (violF4Coeff P T (S0 - Polynomial.eval ((w : ℤ)) P) = 0))).card
              ≤ A.card := Finset.card_le_card (Finset.filter_subset _ _)
          have h3 : (3 * A.card) ≥ 0 := Nat.zero_le _
          nlinarith [hDgc, h2, h3]
      _ = 9 * A.card + A.card * F := by ring
  calc ∑ x ∈ CubicSupport.D8.boxN A,
        ((f5Bad A P i j).filter (fun q => q.1 = x)).card
      ≤ ∑ _x ∈ CubicSupport.D8.boxN A, (9 * A.card + A.card * F) := Finset.sum_le_sum hfib
    _ = (CubicSupport.D8.boxN A).card * (9 * A.card + A.card * F) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ = A.card ^ 4 * (9 * A.card + A.card * F) := by rw [hBc]

/-- **The `F5` row, assembled**: the sixteen patterns give `16·N⁴(9N + NF)`. -/
theorem violF5_card_le (A : Finset ℕ) (P : Polynomial ℤ) (hdeg : P.natDegree = 3)
    (F : ℕ) (hF : ∀ T S : ℤ, violF4Coeff P T S ≠ 0 → (tripleFibre A P T S).card ≤ F) :
    (CubicSupport.D8.violF5 A P).card
      ≤ 16 * (A.card ^ 4 * (9 * A.card + A.card * F)) := by
  refine le_trans (violF5_card_le_sum A P) ?_
  have hstep : ∀ p ∈ Finset.univ.product Finset.univ,
      (f5Bad A P p.1 p.2).card ≤ A.card ^ 4 * (9 * A.card + A.card * F) := by
    intro p _
    exact f5Bad_card_le A P hdeg F hF p.1 p.2
  calc ∑ p ∈ Finset.univ.product Finset.univ, (f5Bad A P p.1 p.2).card
      ≤ ∑ _p ∈ Finset.univ.product Finset.univ,
          (A.card ^ 4 * (9 * A.card + A.card * F)) := Finset.sum_le_sum hstep
    _ = (Finset.univ.product Finset.univ).card
          * (A.card ^ 4 * (9 * A.card + A.card * F)) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ = 16 * (A.card ^ 4 * (9 * A.card + A.card * F)) := by
        have h16 : (Finset.univ.product Finset.univ : Finset (Fin 4 × Fin 4)).card = 16 := by
          simp [Finset.card_product, Fintype.card_fin]
        rw [h16]

/-- **The `F5` row is `N5Bound`.** Same `τ` absorption as the `F4` row; since the degenerate cost is
already inside `16N⁴(9N + NF)`, no separate degenerate-key count is needed. -/
theorem violF5_N5Bound (P : Polynomial ℤ) (hdeg : P.natDegree = 3) :
    CubicSupport.D8.N5Bound (fun A => CubicSupport.D8.violF5 A P) := by
  intro ε hε
  obtain ⟨Cτ, hCτpos, hCτ⟩ := tau_le_rpow (ε / 9) (by positivity)
  set a3 := P.coeff 3 with ha3
  set b2 := P.coeff 2 with hb2
  set K : ℤ := 2 * (3 * |a3| + |b2|) with hK
  have hK0 : (0 : ℤ) ≤ K := by
    rw [hK]
    have h1 := abs_nonneg a3
    have h2 := abs_nonneg b2
    nlinarith
  have hK0R : (0 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK0
  set C1 : ℝ := 8 * Cτ ^ 3 * (K : ℝ) ^ ε with hC1
  have hC1nn : (0 : ℝ) ≤ C1 := by
    rw [hC1]
    positivity
  refine ⟨16 * C1 + 160, by positivity, ?_⟩
  intro M hM A hA
  have hM1 : 1 ≤ M := by omega
  have hMR : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
  have hMr : (0 : ℝ) ≤ (M : ℝ) := by positivity
  set F : ℕ := Nat.ceil (C1 * (M : ℝ) ^ ε) with hF
  have hFnn : (0 : ℝ) ≤ C1 * (M : ℝ) ^ ε := by positivity
  have hFR : (F : ℝ) ≤ C1 * (M : ℝ) ^ ε + 1 := by
    have h := Nat.ceil_lt_add_one hFnn
    rw [hF]
    linarith
  have hFge : C1 * (M : ℝ) ^ ε ≤ (F : ℝ) := by
    rw [hF]
    exact Nat.le_ceil _
  -- the per-fibre bound, identical to the `F4` row
  have hFb : ∀ T S : ℤ, violF4Coeff P T S ≠ 0 → (tripleFibre A P T S).card ≤ F := by
    intro T S hC
    by_cases hemp : (tripleFibre A P T S).Nonempty
    · obtain ⟨u, hu⟩ := hemp
      set Cc : ℤ := violF4Coeff P T S with hCc
      have hCne : Cc ≠ 0 := by rw [hCc]; exact hC
      have hcard : (tripleFibre A P T S).card ≤ (2 * Cc.natAbs.divisors.card) ^ 3 := by
        have h := tripleFibre_card_le_coeff A P hdeg T S hC
        rw [← hCc] at h
        exact h
      have hCabs : |Cc| ≤ (2 * (3 * |a3| * (M : ℤ) + |b2|)) ^ 3 := by
        have h := violF4Coeff_abs_le_prod A P hdeg hM1 hA T S hu
        rw [← hCc] at h
        exact h
      have hKM : (2 * (3 * |a3| * (M : ℤ) + |b2|)) ^ 3 ≤ (K * (M : ℤ)) ^ 3 := by
        have hle : 2 * (3 * |a3| * (M : ℤ) + |b2|) ≤ K * (M : ℤ) := by
          rw [hK]
          have h1 := abs_nonneg a3
          have h2 := abs_nonneg b2
          have hMZ : (1 : ℤ) ≤ (M : ℤ) := by exact_mod_cast hM1
          nlinarith
        have h0 : (0 : ℤ) ≤ 2 * (3 * |a3| * (M : ℤ) + |b2|) := by
          have h1 := abs_nonneg a3
          have h2 := abs_nonneg b2
          have hMZ : (0 : ℤ) ≤ (M : ℤ) := by positivity
          nlinarith
        exact pow_le_pow_left₀ h0 hle 3
      have h2 : |Cc| ≤ (K * (M : ℤ)) ^ 3 := le_trans hCabs hKM
      have hC3 : ((Cc.natAbs : ℕ) : ℝ) ≤ ((K : ℝ) * (M : ℝ)) ^ 3 := by
        have ha : ((Cc.natAbs : ℕ) : ℝ) = (((Cc.natAbs : ℕ) : ℤ) : ℝ) := by push_cast; norm_num
        have hb : (((Cc.natAbs : ℕ) : ℤ) : ℝ) = ((|Cc| : ℤ) : ℝ) := by
          rw [Int.natCast_natAbs]
        have hc : ((|Cc| : ℤ) : ℝ) ≤ (((K * (M : ℤ)) ^ 3 : ℤ) : ℝ) := by exact_mod_cast h2
        have hd : (((K * (M : ℤ)) ^ 3 : ℤ) : ℝ) = ((K : ℝ) * (M : ℝ)) ^ 3 := by
          push_cast; ring
        calc ((Cc.natAbs : ℕ) : ℝ) = (((Cc.natAbs : ℕ) : ℤ) : ℝ) := ha
          _ = ((|Cc| : ℤ) : ℝ) := hb
          _ ≤ (((K * (M : ℤ)) ^ 3 : ℤ) : ℝ) := hc
          _ = ((K : ℝ) * (M : ℝ)) ^ 3 := hd
      have hCpos : (0 : ℝ) < ((Cc.natAbs : ℕ) : ℝ) := by
        have h1 : 0 < Cc.natAbs := by
          rw [Int.natAbs_pos]
          exact hCne
        exact_mod_cast h1
      have hx0 : (0 : ℝ) ≤ (K : ℝ) * (M : ℝ) := by positivity
      have htau := hCτ Cc.natAbs (by omega : 1 ≤ Cc.natAbs)
      have hstep1 : ((Cc.natAbs : ℕ) : ℝ) ^ (ε / 9) ≤ ((K : ℝ) * (M : ℝ)) ^ (ε / 3) := by
        have h1 : ((Cc.natAbs : ℕ) : ℝ) ^ (ε / 9) ≤ ((((K : ℝ) * (M : ℝ)) ^ 3)) ^ (ε / 9) :=
          Real.rpow_le_rpow (le_of_lt hCpos) hC3 (by positivity)
        have h2 : ((((K : ℝ) * (M : ℝ)) ^ 3)) ^ (ε / 9) = ((K : ℝ) * (M : ℝ)) ^ (ε / 3) := by
          rw [← Real.rpow_natCast ((K : ℝ) * (M : ℝ)) 3, ← Real.rpow_mul hx0]
          congr 1
          ring
        linarith [h1, h2.le, h2.ge]
      have hcube : (2 * ((Cc.natAbs.divisors.card : ℕ) : ℝ)) ^ 3 ≤ C1 * (M : ℝ) ^ ε := by
        have h1 : ((Cc.natAbs.divisors.card : ℕ) : ℝ)
            ≤ Cτ * ((K : ℝ) * (M : ℝ)) ^ (ε / 3) := by
          calc ((Cc.natAbs.divisors.card : ℕ) : ℝ)
              ≤ Cτ * ((Cc.natAbs : ℕ) : ℝ) ^ (ε / 9) := htau
            _ ≤ Cτ * ((K : ℝ) * (M : ℝ)) ^ (ε / 3) :=
                mul_le_mul_of_nonneg_left hstep1 hCτpos.le
        have h3 : (((K : ℝ) * (M : ℝ)) ^ (ε / 3)) ^ 3 = ((K : ℝ) * (M : ℝ)) ^ ε := by
          have hcast3 : (((K : ℝ) * (M : ℝ)) ^ (ε / 3)) ^ 3
              = (((K : ℝ) * (M : ℝ)) ^ (ε / 3)) ^ (3 : ℝ) := (Real.rpow_natCast _ 3).symm
          rw [hcast3, ← Real.rpow_mul hx0]
          congr 1
          ring
        have h4 : ((K : ℝ) * (M : ℝ)) ^ ε = (K : ℝ) ^ ε * (M : ℝ) ^ ε := Real.mul_rpow hK0R hMr
        have h2 : (2 * (Cτ * ((K : ℝ) * (M : ℝ)) ^ (ε / 3))) ^ 3 = C1 * (M : ℝ) ^ ε := by
          rw [hC1]
          calc (2 * (Cτ * ((K : ℝ) * (M : ℝ)) ^ (ε / 3))) ^ 3
              = 8 * Cτ ^ 3 * (((K : ℝ) * (M : ℝ)) ^ (ε / 3)) ^ 3 := by ring
            _ = 8 * Cτ ^ 3 * ((K : ℝ) * (M : ℝ)) ^ ε := by rw [h3]
            _ = 8 * Cτ ^ 3 * ((K : ℝ) ^ ε * (M : ℝ) ^ ε) := by rw [h4]
            _ = 8 * Cτ ^ 3 * (K : ℝ) ^ ε * (M : ℝ) ^ ε := by ring
        have h2a : (0 : ℝ) ≤ 2 * ((Cc.natAbs.divisors.card : ℕ) : ℝ) := by positivity
        have hle2 : 2 * ((Cc.natAbs.divisors.card : ℕ) : ℝ)
            ≤ 2 * (Cτ * ((K : ℝ) * (M : ℝ)) ^ (ε / 3)) := by linarith [h1]
        rw [← h2]
        exact pow_le_pow_left₀ h2a hle2 3
      have hc3 : ((tripleFibre A P T S).card : ℝ) ≤ (F : ℝ) := by
        have h1 : ((tripleFibre A P T S).card : ℝ)
            ≤ (((2 * Cc.natAbs.divisors.card) ^ 3 : ℕ) : ℝ) := by exact_mod_cast hcard
        have h2 : (((2 * Cc.natAbs.divisors.card) ^ 3 : ℕ) : ℝ)
            = (2 * ((Cc.natAbs.divisors.card : ℕ) : ℝ)) ^ 3 := by push_cast; ring
        linarith [h1, h2.le, h2.ge, hcube, hFge]
      exact_mod_cast hc3
    · rw [Finset.not_nonempty_iff_eq_empty.mp hemp]
      exact Nat.zero_le _
  -- assembly
  have hsplit := violF5_card_le A P hdeg F hFb
  by_cases hN : A.card = 0
  · have hz : ((CubicSupport.D8.violF5 A P).card : ℝ) ≤ 0 := by
      have h1 := hsplit
      have h0 : 16 * (A.card ^ 4 * (9 * A.card + A.card * F)) = 0 := by rw [hN]; ring
      rw [h0] at h1
      exact_mod_cast h1
    have hr : (16 * C1 + 160) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5 = 0 := by
      rw [hN]; ring
    linarith
  · have hN1 : 1 ≤ A.card := Nat.one_le_iff_ne_zero.mpr hN
    have hNnn : (0 : ℝ) ≤ (A.card : ℝ) := by positivity
    have hpow1 : (1 : ℝ) ≤ (M : ℝ) ^ ε := Real.one_le_rpow hMR hε.le
    have hcast : ((CubicSupport.D8.violF5 A P).card : ℝ)
        ≤ ((16 * (A.card ^ 4 * (9 * A.card + A.card * F)) : ℕ) : ℝ) := by exact_mod_cast hsplit
    have hexp : ((16 * (A.card ^ 4 * (9 * A.card + A.card * F)) : ℕ) : ℝ)
        = 144 * (A.card : ℝ) ^ 5 + 16 * (A.card : ℝ) ^ 5 * (F : ℝ) := by
      push_cast
      ring
    rw [hexp] at hcast
    have hFn : (0 : ℝ) ≤ (F : ℝ) := by positivity
    have h5n : (0 : ℝ) ≤ (A.card : ℝ) ^ 5 := pow_nonneg hNnn 5
    have t3 : 16 * (A.card : ℝ) ^ 5 * (F : ℝ)
        ≤ 16 * (A.card : ℝ) ^ 5 * (C1 * (M : ℝ) ^ ε + 1) :=
      mul_le_mul_of_nonneg_left hFR (by positivity)
    have hmid : 144 * (A.card : ℝ) ^ 5 + 16 * (A.card : ℝ) ^ 5 * (F : ℝ)
        ≤ 16 * (A.card : ℝ) ^ 5 * (C1 * (M : ℝ) ^ ε) + 160 * (A.card : ℝ) ^ 5 := by
      have heq : 144 * (A.card : ℝ) ^ 5 + 16 * (A.card : ℝ) ^ 5 * (C1 * (M : ℝ) ^ ε + 1)
          = 16 * (A.card : ℝ) ^ 5 * (C1 * (M : ℝ) ^ ε) + 160 * (A.card : ℝ) ^ 5 := by ring
      rw [← heq]
      linarith [t3]
    have hfin : 16 * (A.card : ℝ) ^ 5 * (C1 * (M : ℝ) ^ ε) + 160 * (A.card : ℝ) ^ 5
        ≤ (16 * C1 + 160) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5 := by
      have he : (16 * C1 + 160) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5
          = 16 * (A.card : ℝ) ^ 5 * (C1 * (M : ℝ) ^ ε)
            + 160 * ((M : ℝ) ^ ε * (A.card : ℝ) ^ 5) := by ring
      rw [he]
      have h160 : 160 * (A.card : ℝ) ^ 5 ≤ 160 * ((M : ℝ) ^ ε * (A.card : ℝ) ^ 5) := by
        have h := mul_le_mul_of_nonneg_left hpow1 h5n
        nlinarith [h]
      linarith [h160]
    linarith [hcast, hmid, hfin]

/-! #### The `F6` row: setup

`¬F6 q` means `Σx − x_i = 2y_j + y_k` for some `i, j, k`. The subtlety is `j = k`: then the
condition reads `3y_j = Σx − x_i`, so `y_j` is *determined* and the remaining three `y`'s form a
`tripleFibre`; for `j ≠ k` we may fix `y_j` freely and the remaining **pair** is a
`pairValueFibre`. So the row splits into two structurally different families. -/

/-- The two-dimensional `ℕ → ℤ` bridge for pair filters. -/
theorem card_filter_prod_nat_eq_int (A : Finset ℕ) (q : ℤ × ℤ → Prop) [DecidablePred q] :
    ((A ×ˢ A).filter (fun p : ℕ × ℕ => q ((p.1 : ℤ), (p.2 : ℤ)))).card
      = (((castA A) ×ˢ (castA A)).filter q).card := by
  classical
  have himg : ((A ×ˢ A).filter (fun p : ℕ × ℕ => q ((p.1 : ℤ), (p.2 : ℤ)))).image
        (fun p : ℕ × ℕ => ((p.1 : ℤ), (p.2 : ℤ)))
      = ((castA A) ×ˢ (castA A)).filter q := by
    ext z
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, castA]
    constructor
    · rintro ⟨p, ⟨⟨h1, h2⟩, hq⟩, rfl⟩
      exact ⟨⟨⟨p.1, h1, rfl⟩, ⟨p.2, h2, rfl⟩⟩, hq⟩
    · rintro ⟨⟨⟨u, hu, hzu⟩, ⟨v, hv, hzv⟩⟩, hq⟩
      have hz : ((u : ℤ), (v : ℤ)) = z := by
        rw [Prod.ext_iff]
        exact ⟨hzu, hzv⟩
      refine ⟨(u, v), ⟨⟨hu, hv⟩, ?_⟩, hz⟩
      rw [hz]
      exact hq
  have hinj : Function.Injective (fun p : ℕ × ℕ => ((p.1 : ℤ), (p.2 : ℤ))) := by
    intro p p' h
    have h1 : (p.1 : ℤ) = (p'.1 : ℤ) := congrArg Prod.fst h
    have h2 : (p.2 : ℤ) = (p'.2 : ℤ) := congrArg Prod.snd h
    exact Prod.ext (by exact_mod_cast h1) (by exact_mod_cast h2)
  rw [← himg]
  exact (Finset.card_image_of_injective _ hinj).symm

/-- **`pairValueFibre` is `valueSumFibre` read through the `ℕ → ℤ` cast**, so the existing bound
`valueSum_card_le` applies to the pair fibres of the `F6` row. -/
theorem pairValueFibre_card_eq (A : Finset ℕ) (P : Polynomial ℤ) (hdeg : P.natDegree = 3)
    (t : ℤ) :
    (pairValueFibre A P t).card
      = (CubicSupport.valueSumFibre (P.coeff 3) (P.coeff 2) (P.coeff 1) (P.coeff 0) (castA A) t).card := by
  classical
  set q : ℤ × ℤ → Prop := fun z =>
    (P.coeff 3 * z.1 ^ 3 + P.coeff 2 * z.1 ^ 2 + P.coeff 1 * z.1 + P.coeff 0
      + (P.coeff 3 * z.2 ^ 3 + P.coeff 2 * z.2 ^ 2 + P.coeff 1 * z.2 + P.coeff 0) = t) with hq
  have h1 : (pairValueFibre A P t)
      = (A ×ˢ A).filter (fun p : ℕ × ℕ => q ((p.1 : ℤ), (p.2 : ℤ))) := by
    unfold pairValueFibre
    apply Finset.filter_congr
    intro p _
    simp only [hq]
    rw [cubic_eval_eq P hdeg ((p.1 : ℤ)), cubic_eval_eq P hdeg ((p.2 : ℤ))]
  rw [h1, card_filter_prod_nat_eq_int A q]
  unfold CubicSupport.valueSumFibre
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro z _
  simp only [hq]

/-- **A cubic takes each value at most three times** on `A`. -/
theorem cubic_value_card_le_three (A : Finset ℕ) (P : Polynomial ℤ) (hdeg : P.natDegree = 3)
    (c : ℤ) : (A.filter (fun v : ℕ => Polynomial.eval ((v : ℤ)) P = c)).card ≤ 3 := by
  classical
  rw [card_filter_nat_eq_card_filter A (fun z : ℤ => Polynomial.eval z P = c)]
  set q : Polynomial ℤ := P - Polynomial.C c with hq
  have hqne : q ≠ 0 := by
    intro h
    have h3 : q.coeff 3 = 0 := by rw [h]; simp
    rw [hq] at h3
    rw [Polynomial.coeff_sub, Polynomial.coeff_C] at h3
    simp only [show (3 : ℕ) ≠ 0 by norm_num, if_false, sub_zero] at h3
    exact coeff_three_ne_zero hdeg h3
  have hqd : q.natDegree ≤ 3 := by
    rw [hq]
    refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
    rw [max_le_iff]
    exact ⟨le_of_eq hdeg, by compute_degree; norm_num⟩
  have hset : (castA A).filter (fun z : ℤ => Polynomial.eval z P = c)
      = (castA A).filter (fun z : ℤ => q.eval z = 0) := by
    apply Finset.filter_congr
    intro z _
    rw [hq]
    simp only [Polynomial.eval_sub, Polynomial.eval_C]
    constructor <;> intro h <;> linarith
  rw [hset]
  exact le_trans (int_roots_card_le_natDegree _ hqne (castA A)) hqd

/-- **The pair fibre is at most `3N`, for every `t`.** Fixing the first coordinate leaves a cubic
equation in the second, which has at most three roots; this covers the degenerate case uniformly,
so the `F6` row needs no degenerate-key count at all. -/
theorem pairValueFibre_card_le_three_mul (A : Finset ℕ) (P : Polynomial ℤ)
    (hdeg : P.natDegree = 3) (t : ℤ) :
    (pairValueFibre A P t).card ≤ 3 * A.card := by
  classical
  unfold pairValueFibre
  set S := (A ×ˢ A).filter
    (fun p : ℕ × ℕ => Polynomial.eval ((p.1 : ℤ)) P + Polynomial.eval ((p.2 : ℤ)) P = t) with hS
  have hmaps : ∀ p ∈ S, p.1 ∈ A := by
    intro p hp
    rw [hS] at hp
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hslice : ∀ x ∈ A, (S.filter (fun p => p.1 = x)).card ≤ 3 := by
    intro x _
    have hinj : ∀ p ∈ S.filter (fun p => p.1 = x), ∀ p' ∈ S.filter (fun p => p.1 = x),
        p.2 = p'.2 → p = p' := by
      intro p hp p' hp' heq
      have h1 : p.1 = x := (Finset.mem_filter.mp hp).2
      have h2 : p'.1 = x := (Finset.mem_filter.mp hp').2
      exact Prod.ext (h1.trans h2.symm) heq
    have hkey : ∀ p ∈ S.filter (fun p => p.1 = x),
        p.2 ∈ A.filter (fun v : ℕ => Polynomial.eval ((v : ℤ)) P
          = t - Polynomial.eval ((x : ℤ)) P) := by
      intro p hp
      obtain ⟨hpS, hpx⟩ := Finset.mem_filter.mp hp
      rw [hS] at hpS
      obtain ⟨hpmem, hpeq⟩ := Finset.mem_filter.mp hpS
      have hp2 : p.2 ∈ A := (Finset.mem_product.mp hpmem).2
      refine Finset.mem_filter.mpr ⟨hp2, ?_⟩
      rw [hpx] at hpeq
      linarith
    exact le_trans (Finset.card_le_card_of_injOn (fun p => p.2) hkey hinj)
      (cubic_value_card_le_three A P hdeg _)
  calc ∑ x ∈ A, (S.filter (fun p => p.1 = x)).card
      ≤ ∑ _x ∈ A, 3 := Finset.sum_le_sum hslice
    _ = A.card * 3 := by rw [Finset.sum_const, smul_eq_mul]
    _ = 3 * A.card := by ring

/-- One `F6` pattern, first half: `Σx − x_i = 2y_j + y_k`. -/
noncomputable def f6Bad (A : Finset ℕ) (P : Polynomial ℤ) (i j k : Fin 4) :
    Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ)) := by
  classical
  exact (CubicSupport.D8.collisionSet A P).filter (fun q =>
    (∑ m, (↑(q.1 m) : ℤ)) - (↑(q.1 i) : ℤ) = 2 * (↑(q.2 j) : ℤ) + (↑(q.2 k) : ℤ))

/-- One `F6` pattern, second (symmetric) half: `Σy − y_i = 2x_j + x_k`. -/
noncomputable def f6BadR (A : Finset ℕ) (P : Polynomial ℤ) (i j k : Fin 4) :
    Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ)) := by
  classical
  exact (CubicSupport.D8.collisionSet A P).filter (fun q =>
    (∑ m, (↑(q.2 m) : ℤ)) - (↑(q.2 i) : ℤ) = 2 * (↑(q.1 j) : ℤ) + (↑(q.1 k) : ℤ))

/-- `violF6` is covered by the sixty-four patterns of each of the two halves. -/
theorem violF6_subset_biUnion (A : Finset ℕ) (P : Polynomial ℤ) :
    CubicSupport.D8.violF6 A P ⊆
      ((Finset.univ.product Finset.univ).product Finset.univ).biUnion
          (fun t : (Fin 4 × Fin 4) × Fin 4 => f6Bad A P t.1.1 t.1.2 t.2)
        ∪ ((Finset.univ.product Finset.univ).product Finset.univ).biUnion
          (fun t : (Fin 4 × Fin 4) × Fin 4 => f6BadR A P t.1.1 t.1.2 t.2) := by
  classical
  intro q hq
  obtain ⟨hqcol, hqnot⟩ := Finset.mem_filter.mp hq
  simp only [CubicSupport.D8.F6] at hqnot
  rw [not_and_or] at hqnot
  rcases hqnot with h | h
  · simp only [not_forall, not_ne_iff] at h
    obtain ⟨i, j, k, hijk⟩ := h
    exact Finset.mem_union_left _
      (Finset.mem_biUnion.mpr
        ⟨((i, j), k),
          Finset.mem_product.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, Finset.mem_univ _⟩,
          Finset.mem_filter.mpr ⟨hqcol, hijk⟩⟩)
  · simp only [not_forall, not_ne_iff] at h
    obtain ⟨i, j, k, hijk⟩ := h
    exact Finset.mem_union_right _
      (Finset.mem_biUnion.mpr
        ⟨((i, j), k),
          Finset.mem_product.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, Finset.mem_univ _⟩,
          Finset.mem_filter.mpr ⟨hqcol, hijk⟩⟩)

/-- Cardinality form: the two halves contribute `Σ f6Bad + Σ f6BadR`. -/
theorem violF6_card_le_sum (A : Finset ℕ) (P : Polynomial ℤ) :
    (CubicSupport.D8.violF6 A P).card
      ≤ (∑ t ∈ (Finset.univ.product Finset.univ).product Finset.univ,
            (f6Bad A P t.1.1 t.1.2 t.2).card)
        + (∑ t ∈ (Finset.univ.product Finset.univ).product Finset.univ,
            (f6BadR A P t.1.1 t.1.2 t.2).card) := by
  refine le_trans (Finset.card_le_card (violF6_subset_biUnion A P)) ?_
  refine le_trans (Finset.card_union_le _ _) ?_
  exact Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le

/-- For `j ≠ k` there are two further coordinates, distinct from each other and from both. -/
theorem exists_otherPair (j k : Fin 4) (hjk : j ≠ k) :
    ∃ p q : Fin 4, p ≠ q ∧ p ≠ j ∧ p ≠ k ∧ q ≠ j ∧ q ≠ k := by
  revert j k
  decide

/-- **The nondegenerate pair bound**, from `valueSum_card_le` through the cast bridge. -/
theorem pairValueFibre_card_le_valueSum (A : Finset ℕ) (P : Polynomial ℤ) (hdeg : P.natDegree = 3)
    (t : ℤ)
    (hN : 27 * (P.coeff 3) ^ 2 * t
      - 2 * (27 * (P.coeff 3) ^ 2 * P.coeff 0 + 2 * (P.coeff 2) ^ 3
        - 9 * P.coeff 3 * P.coeff 2 * P.coeff 1) ≠ 0) :
    (pairValueFibre A P t).card
      ≤ 4 * (27 * (P.coeff 3) ^ 2 * t
        - 2 * (27 * (P.coeff 3) ^ 2 * P.coeff 0 + 2 * (P.coeff 2) ^ 3
          - 9 * P.coeff 3 * P.coeff 2 * P.coeff 1)).natAbs.divisors.card := by
  rw [pairValueFibre_card_eq A P hdeg t]
  exact CubicSupport.valueSum_card_le (coeff_three_ne_zero hdeg) (castA A) t hN

/-- The constant part of the `F6` degeneracy condition. -/
noncomputable def f6K (P : Polynomial ℤ) : ℤ :=
  27 * (P.coeff 3) ^ 2 * P.coeff 0 + 2 * (P.coeff 2) ^ 3 - 9 * P.coeff 3 * P.coeff 2 * P.coeff 1

/-- **The degeneracy cubic in `a`**, written by its explicit coefficients so that `coeff 3` is
literally `189a₃³` (no `Polynomial.comp` reasoning needed). -/
noncomputable def f6DiagPoly (P : Polynomial ℤ) (T V : ℤ) : Polynomial ℤ :=
  Polynomial.C (189 * (P.coeff 3) ^ 3) * Polynomial.X ^ 3
    + Polynomial.C (27 * (P.coeff 3) ^ 2 * (-(5 * P.coeff 2) - 12 * P.coeff 3 * T))
        * Polynomial.X ^ 2
    + Polynomial.C (27 * (P.coeff 3) ^ 2 * (P.coeff 1 + 6 * P.coeff 3 * T ^ 2
        + 4 * P.coeff 2 * T)) * Polynomial.X
    + Polynomial.C (27 * (P.coeff 3) ^ 2 * (V - 2 * P.coeff 0 - P.coeff 3 * T ^ 3
        - P.coeff 2 * T ^ 2 - P.coeff 1 * T) - 2 * f6K P)

theorem f6DiagPoly_eval (P : Polynomial ℤ) (hdeg : P.natDegree = 3) (T V a : ℤ) :
    (f6DiagPoly P T V).eval a
      = 27 * (P.coeff 3) ^ 2 * (V - Polynomial.eval a P - Polynomial.eval (T - 2 * a) P)
        - 2 * f6K P := by
  unfold f6DiagPoly f6K
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X]
  rw [cubic_eval_eq P hdeg a, cubic_eval_eq P hdeg (T - 2 * a)]
  ring

theorem f6DiagPoly_coeff_three (P : Polynomial ℤ) (T V : ℤ) :
    (f6DiagPoly P T V).coeff 3 = 189 * (P.coeff 3) ^ 3 := by
  unfold f6DiagPoly
  rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_C_mul, Polynomial.coeff_X,
    Polynomial.coeff_C]
  norm_num

theorem f6DiagPoly_natDegree_le (P : Polynomial ℤ) (T V : ℤ) :
    (f6DiagPoly P T V).natDegree ≤ 3 := by
  unfold f6DiagPoly
  compute_degree

theorem f6DiagPoly_ne_zero (P : Polynomial ℤ) (hdeg : P.natDegree = 3) (T V : ℤ) :
    f6DiagPoly P T V ≠ 0 := by
  intro h
  have ha : P.coeff 3 ≠ 0 := coeff_three_ne_zero hdeg
  have h3 : (f6DiagPoly P T V).coeff 3 = 0 := by rw [h]; simp
  rw [f6DiagPoly_coeff_three] at h3
  have hc : P.coeff 3 ^ 3 = 0 := by nlinarith [h3]
  have hcube : P.coeff 3 ^ 3 = P.coeff 3 * P.coeff 3 * P.coeff 3 := by ring
  rw [hcube] at hc
  rcases mul_eq_zero.mp hc with h1 | h1
  · rcases mul_eq_zero.mp h1 with h2 | h2
    · exact ha h2
    · exact ha h2
  · exact ha h1

/-- **At most three `a` make the pair degenerate**: the condition is a cubic in `a` with leading
coefficient `189a₃³ ≠ 0`. -/
theorem f6_deg_count_le_three (A : Finset ℕ) (P : Polynomial ℤ) (hdeg : P.natDegree = 3)
    (T V : ℤ) :
    (A.filter (fun a : ℕ =>
      27 * (P.coeff 3) ^ 2 * (V - Polynomial.eval ((a : ℤ)) P
          - Polynomial.eval (T - 2 * (a : ℤ)) P) - 2 * f6K P = 0)).card ≤ 3 := by
  classical
  rw [card_filter_nat_eq_card_filter A (fun z : ℤ =>
    27 * (P.coeff 3) ^ 2 * (V - Polynomial.eval z P - Polynomial.eval (T - 2 * z) P)
      - 2 * f6K P = 0)]
  have hset : (castA A).filter (fun z : ℤ =>
      27 * (P.coeff 3) ^ 2 * (V - Polynomial.eval z P - Polynomial.eval (T - 2 * z) P)
        - 2 * f6K P = 0)
      = (castA A).filter (fun z : ℤ => (f6DiagPoly P T V).eval z = 0) := by
    apply Finset.filter_congr
    intro z _
    rw [f6DiagPoly_eval P hdeg]
  rw [hset]
  exact le_trans (int_roots_card_le_natDegree _ (f6DiagPoly_ne_zero P hdeg T V) (castA A))
    (f6DiagPoly_natDegree_le P T V)

/-- **Coordinate cover for the `j ≠ k` subfamily**: with `p, q` the two further coordinates, every
position is one of `j, k, p, q`. Proved by `decide` on the (closed) universal over `Fin 4`. Together
with `2y_j + y_k = T` this pins `y_k`, so `y` is determined by `(y_j, y_p, y_q)` — which is what makes
the slice inject into a `pairValueFibre`. -/
theorem f6_otherPair_cover (j k p q : Fin 4) (hjk : j ≠ k) (hpq : p ≠ q) (hpj : p ≠ j)
    (hpk : p ≠ k) (hqj : q ≠ j) (hqk : q ≠ k) :
    ∀ m : Fin 4, m = j ∨ m = k ∨ m = p ∨ m = q := by
  revert j k p q
  decide

/-- **`j ≠ k`: the equation pins `y_k`.** Two elements of the same `(i, j, k)` pattern with the same
`x` and the same `y_j` have the same `y_k`. -/
theorem f6_yk_determined (A : Finset ℕ) (P : Polynomial ℤ) (i j k : Fin 4)
    {z z' : (Fin 4 → ℕ) × (Fin 4 → ℕ)}
    (hz : z ∈ f6Bad A P i j k) (hz' : z' ∈ f6Bad A P i j k)
    (hx : z.1 = z'.1) (hj : z.2 j = z'.2 j) :
    z.2 k = z'.2 k := by
  obtain ⟨-, hzeq⟩ := Finset.mem_filter.mp hz
  obtain ⟨-, hz'eq⟩ := Finset.mem_filter.mp hz'
  have hsum : (∑ m, (↑(z.1 m) : ℤ)) - (↑(z.1 i) : ℤ)
      = (∑ m, (↑(z'.1 m) : ℤ)) - (↑(z'.1 i) : ℤ) := by rw [hx]
  have hzj : ((z.2 j : ℕ) : ℤ) = ((z'.2 j : ℕ) : ℤ) := by rw [hj]
  have hkey : 2 * ((z.2 j : ℕ) : ℤ) + ((z.2 k : ℕ) : ℤ)
      = 2 * ((z'.2 j : ℕ) : ℤ) + ((z'.2 k : ℕ) : ℤ) := by
    rw [← hzeq, ← hz'eq]
    exact hsum
  have hk : ((z.2 k : ℕ) : ℤ) = ((z'.2 k : ℕ) : ℤ) := by linarith [hkey, hzj]
  exact_mod_cast hk

/-- **`j = k`: the equation pins `y_j`.** Here it reads `3 y_j = Σx − x_i`. -/
theorem f6_yj_determined_diag (A : Finset ℕ) (P : Polynomial ℤ) (i j : Fin 4)
    {z z' : (Fin 4 → ℕ) × (Fin 4 → ℕ)}
    (hz : z ∈ f6Bad A P i j j) (hz' : z' ∈ f6Bad A P i j j)
    (hx : z.1 = z'.1) :
    z.2 j = z'.2 j := by
  obtain ⟨-, hzeq⟩ := Finset.mem_filter.mp hz
  obtain ⟨-, hz'eq⟩ := Finset.mem_filter.mp hz'
  have hsum : (∑ m, (↑(z.1 m) : ℤ)) - (↑(z.1 i) : ℤ)
      = (∑ m, (↑(z'.1 m) : ℤ)) - (↑(z'.1 i) : ℤ) := by rw [hx]
  have hkey : 2 * ((z.2 j : ℕ) : ℤ) + ((z.2 j : ℕ) : ℤ)
      = 2 * ((z'.2 j : ℕ) : ℤ) + ((z'.2 j : ℕ) : ℤ) := by
    rw [← hzeq, ← hz'eq]
    exact hsum
  have h3 : ((z.2 j : ℕ) : ℤ) = ((z'.2 j : ℕ) : ℤ) := by linarith [hkey]
  exact_mod_cast h3

/-- **The `j ≠ k` subfamily of `F6`**: each pattern costs `N⁴(9N + NF)`. -/
theorem f6Bad_card_le_ne (A : Finset ℕ) (P : Polynomial ℤ) (hdeg : P.natDegree = 3)
    (F : ℕ) (hF : ∀ t : ℤ, 27 * (P.coeff 3) ^ 2 * t - 2 * f6K P ≠ 0 →
      (pairValueFibre A P t).card ≤ F)
    (i j k : Fin 4) (hjk : j ≠ k) :
    (f6Bad A P i j k).card ≤ A.card ^ 4 * (9 * A.card + A.card * F) := by
  classical
  obtain ⟨p, q, hpq, hpj, hpk, hqj, hqk⟩ := exists_otherPair j k hjk
  have hcover := f6_otherPair_cover j k p q hjk hpq hpj hpk hqj hqk
  have hBc : (CubicSupport.D8.boxN A).card = A.card ^ 4 := boxN_card' A
  have hmapsTo : ∀ z ∈ f6Bad A P i j k, z.1 ∈ CubicSupport.D8.boxN A := by
    intro z hz
    obtain ⟨hzcol, -⟩ := Finset.mem_filter.mp hz
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hzcol).1).1
  rw [Finset.card_eq_sum_card_fiberwise hmapsTo]
  have hfib : ∀ x ∈ CubicSupport.D8.boxN A,
      ((f6Bad A P i j k).filter (fun z => z.1 = x)).card ≤ 9 * A.card + A.card * F := by
    intro x hx
    have hTval : (∑ m, (↑(x m) : ℤ)) - (↑(x i) : ℤ)
        = (∑ m, (↑(x m) : ℤ)) - (↑(x i) : ℤ) := rfl
    set T : ℤ := (∑ m, (↑(x m) : ℤ)) - (↑(x i) : ℤ) with hT
    set V : ℤ := ∑ m, Polynomial.eval ((x m : ℤ)) P with hV
    have hmapsTo2 : ∀ z ∈ (f6Bad A P i j k).filter (fun z => z.1 = x), z.2 j ∈ A := by
      intro z hz
      obtain ⟨hzB, -⟩ := Finset.mem_filter.mp hz
      obtain ⟨hzcol, -⟩ := Finset.mem_filter.mp hzB
      have hz2 : z.2 ∈ CubicSupport.D8.boxN A :=
        (Finset.mem_product.mp (Finset.mem_filter.mp hzcol).1).2
      exact Fintype.mem_piFinset.mp hz2 j
    rw [Finset.card_eq_sum_card_fiberwise hmapsTo2]
    -- the slice bound
    have hslice : ∀ a ∈ A,
        (((f6Bad A P i j k).filter (fun z => z.1 = x)).filter (fun z => z.2 j = a)).card
          ≤ (pairValueFibre A P (V - Polynomial.eval ((a : ℤ)) P
              - Polynomial.eval (T - 2 * (a : ℤ)) P)).card := by
      intro a ha
      have hmemOn : ∀ z ∈ ((f6Bad A P i j k).filter (fun z => z.1 = x)).filter
            (fun z => z.2 j = a),
          (z.2 p, z.2 q) ∈ pairValueFibre A P (V - Polynomial.eval ((a : ℤ)) P
            - Polynomial.eval (T - 2 * (a : ℤ)) P) := by
        intro z hz
        obtain ⟨hzF, hzj⟩ := Finset.mem_filter.mp hz
        obtain ⟨hzB, hzx⟩ := Finset.mem_filter.mp hzF
        obtain ⟨hzcol, hzeq⟩ := Finset.mem_filter.mp hzB
        obtain ⟨-, hzF0⟩ := Finset.mem_filter.mp hzcol
        have hzbox : z.2 ∈ CubicSupport.D8.boxN A :=
          (Finset.mem_product.mp (Finset.mem_filter.mp hzcol).1).2
        have hzA : ∀ m : Fin 4, z.2 m ∈ A := fun m => Fintype.mem_piFinset.mp hzbox m
        -- `Σ P(z.2 ·) = V`, using `F0` and `z.1 = x`
        have hF0 : (∑ m : Fin 4, Polynomial.eval ((z.2 m : ℤ)) P) = V := by
          have h1 : (∑ m : Fin 4, Polynomial.eval ((z.1 m : ℤ)) P)
              = (∑ m : Fin 4, Polynomial.eval ((z.2 m : ℤ)) P) := by
            simpa [CubicSupport.D8.F0, CubicSupport.D8.psum] using hzF0
          have h2 : (∑ m : Fin 4, Polynomial.eval ((z.1 m : ℤ)) P) = V := by
            rw [hzx]
          linarith [h1, h2]
        -- the equation pins `y_k`
        have hzkv : Polynomial.eval ((z.2 k : ℕ) : ℤ) P
            = Polynomial.eval (T - 2 * (a : ℤ)) P := by
          have h1 : ((z.2 j : ℕ) : ℤ) = ((a : ℕ) : ℤ) := by rw [hzj]
          have h2 : 2 * ((z.2 j : ℕ) : ℤ) + ((z.2 k : ℕ) : ℤ) = T := by
            rw [← hzeq, hzx]
          rw [h1] at h2
          have h3 : ((z.2 k : ℕ) : ℤ) = T - 2 * (a : ℤ) := by linarith [h2]
          rw [h3]
        -- erase twice to isolate the pair
        have herase1 : (∑ m ∈ ((Finset.univ : Finset (Fin 4)).erase j),
            Polynomial.eval ((z.2 m : ℤ)) P) = V - Polynomial.eval ((z.2 j : ℤ)) P := by
          have h := Finset.sum_erase_add (Finset.univ : Finset (Fin 4))
            (fun m => Polynomial.eval ((z.2 m : ℤ)) P) (Finset.mem_univ j)
          rw [hF0] at h
          linarith [h]
        have hkj : k ∈ (Finset.univ : Finset (Fin 4)).erase j := by
          simp only [Finset.mem_erase, Finset.mem_univ, and_true]
          exact hjk.symm
        have herase2 : (∑ m ∈ (((Finset.univ : Finset (Fin 4)).erase j).erase k),
            Polynomial.eval ((z.2 m : ℤ)) P)
            = V - Polynomial.eval ((z.2 j : ℤ)) P - Polynomial.eval ((z.2 k : ℤ)) P := by
          have h := Finset.sum_erase_add ((Finset.univ : Finset (Fin 4)).erase j)
            (fun m => Polynomial.eval ((z.2 m : ℤ)) P) hkj
          rw [herase1] at h
          linarith [h]
        have hset2 : (((Finset.univ : Finset (Fin 4)).erase j).erase k)
            = ({p, q} : Finset (Fin 4)) := by
          ext m
          simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton,
            Finset.mem_univ, and_true, true_and]
          constructor
          · rintro ⟨hmk, hmj⟩
            rcases hcover m with h | h | h | h
            · exact absurd h hmj
            · exact absurd h hmk
            · exact Or.inl h
            · exact Or.inr h
          · rintro (rfl | rfl)
            · exact ⟨hpk, hpj⟩
            · exact ⟨hqk, hqj⟩
        have hpair : Polynomial.eval ((z.2 p : ℤ)) P + Polynomial.eval ((z.2 q : ℤ)) P
            = V - Polynomial.eval ((z.2 j : ℤ)) P - Polynomial.eval ((z.2 k : ℤ)) P := by
          have h := herase2
          rw [hset2, Finset.sum_pair hpq] at h
          linarith [h]
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hzA p, hzA q⟩, ?_⟩
        have hzj' : Polynomial.eval ((z.2 j : ℤ)) P = Polynomial.eval ((a : ℤ)) P := by rw [hzj]
        rw [hzj', hzkv] at hpair
        linarith [hpair]
      have hinjOn : ∀ z ∈ ((f6Bad A P i j k).filter (fun z => z.1 = x)).filter
            (fun z => z.2 j = a),
          ∀ z' ∈ ((f6Bad A P i j k).filter (fun z => z.1 = x)).filter (fun z => z.2 j = a),
          (z.2 p, z.2 q) = (z'.2 p, z'.2 q) → z = z' := by
        intro z hz z' hz' hpair
        have hzB : z ∈ f6Bad A P i j k := (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1
        have hzB' : z' ∈ f6Bad A P i j k :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp hz').1).1
        have hx1 : z.1 = z'.1 := by
          rw [(Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2,
            (Finset.mem_filter.mp (Finset.mem_filter.mp hz').1).2]
        have hj1 : z.2 j = z'.2 j := by
          rw [(Finset.mem_filter.mp hz).2, (Finset.mem_filter.mp hz').2]
        have hk1 : z.2 k = z'.2 k := f6_yk_determined A P i j k hzB hzB' hx1 hj1
        have hp1 : z.2 p = z'.2 p := by
          have := congrArg Prod.fst hpair
          simpa using this
        have hq1 : z.2 q = z'.2 q := by
          have := congrArg Prod.snd hpair
          simpa using this
        have hy : z.2 = z'.2 := by
          funext m
          rcases hcover m with h | h | h | h
          · rw [h]; exact hj1
          · rw [h]; exact hk1
          · rw [h]; exact hp1
          · rw [h]; exact hq1
        exact Prod.ext hx1 hy
      exact Finset.card_le_card_of_injOn (fun z => (z.2 p, z.2 q)) hmemOn hinjOn
    -- degenerate split of the sum over `a`
    set Dg : Finset ℕ := A.filter (fun a : ℕ =>
      27 * (P.coeff 3) ^ 2 * (V - Polynomial.eval ((a : ℤ)) P
        - Polynomial.eval (T - 2 * (a : ℤ)) P) - 2 * f6K P = 0) with hDg
    have hDgc : Dg.card ≤ 3 := f6_deg_count_le_three A P hdeg T V
    have hunion : A = Dg ∪ A.filter (fun a : ℕ =>
        ¬ (27 * (P.coeff 3) ^ 2 * (V - Polynomial.eval ((a : ℤ)) P
          - Polynomial.eval (T - 2 * (a : ℤ)) P) - 2 * f6K P = 0)) := by
      rw [hDg]
      ext a
      simp only [Finset.mem_union, Finset.mem_filter]
      tauto
    have hdisj : Disjoint Dg (A.filter (fun a : ℕ =>
        ¬ (27 * (P.coeff 3) ^ 2 * (V - Polynomial.eval ((a : ℤ)) P
          - Polynomial.eval (T - 2 * (a : ℤ)) P) - 2 * f6K P = 0))) := by
      rw [Finset.disjoint_left]
      intro a h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    calc ∑ a ∈ A, (((f6Bad A P i j k).filter (fun z => z.1 = x)).filter
            (fun z => z.2 j = a)).card
        ≤ ∑ a ∈ A, (pairValueFibre A P (V - Polynomial.eval ((a : ℤ)) P
            - Polynomial.eval (T - 2 * (a : ℤ)) P)).card := Finset.sum_le_sum hslice
      _ = ∑ a ∈ Dg, (pairValueFibre A P (V - Polynomial.eval ((a : ℤ)) P
              - Polynomial.eval (T - 2 * (a : ℤ)) P)).card
            + ∑ a ∈ A.filter (fun a : ℕ =>
                ¬ (27 * (P.coeff 3) ^ 2 * (V - Polynomial.eval ((a : ℤ)) P
                  - Polynomial.eval (T - 2 * (a : ℤ)) P) - 2 * f6K P = 0)),
                (pairValueFibre A P (V - Polynomial.eval ((a : ℤ)) P
                  - Polynomial.eval (T - 2 * (a : ℤ)) P)).card := by
          rw [← Finset.sum_union hdisj, ← hunion]
      _ ≤ ∑ _a ∈ Dg, (3 * A.card)
            + ∑ _a ∈ A.filter (fun a : ℕ =>
                ¬ (27 * (P.coeff 3) ^ 2 * (V - Polynomial.eval ((a : ℤ)) P
                  - Polynomial.eval (T - 2 * (a : ℤ)) P) - 2 * f6K P = 0)), F := by
          refine add_le_add ?_ ?_
          · refine Finset.sum_le_sum (fun a ha => ?_)
            exact pairValueFibre_card_le_three_mul A P hdeg _
          · refine Finset.sum_le_sum (fun a ha => ?_)
            exact hF _ (Finset.mem_filter.mp ha).2
      _ = Dg.card * (3 * A.card) + (A.filter (fun a : ℕ =>
              ¬ (27 * (P.coeff 3) ^ 2 * (V - Polynomial.eval ((a : ℤ)) P
                - Polynomial.eval (T - 2 * (a : ℤ)) P) - 2 * f6K P = 0))).card * F := by
          rw [Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
      _ ≤ 3 * (3 * A.card) + A.card * F := by
          have h2 : (A.filter (fun a : ℕ =>
              ¬ (27 * (P.coeff 3) ^ 2 * (V - Polynomial.eval ((a : ℤ)) P
                - Polynomial.eval (T - 2 * (a : ℤ)) P) - 2 * f6K P = 0))).card ≤ A.card :=
            Finset.card_le_card (Finset.filter_subset _ _)
          have h3 : (3 * A.card) ≥ 0 := Nat.zero_le _
          nlinarith [hDgc, h2, h3]
      _ = 9 * A.card + A.card * F := by ring
  calc ∑ x ∈ CubicSupport.D8.boxN A,
        ((f6Bad A P i j k).filter (fun z => z.1 = x)).card
      ≤ ∑ _x ∈ CubicSupport.D8.boxN A, (9 * A.card + A.card * F) := Finset.sum_le_sum hfib
    _ = (CubicSupport.D8.boxN A).card * (9 * A.card + A.card * F) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ = A.card ^ 4 * (9 * A.card + A.card * F) := by rw [hBc]

/-- The pair-degeneracy quadratic-cubic: `27a₃²(c − P(w)) − 2K` as a polynomial in `w`. -/
noncomputable def f6PairPoly (P : Polynomial ℤ) (c : ℤ) : Polynomial ℤ :=
  Polynomial.C (27 * (P.coeff 3) ^ 2) * (Polynomial.C c - P) - Polynomial.C (2 * f6K P)

theorem f6PairPoly_eval (P : Polynomial ℤ) (c z : ℤ) :
    (f6PairPoly P c).eval z = 27 * (P.coeff 3) ^ 2 * (c - Polynomial.eval z P) - 2 * f6K P := by
  unfold f6PairPoly
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]

theorem f6PairPoly_natDegree_le (P : Polynomial ℤ) (hdeg : P.natDegree = 3) (c : ℤ) :
    (f6PairPoly P c).natDegree ≤ 3 := by
  have h1 : (Polynomial.C c - P : Polynomial ℤ).natDegree ≤ 3 := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
    rw [max_le_iff]
    exact ⟨by compute_degree; norm_num, le_of_eq hdeg⟩
  have h2 : (Polynomial.C (27 * (P.coeff 3) ^ 2) * (Polynomial.C c - P)).natDegree ≤ 3 :=
    le_trans (Polynomial.natDegree_C_mul_le _ _) h1
  unfold f6PairPoly
  refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
  rw [max_le_iff]
  exact ⟨h2, by compute_degree; norm_num⟩

theorem f6PairPoly_ne_zero (P : Polynomial ℤ) (hdeg : P.natDegree = 3) (c : ℤ) :
    f6PairPoly P c ≠ 0 := by
  intro h
  have ha : P.coeff 3 ≠ 0 := coeff_three_ne_zero hdeg
  have h3 : (f6PairPoly P c).coeff 3 = 0 := by rw [h]; simp
  unfold f6PairPoly at h3
  rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_sub,
    Polynomial.coeff_C, Polynomial.coeff_C] at h3
  simp only [show (3 : ℕ) ≠ 0 by norm_num, if_false, sub_zero, zero_sub] at h3
  have hc : -27 * P.coeff 3 ^ 3 = 0 := by linarith [h3]
  have hcube : P.coeff 3 ^ 3 = P.coeff 3 * P.coeff 3 * P.coeff 3 := by ring
  rw [hcube] at hc
  have hcc : P.coeff 3 * P.coeff 3 * P.coeff 3 = 0 := by linarith [hc]
  rcases mul_eq_zero.mp hcc with h1 | h1
  · rcases mul_eq_zero.mp h1 with h2 | h2
    · exact ha h2
    · exact ha h2
  · exact ha h1

/-- **At most three `w`** make the pair degenerate at `c − P(w)`. -/
theorem f6_pair_deg_count_le_three (A : Finset ℕ) (P : Polynomial ℤ) (hdeg : P.natDegree = 3)
    (c : ℤ) :
    (A.filter (fun w : ℕ => 27 * (P.coeff 3) ^ 2 * (c - Polynomial.eval ((w : ℤ)) P)
      - 2 * f6K P = 0)).card ≤ 3 := by
  classical
  rw [card_filter_nat_eq_card_filter A (fun z : ℤ =>
    27 * (P.coeff 3) ^ 2 * (c - Polynomial.eval z P) - 2 * f6K P = 0)]
  have hset : (castA A).filter (fun z : ℤ =>
      27 * (P.coeff 3) ^ 2 * (c - Polynomial.eval z P) - 2 * f6K P = 0)
      = (castA A).filter (fun z : ℤ => (f6PairPoly P c).eval z = 0) := by
    apply Finset.filter_congr
    intro z _
    rw [f6PairPoly_eval]
  rw [hset]
  exact le_trans (int_roots_card_le_natDegree _ (f6PairPoly_ne_zero P hdeg c) (castA A))
    (f6PairPoly_natDegree_le P hdeg c)

/-- For each `j` there are three further coordinates, distinct from each other and from `j`. -/
theorem exists_otherThree (j : Fin 4) :
    ∃ p q r : Fin 4, p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ p ≠ j ∧ q ≠ j ∧ r ≠ j := by
  revert j
  decide

/-- **Coordinate cover for the `j = k` subfamily**: every position is `j` or one of `p, q, r`. -/
theorem f6_otherThree_cover (j p q r : Fin 4) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hpj : p ≠ j) (hqj : q ≠ j) (hrj : r ≠ j) :
    ∀ m : Fin 4, m = j ∨ m = p ∨ m = q ∨ m = r := by
  revert j p q r
  decide

/-- **At most one `a` satisfies `3a = T`** — no division needed, just cancellation. -/
theorem f6_thrice_card_le_one (A : Finset ℕ) (T : ℤ) :
    (A.filter (fun a : ℕ => 3 * ((a : ℤ)) = T)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  have h1 : 3 * ((a : ℤ)) = T := (Finset.mem_filter.mp ha).2
  have h2 : 3 * ((b : ℤ)) = T := (Finset.mem_filter.mp hb).2
  have h3 : ((a : ℤ)) = ((b : ℤ)) := by linarith [h1, h2]
  exact_mod_cast h3

/-- **The `j = k` subfamily of `F6`**: each pattern costs `N⁴(9N + NF)`. Here the equation reads
`3y_j = T`, so at most one `y_j` is possible; then one of the three further coordinates is fixed and
the remaining pair is a `pairValueFibre` at `V − P(y_j) − P(w)`. -/
theorem f6Bad_card_le_eq (A : Finset ℕ) (P : Polynomial ℤ) (hdeg : P.natDegree = 3)
    (F : ℕ) (hF : ∀ t : ℤ, 27 * (P.coeff 3) ^ 2 * t - 2 * f6K P ≠ 0 →
      (pairValueFibre A P t).card ≤ F)
    (i j : Fin 4) :
    (f6Bad A P i j j).card ≤ A.card ^ 4 * (9 * A.card + A.card * F) := by
  classical
  obtain ⟨p, q, r, hpq, hpr, hqr, hpj, hqj, hrj⟩ := exists_otherThree j
  have hcover := f6_otherThree_cover j p q r hpq hpr hqr hpj hqj hrj
  have hBc : (CubicSupport.D8.boxN A).card = A.card ^ 4 := boxN_card' A
  have hmapsTo : ∀ z ∈ f6Bad A P i j j, z.1 ∈ CubicSupport.D8.boxN A := by
    intro z hz
    obtain ⟨hzcol, -⟩ := Finset.mem_filter.mp hz
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hzcol).1).1
  rw [Finset.card_eq_sum_card_fiberwise hmapsTo]
  have hfib : ∀ x ∈ CubicSupport.D8.boxN A,
      ((f6Bad A P i j j).filter (fun z => z.1 = x)).card ≤ 9 * A.card + A.card * F := by
    intro x hx
    set T : ℤ := (∑ m, (↑(x m) : ℤ)) - (↑(x i) : ℤ) with hT
    set V : ℤ := ∑ m, Polynomial.eval ((x m : ℤ)) P with hV
    have hbox : ∀ z ∈ (f6Bad A P i j j).filter (fun z => z.1 = x), z.2 ∈ CubicSupport.D8.boxN A := by
      intro z hz
      obtain ⟨hzB, -⟩ := Finset.mem_filter.mp hz
      obtain ⟨hzcol, -⟩ := Finset.mem_filter.mp hzB
      exact (Finset.mem_product.mp (Finset.mem_filter.mp hzcol).1).2
    have hmapsTo2 : ∀ z ∈ (f6Bad A P i j j).filter (fun z => z.1 = x), z.2 j ∈ A := by
      intro z hz
      exact Fintype.mem_piFinset.mp (hbox z hz) j
    rw [Finset.card_eq_sum_card_fiberwise hmapsTo2]
    -- slices with `3a ≠ T` are empty
    have hzero : ∀ a ∈ A, ¬ (3 * ((a : ℤ)) = T) →
        (((f6Bad A P i j j).filter (fun z => z.1 = x)).filter (fun z => z.2 j = a)).card = 0 := by
      intro a ha hne
      by_contra hne0
      have hpos : 0 < (((f6Bad A P i j j).filter (fun z => z.1 = x)).filter
          (fun z => z.2 j = a)).card := Nat.pos_of_ne_zero hne0
      rw [Finset.card_pos] at hpos
      obtain ⟨z, hz⟩ := hpos
      obtain ⟨hzF, hzj⟩ := Finset.mem_filter.mp hz
      obtain ⟨hzB, hzx⟩ := Finset.mem_filter.mp hzF
      obtain ⟨-, hzeq⟩ := Finset.mem_filter.mp hzB
      have h2 : 2 * ((z.2 j : ℕ) : ℤ) + ((z.2 j : ℕ) : ℤ) = T := by
        rw [← hzeq, hzx]
      rw [show ((z.2 j : ℕ) : ℤ) = ((a : ℕ) : ℤ) by rw [hzj]] at h2
      exact hne (by linarith [h2])
    -- the surviving slice
    have hslice_a : ∀ a ∈ A, 3 * ((a : ℤ)) = T →
        (((f6Bad A P i j j).filter (fun z => z.1 = x)).filter (fun z => z.2 j = a)).card
          ≤ 9 * A.card + A.card * F := by
      intro a ha h3a
      set Sa := ((f6Bad A P i j j).filter (fun z => z.1 = x)).filter (fun z => z.2 j = a) with hSa
      have hmapsTo3 : ∀ z ∈ Sa, z.2 p ∈ A := by
        intro z hz
        obtain ⟨hzF, -⟩ := Finset.mem_filter.mp hz
        exact Fintype.mem_piFinset.mp (hbox z hzF) p
      rw [Finset.card_eq_sum_card_fiberwise hmapsTo3]
      have hslice2 : ∀ w ∈ A, (Sa.filter (fun z => z.2 p = w)).card
          ≤ (pairValueFibre A P (V - Polynomial.eval ((a : ℤ)) P
              - Polynomial.eval ((w : ℤ)) P)).card := by
        intro w hw
        have hmemOn : ∀ z ∈ Sa.filter (fun z => z.2 p = w),
            (z.2 q, z.2 r) ∈ pairValueFibre A P (V - Polynomial.eval ((a : ℤ)) P
              - Polynomial.eval ((w : ℤ)) P) := by
          intro z hz
          obtain ⟨hzS, hzp⟩ := Finset.mem_filter.mp hz
          obtain ⟨hzF, hzj⟩ := Finset.mem_filter.mp hzS
          obtain ⟨hzB, hzx⟩ := Finset.mem_filter.mp hzF
          obtain ⟨hzcol, -⟩ := Finset.mem_filter.mp hzB
          obtain ⟨-, hzF0⟩ := Finset.mem_filter.mp hzcol
          have hzA : ∀ m : Fin 4, z.2 m ∈ A :=
            fun m => Fintype.mem_piFinset.mp (hbox z hzF) m
          have hF0 : (∑ m : Fin 4, Polynomial.eval ((z.2 m : ℤ)) P) = V := by
            have h1 : (∑ m : Fin 4, Polynomial.eval ((z.1 m : ℤ)) P)
                = (∑ m : Fin 4, Polynomial.eval ((z.2 m : ℤ)) P) := by
              simpa [CubicSupport.D8.F0, CubicSupport.D8.psum] using hzF0
            have h2 : (∑ m : Fin 4, Polynomial.eval ((z.1 m : ℤ)) P) = V := by
              rw [hzx]
            linarith [h1, h2]
          have herase1 : (∑ m ∈ ((Finset.univ : Finset (Fin 4)).erase j),
              Polynomial.eval ((z.2 m : ℤ)) P) = V - Polynomial.eval ((a : ℤ)) P := by
            have h := Finset.sum_erase_add (Finset.univ : Finset (Fin 4))
              (fun m => Polynomial.eval ((z.2 m : ℤ)) P) (Finset.mem_univ j)
            rw [hF0] at h
            rw [show Polynomial.eval ((z.2 j : ℤ)) P = Polynomial.eval ((a : ℤ)) P by rw [hzj]] at h
            linarith [h]
          have hpj' : p ∈ (Finset.univ : Finset (Fin 4)).erase j := by
            simp only [Finset.mem_erase, Finset.mem_univ, and_true]
            exact hpj
          have herase2 : (∑ m ∈ (((Finset.univ : Finset (Fin 4)).erase j).erase p),
              Polynomial.eval ((z.2 m : ℤ)) P)
              = V - Polynomial.eval ((a : ℤ)) P - Polynomial.eval ((w : ℤ)) P := by
            have h := Finset.sum_erase_add ((Finset.univ : Finset (Fin 4)).erase j)
              (fun m => Polynomial.eval ((z.2 m : ℤ)) P) hpj'
            rw [herase1] at h
            rw [show Polynomial.eval ((z.2 p : ℤ)) P = Polynomial.eval ((w : ℤ)) P by rw [hzp]] at h
            linarith [h]
          have hset2 : (((Finset.univ : Finset (Fin 4)).erase j).erase p)
              = ({q, r} : Finset (Fin 4)) := by
            ext m
            simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton,
              Finset.mem_univ, and_true, true_and]
            constructor
            · rintro ⟨hmp, hmj⟩
              rcases hcover m with h | h | h | h
              · exact absurd h hmj
              · exact absurd h hmp
              · exact Or.inl h
              · exact Or.inr h
            · rintro (rfl | rfl)
              · exact ⟨hpq.symm, hqj⟩
              · exact ⟨hpr.symm, hrj⟩
          have hpair : Polynomial.eval ((z.2 q : ℤ)) P + Polynomial.eval ((z.2 r : ℤ)) P
              = V - Polynomial.eval ((a : ℤ)) P - Polynomial.eval ((w : ℤ)) P := by
            have h := herase2
            rw [hset2, Finset.sum_pair hqr] at h
            linarith [h]
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hzA q, hzA r⟩, hpair⟩
        have hinjOn : ∀ z ∈ Sa.filter (fun z => z.2 p = w),
            ∀ z' ∈ Sa.filter (fun z => z.2 p = w),
            (z.2 q, z.2 r) = (z'.2 q, z'.2 r) → z = z' := by
          intro z hz z' hz' hpair
          have hzB : z ∈ f6Bad A P i j j :=
            (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1).1
          have hzB' : z' ∈ f6Bad A P i j j :=
            (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hz').1).1).1
          have hx1 : z.1 = z'.1 := by
            rw [(Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1).2,
              (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hz').1).1).2]
          have hj1 : z.2 j = z'.2 j := f6_yj_determined_diag A P i j hzB hzB' hx1
          have hp1 : z.2 p = z'.2 p := by
            rw [(Finset.mem_filter.mp hz).2, (Finset.mem_filter.mp hz').2]
          have hq1 : z.2 q = z'.2 q := by
            have := congrArg Prod.fst hpair
            simpa using this
          have hr1 : z.2 r = z'.2 r := by
            have := congrArg Prod.snd hpair
            simpa using this
          have hy : z.2 = z'.2 := by
            funext m
            rcases hcover m with h | h | h | h
            · rw [h]; exact hj1
            · rw [h]; exact hp1
            · rw [h]; exact hq1
            · rw [h]; exact hr1
          exact Prod.ext hx1 hy
        exact Finset.card_le_card_of_injOn (fun z => (z.2 q, z.2 r)) hmemOn hinjOn
      set Dg : Finset ℕ := A.filter (fun w : ℕ =>
        27 * (P.coeff 3) ^ 2 * (V - Polynomial.eval ((a : ℤ)) P
          - Polynomial.eval ((w : ℤ)) P) - 2 * f6K P = 0) with hDg
      have hDgc : Dg.card ≤ 3 := f6_pair_deg_count_le_three A P hdeg (V - Polynomial.eval ((a : ℤ)) P)
      have hunion : A = Dg ∪ A.filter (fun w : ℕ =>
          ¬ (27 * (P.coeff 3) ^ 2 * (V - Polynomial.eval ((a : ℤ)) P
            - Polynomial.eval ((w : ℤ)) P) - 2 * f6K P = 0)) := by
        rw [hDg]
        ext w
        simp only [Finset.mem_union, Finset.mem_filter]
        tauto
      have hdisj : Disjoint Dg (A.filter (fun w : ℕ =>
          ¬ (27 * (P.coeff 3) ^ 2 * (V - Polynomial.eval ((a : ℤ)) P
            - Polynomial.eval ((w : ℤ)) P) - 2 * f6K P = 0))) := by
        rw [Finset.disjoint_left]
        intro w h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      calc ∑ w ∈ A, (Sa.filter (fun z => z.2 p = w)).card
          ≤ ∑ w ∈ A, (pairValueFibre A P (V - Polynomial.eval ((a : ℤ)) P
              - Polynomial.eval ((w : ℤ)) P)).card := Finset.sum_le_sum hslice2
        _ = ∑ w ∈ Dg, (pairValueFibre A P (V - Polynomial.eval ((a : ℤ)) P
                - Polynomial.eval ((w : ℤ)) P)).card
              + ∑ w ∈ A.filter (fun w : ℕ =>
                  ¬ (27 * (P.coeff 3) ^ 2 * (V - Polynomial.eval ((a : ℤ)) P
                    - Polynomial.eval ((w : ℤ)) P) - 2 * f6K P = 0)),
                  (pairValueFibre A P (V - Polynomial.eval ((a : ℤ)) P
                    - Polynomial.eval ((w : ℤ)) P)).card := by
            rw [← Finset.sum_union hdisj, ← hunion]
        _ ≤ ∑ _w ∈ Dg, (3 * A.card)
              + ∑ _w ∈ A.filter (fun w : ℕ =>
                  ¬ (27 * (P.coeff 3) ^ 2 * (V - Polynomial.eval ((a : ℤ)) P
                    - Polynomial.eval ((w : ℤ)) P) - 2 * f6K P = 0)), F := by
            refine add_le_add ?_ ?_
            · refine Finset.sum_le_sum (fun w hw => ?_)
              exact pairValueFibre_card_le_three_mul A P hdeg _
            · refine Finset.sum_le_sum (fun w hw => ?_)
              exact hF _ (Finset.mem_filter.mp hw).2
        _ = Dg.card * (3 * A.card) + (A.filter (fun w : ℕ =>
                ¬ (27 * (P.coeff 3) ^ 2 * (V - Polynomial.eval ((a : ℤ)) P
                  - Polynomial.eval ((w : ℤ)) P) - 2 * f6K P = 0))).card * F := by
            rw [Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
        _ ≤ 3 * (3 * A.card) + A.card * F := by
            have h2 : (A.filter (fun w : ℕ =>
                ¬ (27 * (P.coeff 3) ^ 2 * (V - Polynomial.eval ((a : ℤ)) P
                  - Polynomial.eval ((w : ℤ)) P) - 2 * f6K P = 0))).card ≤ A.card :=
              Finset.card_le_card (Finset.filter_subset _ _)
            have h3 : (3 * A.card) ≥ 0 := Nat.zero_le _
            nlinarith [hDgc, h2, h3]
        _ = 9 * A.card + A.card * F := by ring
    -- only one `a` survives
    have hsum_eq : (∑ a ∈ A.filter (fun a : ℕ => 3 * ((a : ℤ)) = T),
          (((f6Bad A P i j j).filter (fun z => z.1 = x)).filter (fun z => z.2 j = a)).card)
        = ∑ a ∈ A,
          (((f6Bad A P i j j).filter (fun z => z.1 = x)).filter (fun z => z.2 j = a)).card := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun a ha => ?_)
      by_cases h : 3 * ((a : ℤ)) = T
      · simp only [h, if_true]
      · simp only [h, if_false, hzero a ha h]
    calc ∑ a ∈ A, (((f6Bad A P i j j).filter (fun z => z.1 = x)).filter
            (fun z => z.2 j = a)).card
        = ∑ a ∈ A.filter (fun a : ℕ => 3 * ((a : ℤ)) = T),
            (((f6Bad A P i j j).filter (fun z => z.1 = x)).filter (fun z => z.2 j = a)).card :=
          hsum_eq.symm
      _ ≤ ∑ _a ∈ A.filter (fun a : ℕ => 3 * ((a : ℤ)) = T), (9 * A.card + A.card * F) :=
          Finset.sum_le_sum (fun a ha =>
            hslice_a a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2)
      _ = (A.filter (fun a : ℕ => 3 * ((a : ℤ)) = T)).card
            * (9 * A.card + A.card * F) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 1 * (9 * A.card + A.card * F) := by
          exact Nat.mul_le_mul_right _ (f6_thrice_card_le_one A T)
      _ = 9 * A.card + A.card * F := by ring
  calc ∑ x ∈ CubicSupport.D8.boxN A,
        ((f6Bad A P i j j).filter (fun z => z.1 = x)).card
      ≤ ∑ _x ∈ CubicSupport.D8.boxN A, (9 * A.card + A.card * F) := Finset.sum_le_sum hfib
    _ = (CubicSupport.D8.boxN A).card * (9 * A.card + A.card * F) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ = A.card ^ 4 * (9 * A.card + A.card * F) := by rw [hBc]

/-- `F0` is symmetric in the two quadruples. -/
theorem f6_F0_symm (P : Polynomial ℤ) (q : (Fin 4 → ℕ) × (Fin 4 → ℕ)) :
    CubicSupport.D8.F0 P q ↔ CubicSupport.D8.F0 P (q.2, q.1) := by
  simp only [CubicSupport.D8.F0, CubicSupport.D8.psum]
  exact ⟨fun h => h.symm, fun h => h.symm⟩

/-- **The two halves of `F6` have the same count**: swapping the two quadruples exchanges `f6Bad`
and `f6BadR`, and `F0` is symmetric. -/
theorem f6BadR_card_eq (A : Finset ℕ) (P : Polynomial ℤ) (i j k : Fin 4) :
    (f6BadR A P i j k).card = (f6Bad A P i j k).card := by
  classical
  have hinj : ∀ a ∈ f6BadR A P i j k, ∀ b ∈ f6BadR A P i j k,
      (a.2, a.1) = (b.2, b.1) → a = b := by
    intro a _ b _ h
    exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
  have hinj' : ∀ a ∈ f6Bad A P i j k, ∀ b ∈ f6Bad A P i j k,
      (a.2, a.1) = (b.2, b.1) → a = b := by
    intro a _ b _ h
    exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
  have hmem1 : ∀ q ∈ f6BadR A P i j k, (q.2, q.1) ∈ f6Bad A P i j k := by
    intro q hq
    obtain ⟨hqcol, hqeq⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqbox, hqF0⟩ := Finset.mem_filter.mp hqcol
    have hbox' : (q.2, q.1) ∈ CubicSupport.D8.boxN A ×ˢ CubicSupport.D8.boxN A :=
      Finset.mem_product.mpr
        ⟨(Finset.mem_product.mp hqbox).2, (Finset.mem_product.mp hqbox).1⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨hbox', (f6_F0_symm P q).mp hqF0⟩, hqeq⟩
  have hmem2 : ∀ q ∈ f6Bad A P i j k, (q.2, q.1) ∈ f6BadR A P i j k := by
    intro q hq
    obtain ⟨hqcol, hqeq⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqbox, hqF0⟩ := Finset.mem_filter.mp hqcol
    have hbox' : (q.2, q.1) ∈ CubicSupport.D8.boxN A ×ˢ CubicSupport.D8.boxN A :=
      Finset.mem_product.mpr
        ⟨(Finset.mem_product.mp hqbox).2, (Finset.mem_product.mp hqbox).1⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨hbox', (f6_F0_symm P q).mp hqF0⟩, hqeq⟩
  exact le_antisymm
    (Finset.card_le_card_of_injOn (fun q => (q.2, q.1)) hmem1 hinj)
    (Finset.card_le_card_of_injOn (fun q => (q.2, q.1)) hmem2 hinj')

theorem f6BadR_card_le_ne (A : Finset ℕ) (P : Polynomial ℤ) (hdeg : P.natDegree = 3)
    (F : ℕ) (hF : ∀ t : ℤ, 27 * (P.coeff 3) ^ 2 * t - 2 * f6K P ≠ 0 →
      (pairValueFibre A P t).card ≤ F)
    (i j k : Fin 4) (hjk : j ≠ k) :
    (f6BadR A P i j k).card ≤ A.card ^ 4 * (9 * A.card + A.card * F) := by
  rw [f6BadR_card_eq A P i j k]
  exact f6Bad_card_le_ne A P hdeg F hF i j k hjk

theorem f6BadR_card_le_eq (A : Finset ℕ) (P : Polynomial ℤ) (hdeg : P.natDegree = 3)
    (F : ℕ) (hF : ∀ t : ℤ, 27 * (P.coeff 3) ^ 2 * t - 2 * f6K P ≠ 0 →
      (pairValueFibre A P t).card ≤ F)
    (i j : Fin 4) :
    (f6BadR A P i j j).card ≤ A.card ^ 4 * (9 * A.card + A.card * F) := by
  rw [f6BadR_card_eq A P i j j]
  exact f6Bad_card_le_eq A P hdeg F hF i j

/-- **Every `F6` pattern of the first half costs `N⁴(9N + NF)`.** -/
theorem f6Bad_card_le (A : Finset ℕ) (P : Polynomial ℤ) (hdeg : P.natDegree = 3)
    (F : ℕ) (hF : ∀ t : ℤ, 27 * (P.coeff 3) ^ 2 * t - 2 * f6K P ≠ 0 →
      (pairValueFibre A P t).card ≤ F)
    (i j k : Fin 4) :
    (f6Bad A P i j k).card ≤ A.card ^ 4 * (9 * A.card + A.card * F) := by
  by_cases h : j = k
  · subst h
    exact f6Bad_card_le_eq A P hdeg F hF i j
  · exact f6Bad_card_le_ne A P hdeg F hF i j k h

/-- **Every `F6` pattern of the second (symmetric) half costs `N⁴(9N + NF)`.** -/
theorem f6BadR_card_le (A : Finset ℕ) (P : Polynomial ℤ) (hdeg : P.natDegree = 3)
    (F : ℕ) (hF : ∀ t : ℤ, 27 * (P.coeff 3) ^ 2 * t - 2 * f6K P ≠ 0 →
      (pairValueFibre A P t).card ≤ F)
    (i j k : Fin 4) :
    (f6BadR A P i j k).card ≤ A.card ^ 4 * (9 * A.card + A.card * F) := by
  by_cases h : j = k
  · subst h
    exact f6BadR_card_le_eq A P hdeg F hF i j
  · exact f6BadR_card_le_ne A P hdeg F hF i j k h

/-- **The `F6` row, assembled**: the `128` patterns give `128·N⁴(9N + NF)`. -/
theorem violF6_card_le (A : Finset ℕ) (P : Polynomial ℤ) (hdeg : P.natDegree = 3)
    (F : ℕ) (hF : ∀ t : ℤ, 27 * (P.coeff 3) ^ 2 * t - 2 * f6K P ≠ 0 →
      (pairValueFibre A P t).card ≤ F) :
    (CubicSupport.D8.violF6 A P).card
      ≤ 128 * (A.card ^ 4 * (9 * A.card + A.card * F)) := by
  classical
  have hcard64 : ((Finset.univ.product Finset.univ).product Finset.univ :
      Finset ((Fin 4 × Fin 4) × Fin 4)).card = 64 := by
    simp [Finset.card_product, Fintype.card_prod, Fintype.card_fin]
  have h1 : (∑ t ∈ (Finset.univ.product Finset.univ).product Finset.univ,
        (f6Bad A P t.1.1 t.1.2 t.2).card)
      ≤ 64 * (A.card ^ 4 * (9 * A.card + A.card * F)) := by
    calc ∑ t ∈ (Finset.univ.product Finset.univ).product Finset.univ,
          (f6Bad A P t.1.1 t.1.2 t.2).card
        ≤ ∑ _t ∈ (Finset.univ.product Finset.univ).product Finset.univ,
            (A.card ^ 4 * (9 * A.card + A.card * F)) :=
          Finset.sum_le_sum (fun t _ => f6Bad_card_le A P hdeg F hF t.1.1 t.1.2 t.2)
      _ = ((Finset.univ.product Finset.univ).product Finset.univ).card
            * (A.card ^ 4 * (9 * A.card + A.card * F)) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ = 64 * (A.card ^ 4 * (9 * A.card + A.card * F)) := by rw [hcard64]
  have h2 : (∑ t ∈ (Finset.univ.product Finset.univ).product Finset.univ,
        (f6BadR A P t.1.1 t.1.2 t.2).card)
      ≤ 64 * (A.card ^ 4 * (9 * A.card + A.card * F)) := by
    calc ∑ t ∈ (Finset.univ.product Finset.univ).product Finset.univ,
          (f6BadR A P t.1.1 t.1.2 t.2).card
        ≤ ∑ _t ∈ (Finset.univ.product Finset.univ).product Finset.univ,
            (A.card ^ 4 * (9 * A.card + A.card * F)) :=
          Finset.sum_le_sum (fun t _ => f6BadR_card_le A P hdeg F hF t.1.1 t.1.2 t.2)
      _ = ((Finset.univ.product Finset.univ).product Finset.univ).card
            * (A.card ^ 4 * (9 * A.card + A.card * F)) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ = 64 * (A.card ^ 4 * (9 * A.card + A.card * F)) := by rw [hcard64]
  calc (CubicSupport.D8.violF6 A P).card
      ≤ (∑ t ∈ (Finset.univ.product Finset.univ).product Finset.univ,
            (f6Bad A P t.1.1 t.1.2 t.2).card)
        + (∑ t ∈ (Finset.univ.product Finset.univ).product Finset.univ,
            (f6BadR A P t.1.1 t.1.2 t.2).card) := violF6_card_le_sum A P
    _ ≤ 64 * (A.card ^ 4 * (9 * A.card + A.card * F))
        + 64 * (A.card ^ 4 * (9 * A.card + A.card * F)) := Nat.add_le_add h1 h2
    _ = 128 * (A.card ^ 4 * (9 * A.card + A.card * F)) := by ring

/-- **A cubic is bounded by `B·M³` on `Icc 1 M`.** -/
theorem f6_cubic_abs_le (A : Finset ℕ) (P : Polynomial ℤ) (hdeg : P.natDegree = 3)
    {M : ℕ} (hM1 : 1 ≤ M) (hA : A ⊆ Finset.Icc 1 M) {u : ℕ} (hu : u ∈ A) :
    |Polynomial.eval ((u : ℤ)) P|
      ≤ (|P.coeff 3| + |P.coeff 2| + |P.coeff 1| + |P.coeff 0|) * (M : ℤ) ^ 3 := by
  have hb := hA hu
  have h1 : (1 : ℤ) ≤ (u : ℤ) := by
    have h := (Finset.mem_Icc.mp hb).1
    exact_mod_cast h
  have h2 : (u : ℤ) ≤ (M : ℤ) := by
    have h := (Finset.mem_Icc.mp hb).2
    exact_mod_cast h
  have hM1Z : (1 : ℤ) ≤ (M : ℤ) := by exact_mod_cast hM1
  have hupos : (0 : ℤ) ≤ (u : ℤ) := by linarith
  have hMpos : (0 : ℤ) ≤ (M : ℤ) := by linarith
  have hM2ge : (1 : ℤ) ≤ (M : ℤ) ^ 2 := by
    have hs : (0 : ℤ) ≤ ((M : ℤ) - 1) ^ 2 := sq_nonneg _
    nlinarith [hM1Z, hs]
  have hM3ge : (1 : ℤ) ≤ (M : ℤ) ^ 3 := by
    have hs : (0 : ℤ) ≤ ((M : ℤ) - 1) ^ 2 := sq_nonneg _
    nlinarith [hM1Z, hs]
  have hMM2 : (M : ℤ) ≤ (M : ℤ) ^ 2 := by
    have h : (M : ℤ) ^ 2 = (M : ℤ) * (M : ℤ) := by ring
    rw [h]
    exact le_mul_of_one_le_right hMpos hM1Z
  have hMM3 : (M : ℤ) ≤ (M : ℤ) ^ 3 := by
    have h : (M : ℤ) ^ 3 = (M : ℤ) * (M : ℤ) ^ 2 := by ring
    rw [h]
    exact le_mul_of_one_le_right hMpos hM2ge
  have hpow3 : |(u : ℤ) ^ 3| ≤ (M : ℤ) ^ 3 := by
    rw [abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ hupos h2 3
  have hM23 : (M : ℤ) ^ 2 ≤ (M : ℤ) ^ 3 := by
    have h : (M : ℤ) ^ 3 = (M : ℤ) ^ 2 * (M : ℤ) := by ring
    rw [h]
    exact le_mul_of_one_le_right (by positivity) hM1Z
  have hpow2 : |(u : ℤ) ^ 2| ≤ (M : ℤ) ^ 3 := by
    rw [abs_of_nonneg (by positivity)]
    exact le_trans (pow_le_pow_left₀ hupos h2 2) hM23
  have hpow1 : |(u : ℤ)| ≤ (M : ℤ) ^ 3 := by
    rw [abs_of_nonneg hupos]
    exact le_trans h2 hMM3
  have absadd : ∀ a b : ℤ, |a + b| ≤ |a| + |b| := by
    intro a b
    rw [abs_le]
    exact ⟨by linarith [neg_abs_le a, neg_abs_le b],
      by linarith [le_abs_self a, le_abs_self b]⟩
  rw [cubic_eval_eq P hdeg ((u : ℤ))]
  have t3 : |P.coeff 3 * (u : ℤ) ^ 3| ≤ |P.coeff 3| * (M : ℤ) ^ 3 := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hpow3 (abs_nonneg _)
  have t2 : |P.coeff 2 * (u : ℤ) ^ 2| ≤ |P.coeff 2| * (M : ℤ) ^ 3 := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hpow2 (abs_nonneg _)
  have t1 : |P.coeff 1 * (u : ℤ)| ≤ |P.coeff 1| * (M : ℤ) ^ 3 := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hpow1 (abs_nonneg _)
  have t0 : |P.coeff 0| ≤ |P.coeff 0| * (M : ℤ) ^ 3 :=
    le_mul_of_one_le_right (abs_nonneg _) hM3ge
  have e1 : |P.coeff 3 * (u : ℤ) ^ 3 + P.coeff 2 * (u : ℤ) ^ 2|
      ≤ |P.coeff 3| * (M : ℤ) ^ 3 + |P.coeff 2| * (M : ℤ) ^ 3 := by
    have := absadd (P.coeff 3 * (u : ℤ) ^ 3) (P.coeff 2 * (u : ℤ) ^ 2)
    linarith [this, t3, t2]
  have e2 : |P.coeff 3 * (u : ℤ) ^ 3 + P.coeff 2 * (u : ℤ) ^ 2 + P.coeff 1 * (u : ℤ)|
      ≤ |P.coeff 3| * (M : ℤ) ^ 3 + |P.coeff 2| * (M : ℤ) ^ 3 + |P.coeff 1| * (M : ℤ) ^ 3 := by
    have := absadd (P.coeff 3 * (u : ℤ) ^ 3 + P.coeff 2 * (u : ℤ) ^ 2) (P.coeff 1 * (u : ℤ))
    linarith [this, e1, t1]
  have e3 : |P.coeff 3 * (u : ℤ) ^ 3 + P.coeff 2 * (u : ℤ) ^ 2 + P.coeff 1 * (u : ℤ) + P.coeff 0|
      ≤ |P.coeff 3| * (M : ℤ) ^ 3 + |P.coeff 2| * (M : ℤ) ^ 3 + |P.coeff 1| * (M : ℤ) ^ 3
        + |P.coeff 0| * (M : ℤ) ^ 3 := by
    have := absadd (P.coeff 3 * (u : ℤ) ^ 3 + P.coeff 2 * (u : ℤ) ^ 2 + P.coeff 1 * (u : ℤ))
      (P.coeff 0)
    linarith [this, e2, t0]
  calc |P.coeff 3 * (u : ℤ) ^ 3 + P.coeff 2 * (u : ℤ) ^ 2 + P.coeff 1 * (u : ℤ) + P.coeff 0|
      ≤ |P.coeff 3| * (M : ℤ) ^ 3 + |P.coeff 2| * (M : ℤ) ^ 3 + |P.coeff 1| * (M : ℤ) ^ 3
        + |P.coeff 0| * (M : ℤ) ^ 3 := e3
    _ = (|P.coeff 3| + |P.coeff 2| + |P.coeff 1| + |P.coeff 0|) * (M : ℤ) ^ 3 := by ring

/-- The constant of the `F6` range bound, extracted so the giant sum never enters unification. -/
noncomputable def f6PhiConst (P : Polynomial ℤ) : ℤ :=
  54 * (P.coeff 3) ^ 2 * (|P.coeff 3| + |P.coeff 2| + |P.coeff 1| + |P.coeff 0|) + 2 * |f6K P|

/-- **The range input for the `F6` absorption**: if the pair fibre at `t` is nonempty then `t` is
`P(u) + P(v)` for `u, v ∈ A`, so `|Φ t|` is bounded by `Kc·M³`. This is what makes `4τ(|Φ t|)`
uniform in `M^ε`. -/
theorem f6_pairPhi_abs_le (A : Finset ℕ) (P : Polynomial ℤ) (hdeg : P.natDegree = 3)
    {M : ℕ} (hM1 : 1 ≤ M) (hA : A ⊆ Finset.Icc 1 M) {t : ℤ}
    (ht : (pairValueFibre A P t).Nonempty) :
    |27 * (P.coeff 3) ^ 2 * t - 2 * f6K P| ≤ f6PhiConst P * (M : ℤ) ^ 3 := by
  classical
  obtain ⟨⟨u, v⟩, huv⟩ := ht
  unfold pairValueFibre at huv
  obtain ⟨huvbox, huveq⟩ := Finset.mem_filter.mp huv
  obtain ⟨hu, hv⟩ := Finset.mem_product.mp huvbox
  have hM1Z : (1 : ℤ) ≤ (M : ℤ) := by exact_mod_cast hM1
  have hM3ge : (1 : ℤ) ≤ (M : ℤ) ^ 3 := by
    have hs : (0 : ℤ) ≤ ((M : ℤ) - 1) ^ 2 := sq_nonneg _
    nlinarith [hM1Z, hs]
  have hc3nn : (0 : ℤ) ≤ 27 * (P.coeff 3) ^ 2 := by positivity
  have habs : ∀ a b : ℤ, |a + b| ≤ |a| + |b| := by
    intro a b
    rw [abs_le]
    exact ⟨by linarith [neg_abs_le a, neg_abs_le b],
      by linarith [le_abs_self a, le_abs_self b]⟩
  have hu1 := f6_cubic_abs_le A P hdeg hM1 hA hu
  have hv1 := f6_cubic_abs_le A P hdeg hM1 hA hv
  have htabs : |t|
      ≤ 2 * (|P.coeff 3| + |P.coeff 2| + |P.coeff 1| + |P.coeff 0|) * (M : ℤ) ^ 3 := by
    have h : t = Polynomial.eval ((u : ℤ)) P + Polynomial.eval ((v : ℤ)) P := huveq.symm
    rw [h]
    have hab := habs (Polynomial.eval ((u : ℤ)) P) (Polynomial.eval ((v : ℤ)) P)
    linarith [hab, hu1, hv1]
  have hupper : |27 * (P.coeff 3) ^ 2 * t - 2 * f6K P|
      ≤ 27 * (P.coeff 3) ^ 2 * |t| + 2 * |f6K P| := by
    have := habs (27 * (P.coeff 3) ^ 2 * t) (-(2 * f6K P))
    have h1 : |27 * (P.coeff 3) ^ 2 * t| = 27 * (P.coeff 3) ^ 2 * |t| := by
      rw [abs_mul, abs_of_nonneg hc3nn]
    have h2 : |-(2 * f6K P)| = 2 * |f6K P| := by
      rw [abs_neg, abs_mul]
      norm_num
    rw [h1, h2] at this
    exact this
  have hKc : 27 * (P.coeff 3) ^ 2 * |t| + 2 * |f6K P|
      ≤ (54 * (P.coeff 3) ^ 2
          * (|P.coeff 3| + |P.coeff 2| + |P.coeff 1| + |P.coeff 0|)
          + 2 * |f6K P|) * (M : ℤ) ^ 3 := by
    have hterm : 27 * (P.coeff 3) ^ 2 * |t|
        ≤ 27 * (P.coeff 3) ^ 2
          * (2 * (|P.coeff 3| + |P.coeff 2| + |P.coeff 1| + |P.coeff 0|) * (M : ℤ) ^ 3) :=
      mul_le_mul_of_nonneg_left htabs hc3nn
    have hconst : 2 * |f6K P| ≤ 2 * |f6K P| * (M : ℤ) ^ 3 :=
      le_mul_of_one_le_right (by positivity) hM3ge
    linarith [hterm, hconst]
  rw [f6PhiConst]
  exact le_trans hupper hKc

/-- The `F6` range constant is at least one, so `Kc^(ε/9) ≤ Kc^(ε/3)` applies. -/
theorem f6PhiConst_ge_one (P : Polynomial ℤ) (hdeg : P.natDegree = 3) :
    (1 : ℤ) ≤ f6PhiConst P := by
  have ha3 : P.coeff 3 ≠ 0 := coeff_three_ne_zero hdeg
  rw [f6PhiConst]
  have hBc1 : (1 : ℤ) ≤ (|P.coeff 3| + |P.coeff 2| + |P.coeff 1| + |P.coeff 0|) := by
    have h0 : (1 : ℤ) ≤ |P.coeff 3| := Int.one_le_abs ha3
    have h1 := abs_nonneg (P.coeff 2)
    have h2 := abs_nonneg (P.coeff 1)
    have h3 := abs_nonneg (P.coeff 0)
    linarith
  have hc3 : (1 : ℤ) ≤ P.coeff 3 ^ 2 := by
    have h := Int.one_le_abs ha3
    have hsq : P.coeff 3 ^ 2 = |P.coeff 3| ^ 2 := by rw [sq_abs]
    rw [hsq]
    nlinarith [h]
  have hprod : (1 : ℤ) ≤ P.coeff 3 ^ 2 * (|P.coeff 3| + |P.coeff 2| + |P.coeff 1| + |P.coeff 0|) := by
    calc (1 : ℤ) = 1 * 1 := by ring
      _ ≤ P.coeff 3 ^ 2 * (|P.coeff 3| + |P.coeff 2| + |P.coeff 1| + |P.coeff 0|) :=
          mul_le_mul hc3 hBc1 (by norm_num) (by linarith)
  have hmul54 : (54 : ℤ) ≤ 54 * (P.coeff 3 ^ 2 * (|P.coeff 3| + |P.coeff 2| + |P.coeff 1| + |P.coeff 0|)) := by
    calc (54 : ℤ) = 54 * 1 := by ring
      _ ≤ 54 * (P.coeff 3 ^ 2 * (|P.coeff 3| + |P.coeff 2| + |P.coeff 1| + |P.coeff 0|)) :=
          mul_le_mul_of_nonneg_left hprod (by norm_num)
  have he : 54 * (P.coeff 3 ^ 2 * (|P.coeff 3| + |P.coeff 2| + |P.coeff 1| + |P.coeff 0|))
      = 54 * (P.coeff 3) ^ 2 * (|P.coeff 3| + |P.coeff 2| + |P.coeff 1| + |P.coeff 0|) := by ring
  have h2 : (0 : ℤ) ≤ 2 * |f6K P| := by positivity
  linarith [hmul54, h2, he]

/-- The `τ`-argument of the `F6` pair bound, extracted so that the expanded coefficient sum never
enters unification. -/
noncomputable def f6Phi (P : Polynomial ℤ) (t : ℤ) : ℤ :=
  27 * (P.coeff 3) ^ 2 * t - 2 * f6K P

theorem f6Phi_eq_valueSumArg (P : Polynomial ℤ) (t : ℤ) :
    f6Phi P t = 27 * (P.coeff 3) ^ 2 * t
      - 2 * (27 * (P.coeff 3) ^ 2 * P.coeff 0 + 2 * (P.coeff 2) ^ 3
        - 9 * P.coeff 3 * P.coeff 2 * P.coeff 1) := by
  simp only [f6Phi, f6K]

/-- **The pair bound in `f6Phi` form**, so callers never see the expanded coefficient sum. -/
theorem pairValueFibre_card_le_f6Phi (A : Finset ℕ) (P : Polynomial ℤ) (hdeg : P.natDegree = 3)
    (t : ℤ) (ht : f6Phi P t ≠ 0) :
    (pairValueFibre A P t).card ≤ 4 * (f6Phi P t).natAbs.divisors.card := by
  have harg : f6Phi P t = 27 * (P.coeff 3) ^ 2 * t
      - 2 * (27 * (P.coeff 3) ^ 2 * P.coeff 0 + 2 * (P.coeff 2) ^ 3
        - 9 * P.coeff 3 * P.coeff 2 * P.coeff 1) := f6Phi_eq_valueSumArg P t
  rw [harg] at ht ⊢
  exact pairValueFibre_card_le_valueSum A P hdeg t ht

/-- **The `F6` row is `N5Bound`.** Fourth instance of the `τ` absorption; the new input is
`f6_pairPhi_abs_le`, which turns the fibre range constraint into a uniform `M^ε` bound. -/
theorem violF6_N5Bound (P : Polynomial ℤ) (hdeg : P.natDegree = 3) :
    CubicSupport.D8.N5Bound (fun A => CubicSupport.D8.violF6 A P) := by
  intro ε hε
  obtain ⟨Cτ, hCτpos, hCτ⟩ := tau_le_rpow (ε / 9) (by positivity)
  have hKc1 := f6PhiConst_ge_one P hdeg
  have hKc1R : (1 : ℝ) ≤ (f6PhiConst P : ℝ) := by exact_mod_cast hKc1
  set C1 : ℝ := 4 * Cτ * (f6PhiConst P : ℝ) ^ (ε / 3) with hC1
  refine ⟨128 * C1 + 1280, by positivity, ?_⟩
  intro M hM A hA
  have hM1 : 1 ≤ M := by omega
  have hMR : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
  have hMr : (0 : ℝ) ≤ (M : ℝ) := by positivity
  set F : ℕ := Nat.ceil (C1 * (M : ℝ) ^ ε) with hF
  have hFnn : (0 : ℝ) ≤ C1 * (M : ℝ) ^ ε := by
    rw [hC1]
    positivity
  have hFge : C1 * (M : ℝ) ^ ε ≤ (F : ℝ) := by
    rw [hF]
    exact Nat.le_ceil _
  have hFR : (F : ℝ) ≤ C1 * (M : ℝ) ^ ε + 1 := by
    have h := Nat.ceil_lt_add_one hFnn
    rw [hF]
    linarith
  have hKc0 : (0 : ℝ) ≤ (f6PhiConst P : ℝ) := by linarith
  have hFb : ∀ t : ℤ, f6Phi P t ≠ 0 → (pairValueFibre A P t).card ≤ F := by
    intro t ht
    by_cases hemp : (pairValueFibre A P t).Nonempty
    · have hphi' : |f6Phi P t| ≤ f6PhiConst P * (M : ℤ) ^ 3 :=
        f6_pairPhi_abs_le A P hdeg hM1 hA hemp
      have hcard := pairValueFibre_card_le_f6Phi A P hdeg t ht
      have hpos : 0 < (f6Phi P t).natAbs := by
        rw [Int.natAbs_pos]
        exact ht
      have htau := hCτ _ hpos
      have hcast : (((f6Phi P t).natAbs : ℕ) : ℝ) = ((|f6Phi P t| : ℤ) : ℝ) := by
        have h1 : (((f6Phi P t).natAbs : ℕ) : ℤ) = |f6Phi P t| := Int.natCast_natAbs _
        calc (((f6Phi P t).natAbs : ℕ) : ℝ) = ((((f6Phi P t).natAbs : ℕ) : ℤ) : ℝ) := by
              push_cast
              norm_num
          _ = ((|f6Phi P t| : ℤ) : ℝ) := by rw [h1]
      have hbdd : ((|f6Phi P t| : ℤ) : ℝ) ≤ (f6PhiConst P : ℝ) * (M : ℝ) ^ 3 := by
        have h1 : ((|f6Phi P t| : ℤ) : ℝ)
            ≤ (((f6PhiConst P * (M : ℤ) ^ 3 : ℤ)) : ℝ) := by
          exact_mod_cast hphi'
        have h2 : (((f6PhiConst P * (M : ℤ) ^ 3 : ℤ)) : ℝ)
            = (f6PhiConst P : ℝ) * (M : ℝ) ^ 3 := by
          push_cast
          ring
        linarith [h1, h2]
      have hstep : (((f6Phi P t).natAbs : ℕ) : ℝ) ^ (ε / 9)
          ≤ ((f6PhiConst P : ℝ) * (M : ℝ) ^ 3) ^ (ε / 9) := by
        rw [hcast]
        exact Real.rpow_le_rpow (by positivity) hbdd (by linarith)
      have hmul : ((f6PhiConst P : ℝ) * (M : ℝ) ^ 3) ^ (ε / 9)
          = (f6PhiConst P : ℝ) ^ (ε / 9) * ((M : ℝ) ^ 3) ^ (ε / 9) :=
        Real.mul_rpow (by linarith) (by positivity)
      have hmul2 : ((M : ℝ) ^ 3) ^ (ε / 9) = (M : ℝ) ^ (ε / 3) := by
        rw [← Real.rpow_natCast (M : ℝ) 3, ← Real.rpow_mul hMr]
        congr 1
        ring
      have hsub : (((f6Phi P t).natAbs : ℕ) : ℝ) ^ (ε / 9)
          ≤ (f6PhiConst P : ℝ) ^ (ε / 9) * (M : ℝ) ^ (ε / 3) := by
        calc (((f6Phi P t).natAbs : ℕ) : ℝ) ^ (ε / 9)
            ≤ ((f6PhiConst P : ℝ) * (M : ℝ) ^ 3) ^ (ε / 9) := hstep
          _ = (f6PhiConst P : ℝ) ^ (ε / 9) * ((M : ℝ) ^ 3) ^ (ε / 9) := hmul
          _ = (f6PhiConst P : ℝ) ^ (ε / 9) * (M : ℝ) ^ (ε / 3) := by rw [hmul2]
      have h2r : (f6PhiConst P : ℝ) ^ (ε / 9) ≤ (f6PhiConst P : ℝ) ^ (ε / 3) :=
        Real.rpow_le_rpow_of_exponent_le hKc1R (by linarith)
      have h3r : (M : ℝ) ^ (ε / 3) ≤ (M : ℝ) ^ ε :=
        Real.rpow_le_rpow_of_exponent_le hMR (by linarith)
      have hm3 : (0 : ℝ) ≤ (M : ℝ) ^ (ε / 3) := by positivity
      have hprod2 : (f6PhiConst P : ℝ) ^ (ε / 9) * (M : ℝ) ^ (ε / 3)
          ≤ (f6PhiConst P : ℝ) ^ (ε / 3) * (M : ℝ) ^ ε :=
        mul_le_mul h2r h3r hm3 (Real.rpow_nonneg hKc0 _)
      have hfin : 4 * ((f6Phi P t).natAbs.divisors.card : ℝ) ≤ C1 * (M : ℝ) ^ ε := by
        have h1 : 4 * ((f6Phi P t).natAbs.divisors.card : ℝ)
            ≤ 4 * (Cτ * (((f6Phi P t).natAbs : ℕ) : ℝ) ^ (ε / 9)) := by
          nlinarith [htau]
        have h2 : 4 * (Cτ * (((f6Phi P t).natAbs : ℕ) : ℝ) ^ (ε / 9))
            ≤ 4 * (Cτ * ((f6PhiConst P : ℝ) ^ (ε / 3) * (M : ℝ) ^ ε)) := by
          have hle := mul_le_mul_of_nonneg_left hsub hCτpos.le
          nlinarith [hle, hprod2, hCτpos]
        rw [hC1]
        calc 4 * ((f6Phi P t).natAbs.divisors.card : ℝ)
            ≤ 4 * (Cτ * (((f6Phi P t).natAbs : ℕ) : ℝ) ^ (ε / 9)) := h1
          _ ≤ 4 * (Cτ * ((f6PhiConst P : ℝ) ^ (ε / 3) * (M : ℝ) ^ ε)) := h2
          _ = 4 * Cτ * (f6PhiConst P : ℝ) ^ (ε / 3) * (M : ℝ) ^ ε := by ring
      have hcardR : ((pairValueFibre A P t).card : ℝ)
          ≤ 4 * ((f6Phi P t).natAbs.divisors.card : ℝ) := by
        exact_mod_cast hcard
      have : ((pairValueFibre A P t).card : ℝ) ≤ (F : ℝ) := by linarith [hcardR, hfin, hFge]
      exact_mod_cast this
    · rw [Finset.not_nonempty_iff_eq_empty.mp hemp]
      exact Nat.zero_le _
  have hmain := violF6_card_le A P hdeg F hFb
  have hNR : (0 : ℝ) ≤ (A.card : ℝ) := by positivity
  by_cases hN : A.card = 0
  · have hz : ((CubicSupport.D8.violF6 A P).card : ℝ) ≤ 0 := by
      have h1 := hmain
      have h0 : 128 * (A.card ^ 4 * (9 * A.card + A.card * F)) = 0 := by rw [hN]; ring
      rw [h0] at h1
      exact_mod_cast h1
    have hr : (128 * C1 + 1280) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5 = 0 := by
      rw [hN]
      ring
    linarith
  · have hN1 : (1 : ℝ) ≤ (A.card : ℝ) := by
      have h1 : 1 ≤ A.card := Nat.one_le_iff_ne_zero.mpr hN
      exact_mod_cast h1
    have hpow1 : (1 : ℝ) ≤ (M : ℝ) ^ ε := Real.one_le_rpow hMR hε.le
    have hcast2 : ((CubicSupport.D8.violF6 A P).card : ℝ)
        ≤ ((128 * (A.card ^ 4 * (9 * A.card + A.card * F)) : ℕ) : ℝ) := by
      exact_mod_cast hmain
    have hexp : ((128 * (A.card ^ 4 * (9 * A.card + A.card * F)) : ℕ) : ℝ)
        = 1152 * (A.card : ℝ) ^ 5 + 128 * (A.card : ℝ) ^ 5 * (F : ℝ) := by
      push_cast
      ring
    rw [hexp] at hcast2
    have h5n : (0 : ℝ) ≤ (A.card : ℝ) ^ 5 := pow_nonneg hNR 5
    have t3 : 128 * (A.card : ℝ) ^ 5 * (F : ℝ)
        ≤ 128 * (A.card : ℝ) ^ 5 * (C1 * (M : ℝ) ^ ε) + 128 * (A.card : ℝ) ^ 5 := by
      have h1 : 128 * (A.card : ℝ) ^ 5 * (F : ℝ)
          ≤ 128 * (A.card : ℝ) ^ 5 * (C1 * (M : ℝ) ^ ε + 1) :=
        mul_le_mul_of_nonneg_left hFR (by positivity)
      linarith [h1]
    have hstep1 : 1280 * (A.card : ℝ) ^ 5 ≤ 1280 * ((M : ℝ) ^ ε * (A.card : ℝ) ^ 5) := by
      have hA5M : (A.card : ℝ) ^ 5 ≤ (A.card : ℝ) ^ 5 * (M : ℝ) ^ ε := by
        have h := mul_le_mul_of_nonneg_left hpow1 h5n
        simpa [mul_comm] using h
      linarith [hA5M]
    have hfin2 : 128 * (A.card : ℝ) ^ 5 * (C1 * (M : ℝ) ^ ε) + 1280 * (A.card : ℝ) ^ 5
        ≤ (128 * C1 + 1280) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5 := by
      have he : (128 * C1 + 1280) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5
          = 128 * (A.card : ℝ) ^ 5 * (C1 * (M : ℝ) ^ ε)
            + 1280 * ((M : ℝ) ^ ε * (A.card : ℝ) ^ 5) := by ring
      rw [he]
      linarith [hstep1]
    linarith [hcast2, t3, hfin2]

/-! #### The `F2`/`F3` row: reduction to `144 × 2` patterns

`F23 = F2 ∧ F3`, so `¬F23` splits into `¬F2` and `¬F3`. Each is a cross-side equality of pair sums
(resp. pair square-sums) over pairs of *distinct* coordinates, giving `12 × 12 = 144` index patterns
per half. -/

/-- The index pairs with distinct coordinates. -/
def f23PairIdx : Finset (Fin 4 × Fin 4) :=
  Finset.univ.filter (fun p : Fin 4 × Fin 4 => p.1 ≠ p.2)

theorem f23PairIdx_card : f23PairIdx.card = 12 := by decide

/-- The `(i, j)` index patterns of the `F2`/`F3` row. -/
def f23Idx : Finset ((Fin 4 × Fin 4) × (Fin 4 × Fin 4)) :=
  f23PairIdx.product f23PairIdx

theorem f23Idx_card : f23Idx.card = 144 := by
  unfold f23Idx
  simp [Finset.card_product, f23PairIdx_card]

/-- One `F2` pattern: a cross-side equality of pair sums. -/
noncomputable def f23Bad2 (A : Finset ℕ) (P : Polynomial ℤ) (i j : Fin 4 × Fin 4) :
    Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ)) := by
  classical
  exact (CubicSupport.D8.collisionSet A P).filter (fun q =>
    q.1 i.1 + q.1 i.2 = q.2 j.1 + q.2 j.2)

/-- One `F3` pattern: a cross-side equality of pair square-sums. -/
noncomputable def f23Bad3 (A : Finset ℕ) (P : Polynomial ℤ) (i j : Fin 4 × Fin 4) :
    Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ)) := by
  classical
  exact (CubicSupport.D8.collisionSet A P).filter (fun q =>
    q.1 i.1 ^ 2 + q.1 i.2 ^ 2 = q.2 j.1 ^ 2 + q.2 j.2 ^ 2)

/-- `violF23` is covered by the `144` patterns of each half. -/
theorem violF23_subset_biUnion (A : Finset ℕ) (P : Polynomial ℤ) :
    CubicSupport.D8.violF23 A P ⊆
      (f23Idx.biUnion (fun p => f23Bad2 A P p.1 p.2))
        ∪ (f23Idx.biUnion (fun p => f23Bad3 A P p.1 p.2)) := by
  classical
  intro q hq
  obtain ⟨hqcol, hqnot⟩ := Finset.mem_filter.mp hq
  simp only [CubicSupport.D8.F23, CubicSupport.D8.F2, CubicSupport.D8.F3] at hqnot
  rw [not_and_or] at hqnot
  have hidx : ∀ i j : Fin 4 × Fin 4, i.1 ≠ i.2 → j.1 ≠ j.2 →
      ((i, j) : (Fin 4 × Fin 4) × (Fin 4 × Fin 4)) ∈ f23Idx := by
    intro i j hi hj
    exact Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  rcases hqnot with h | h
  · push_neg at h
    obtain ⟨i, j, hi, hj, heq⟩ := h
    exact Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨(i, j), hidx i j hi hj, Finset.mem_filter.mpr ⟨hqcol, heq⟩⟩)
  · push_neg at h
    obtain ⟨i, j, hi, hj, heq⟩ := h
    exact Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨(i, j), hidx i j hi hj, Finset.mem_filter.mpr ⟨hqcol, heq⟩⟩)

/-- Cardinality form: the two halves contribute `Σ f23Bad2 + Σ f23Bad3`. -/
theorem violF23_card_le_sum (A : Finset ℕ) (P : Polynomial ℤ) :
    (CubicSupport.D8.violF23 A P).card
      ≤ (∑ p ∈ f23Idx, (f23Bad2 A P p.1 p.2).card)
        + (∑ p ∈ f23Idx, (f23Bad3 A P p.1 p.2).card) := by
  refine le_trans (Finset.card_le_card (violF23_subset_biUnion A P)) ?_
  refine le_trans (Finset.card_union_le _ _) ?_
  exact Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le

/-- **Pairs with a fixed ordinary sum are at most `N`**: fixing one coordinate determines the other. -/
theorem pairSum_card_le (A : Finset ℕ) (c : ℤ) :
    ((A ×ˢ A).filter (fun p : ℕ × ℕ => (p.1 : ℤ) + (p.2 : ℤ) = c)).card ≤ A.card := by
  classical
  set S := (A ×ˢ A).filter (fun p : ℕ × ℕ => (p.1 : ℤ) + (p.2 : ℤ) = c) with hS
  have hmaps : ∀ p ∈ S, p.1 ∈ A := by
    intro p hp
    rw [hS] at hp
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
  have hinj : ∀ p ∈ S, ∀ p' ∈ S, p.1 = p'.1 → p = p' := by
    intro p hp p' hp' h
    rw [hS] at hp hp'
    have h1 : (p.1 : ℤ) + (p.2 : ℤ) = c := (Finset.mem_filter.mp hp).2
    have h2 : (p'.1 : ℤ) + (p'.2 : ℤ) = c := (Finset.mem_filter.mp hp').2
    have hcast : ((p.1 : ℕ) : ℤ) = ((p'.1 : ℕ) : ℤ) := by rw [h]
    have h12 : ((p.2 : ℕ) : ℤ) = ((p'.2 : ℕ) : ℤ) := by linarith [h1, h2, hcast]
    have h22 : p.2 = p'.2 := by exact_mod_cast h12
    exact Prod.ext h h22
  exact Finset.card_le_card_of_injOn (fun p => p.1) hmaps hinj

/-- `v ↦ v * v` is injective on `ℕ`. -/
theorem nat_mul_self_injective : ∀ v w : ℕ, v * v = w * w → v = w := by
  intro v w h
  have hc : ((v : ℤ)) * v = ((w : ℤ)) * w := by
    have h2 : ((v * v : ℕ) : ℤ) = ((w * w : ℕ) : ℤ) := by rw [h]
    push_cast at h2
    linarith [h2]
  have hv0 : (0 : ℤ) ≤ (v : ℤ) := by positivity
  have hw0 : (0 : ℤ) ≤ (w : ℤ) := by positivity
  have hfac : (((v : ℤ)) - w) * (((v : ℤ)) + w) = 0 := by nlinarith [hc]
  rcases mul_eq_zero.mp hfac with h' | h'
  · have : (v : ℤ) = (w : ℤ) := by linarith [h']
    exact_mod_cast this
  · have hv : (v : ℤ) = 0 := by linarith [h', hv0, hw0]
    have hw : (w : ℤ) = 0 := by linarith [h', hv0, hw0]
    have hvw : (v : ℤ) = (w : ℤ) := by linarith [hv, hw]
    exact_mod_cast hvw

/-- **Pairs with a fixed sum of squares are at most `N`**, because `v² = c` has at most one solution
in `ℕ`. -/
theorem pairSqSum_card_le (A : Finset ℕ) (c : ℤ) :
    ((A ×ˢ A).filter (fun p : ℕ × ℕ => (p.1 : ℤ) ^ 2 + (p.2 : ℤ) ^ 2 = c)).card ≤ A.card := by
  classical
  set S := (A ×ˢ A).filter (fun p : ℕ × ℕ => (p.1 : ℤ) ^ 2 + (p.2 : ℤ) ^ 2 = c) with hS
  have hmaps : ∀ p ∈ S, p.1 ∈ A := by
    intro p hp
    rw [hS] at hp
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
  have hinj : ∀ p ∈ S, ∀ p' ∈ S, p.1 = p'.1 → p = p' := by
    intro p hp p' hp' h
    rw [hS] at hp hp'
    have h1 : (p.1 : ℤ) ^ 2 + (p.2 : ℤ) ^ 2 = c := (Finset.mem_filter.mp hp).2
    have h2 : (p'.1 : ℤ) ^ 2 + (p'.2 : ℤ) ^ 2 = c := (Finset.mem_filter.mp hp').2
    have hcast : ((p.1 : ℕ) : ℤ) = ((p'.1 : ℕ) : ℤ) := by rw [h]
    have hsq1 : ((p.1 : ℕ) : ℤ) ^ 2 = ((p'.1 : ℕ) : ℤ) ^ 2 := by rw [hcast]
    have hsq : ((p.2 : ℕ) : ℤ) ^ 2 = ((p'.2 : ℕ) : ℤ) ^ 2 := by linarith [h1, h2, hsq1]
    have hsq' : p.2 ^ 2 = p'.2 ^ 2 := by exact_mod_cast hsq
    have h22 : p.2 = p'.2 := by
      have := nat_mul_self_injective p.2 p'.2 (by simpa [pow_two] using hsq')
      exact this
    exact Prod.ext h h22
  exact Finset.card_le_card_of_injOn (fun p => p.1) hmaps hinj

/-- The `F2` degeneracy polynomial in `a`, with `P(a) + P(c − a)` expanded. Note the `a³` term
cancels, so this is only quadratic. -/
noncomputable def f23DegPoly (P : Polynomial ℤ) (c V : ℤ) : Polynomial ℤ :=
  Polynomial.C (-(54 * (P.coeff 3) ^ 2 * P.coeff 2) - 81 * (P.coeff 3) ^ 3 * c)
      * Polynomial.X ^ 2
    + Polynomial.C (27 * (P.coeff 3) ^ 2
        * (3 * P.coeff 3 * c ^ 2 + 2 * P.coeff 2 * c)) * Polynomial.X
    + Polynomial.C (27 * (P.coeff 3) ^ 2
        * (V - 2 * P.coeff 0 - P.coeff 3 * c ^ 3 - P.coeff 2 * c ^ 2 - P.coeff 1 * c)
        - 2 * f6K P)

theorem f23DegPoly_eval (P : Polynomial ℤ) (hdeg : P.natDegree = 3) (c V a : ℤ) :
    (f23DegPoly P c V).eval a
      = 27 * (P.coeff 3) ^ 2
          * (V - Polynomial.eval a P - Polynomial.eval (c - a) P) - 2 * f6K P := by
  unfold f23DegPoly
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X]
  rw [cubic_eval_eq P hdeg a, cubic_eval_eq P hdeg (c - a)]
  ring

theorem f23DegPoly_coeff_two (P : Polynomial ℤ) (c V : ℤ) :
    (f23DegPoly P c V).coeff 2
      = -(54 * (P.coeff 3) ^ 2 * P.coeff 2) - 81 * (P.coeff 3) ^ 3 * c := by
  unfold f23DegPoly
  rw [Polynomial.coeff_add, Polynomial.coeff_add,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_C_mul, Polynomial.coeff_X,
    Polynomial.coeff_C]
  norm_num

theorem f23DegPoly_natDegree_le (P : Polynomial ℤ) (c V : ℤ) :
    (f23DegPoly P c V).natDegree ≤ 2 := by
  unfold f23DegPoly
  compute_degree

theorem f23DegPoly_ne_zero (P : Polynomial ℤ) (hdeg : P.natDegree = 3) (c V : ℤ)
    (hc : 2 * P.coeff 2 + 3 * P.coeff 3 * c ≠ 0) :
    f23DegPoly P c V ≠ 0 := by
  intro h
  have ha3 : P.coeff 3 ≠ 0 := coeff_three_ne_zero hdeg
  have h2 : (f23DegPoly P c V).coeff 2 = 0 := by rw [h]; simp
  rw [f23DegPoly_coeff_two] at h2
  have hfac : -(27 * (P.coeff 3) ^ 2) * (2 * P.coeff 2 + 3 * P.coeff 3 * c) = 0 := by
    linarith [h2]
  rcases mul_eq_zero.mp hfac with hz | hz
  · have hsq : P.coeff 3 ^ 2 = 0 := by linarith [hz]
    have hz3 : P.coeff 3 = 0 := by
      have hcube : P.coeff 3 ^ 2 = P.coeff 3 * P.coeff 3 := by ring
      rw [hcube] at hsq
      rcases mul_eq_zero.mp hsq with h' | h'
      · exact h'
      · exact h'
    exact ha3 hz3
  · exact hc hz

/-- **At most three `a` are degenerate for `F2`**: the condition is quadratic in `a`, provided the
quadratic coefficient `−(54a₃²a₂ + 81a₃³c)` does not vanish. -/
theorem f23_deg_count_le_three (A : Finset ℕ) (P : Polynomial ℤ) (hdeg : P.natDegree = 3)
    (c V : ℤ) (hc : 2 * P.coeff 2 + 3 * P.coeff 3 * c ≠ 0) :
    (A.filter (fun a : ℕ =>
      27 * (P.coeff 3) ^ 2
        * (V - Polynomial.eval ((a : ℤ)) P - Polynomial.eval (c - (a : ℤ)) P)
        - 2 * f6K P = 0)).card ≤ 3 := by
  classical
  rw [card_filter_nat_eq_card_filter A (fun z : ℤ =>
    27 * (P.coeff 3) ^ 2 * (V - Polynomial.eval z P - Polynomial.eval (c - z) P)
      - 2 * f6K P = 0)]
  have hset : (castA A).filter (fun z : ℤ =>
      27 * (P.coeff 3) ^ 2 * (V - Polynomial.eval z P - Polynomial.eval (c - z) P)
        - 2 * f6K P = 0)
      = (castA A).filter (fun z : ℤ => (f23DegPoly P c V).eval z = 0) := by
    apply Finset.filter_congr
    intro z _
    rw [f23DegPoly_eval P hdeg]
  rw [hset]
  refine le_trans (int_roots_card_le_natDegree _ (f23DegPoly_ne_zero P hdeg c V hc) (castA A)) ?_
  exact le_trans (f23DegPoly_natDegree_le P c V) (by norm_num)

/-- **Fixing the sum of two coordinates leaves at most `N³`**: the other two coordinates are free and
one of the constrained pair determines the other. -/
theorem f23_fixed_pair_sum_card_le (A : Finset ℕ) (i1 i2 : Fin 4) (hi : i1 ≠ i2) (c : ℤ) :
    ((CubicSupport.D8.boxN A).filter
      (fun x : Fin 4 → ℕ => (x i1 : ℤ) + (x i2 : ℤ) = c)).card ≤ A.card ^ 3 := by
  classical
  obtain ⟨p, q, hpq, hpi1, hpi2, hqi1, hqi2⟩ := exists_otherPair i1 i2 hi
  have hcover := f6_otherPair_cover i1 i2 p q hi hpq hpi1 hpi2 hqi1 hqi2
  set S := (CubicSupport.D8.boxN A).filter
    (fun x : Fin 4 → ℕ => (x i1 : ℤ) + (x i2 : ℤ) = c) with hS
  have hmaps : ∀ x ∈ S, ((x p, x q), x i1) ∈ (((A ×ˢ A) ×ˢ A) : Finset ((ℕ × ℕ) × ℕ)) := by
    intro x hx
    rw [hS] at hx
    obtain ⟨hxbox, -⟩ := Finset.mem_filter.mp hx
    have hxA : ∀ m : Fin 4, x m ∈ A := fun m => Fintype.mem_piFinset.mp hxbox m
    exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hxA p, hxA q⟩, hxA i1⟩
  have hinj : ∀ x ∈ S, ∀ y ∈ S, ((x p, x q), x i1) = ((y p, y q), y i1) → x = y := by
    intro x hx y hy h
    rw [hS] at hx hy
    obtain ⟨-, hxeq⟩ := Finset.mem_filter.mp hx
    obtain ⟨-, hyeq⟩ := Finset.mem_filter.mp hy
    have hp1 : x p = y p := by
      have := congrArg (fun z : (ℕ × ℕ) × ℕ => z.1.1) h
      simpa using this
    have hq1 : x q = y q := by
      have := congrArg (fun z : (ℕ × ℕ) × ℕ => z.1.2) h
      simpa using this
    have hi1' : x i1 = y i1 := by
      have := congrArg (fun z : (ℕ × ℕ) × ℕ => z.2) h
      simpa using this
    have hi2' : x i2 = y i2 := by
      have hc1 : ((x i1 : ℕ) : ℤ) = ((y i1 : ℕ) : ℤ) := by rw [hi1']
      have h2 : ((x i2 : ℕ) : ℤ) = ((y i2 : ℕ) : ℤ) := by linarith [hxeq, hyeq, hc1]
      exact_mod_cast h2
    funext m
    rcases hcover m with h' | h' | h' | h'
    · rw [h']; exact hi1'
    · rw [h']; exact hi2'
    · rw [h']; exact hp1
    · rw [h']; exact hq1
  refine le_trans (Finset.card_le_card_of_injOn (fun x => ((x p, x q), x i1)) hmaps hinj) ?_
  have hcard : ((((A ×ˢ A) ×ˢ A) : Finset ((ℕ × ℕ) × ℕ)).card) = A.card ^ 3 := by
    simp only [Finset.card_product]
    ring
  rw [hcard]

/-- **Fixing a nonzero multiple of the sum of two coordinates leaves at most `N³`.** This covers both
`x i1 + x i2 = c` and the degenerate condition `3a₃(x i1 + x i2) + 2a₂ = 0`. -/
theorem f23_fixed_linear_card_le (A : Finset ℕ) (i1 i2 : Fin 4) (hi : i1 ≠ i2)
    (k d : ℤ) (hk : k ≠ 0) :
    ((CubicSupport.D8.boxN A).filter
      (fun x : Fin 4 → ℕ => k * ((x i1 : ℤ) + (x i2 : ℤ)) + d = 0)).card ≤ A.card ^ 3 := by
  classical
  obtain ⟨p, q, hpq, hpi1, hpi2, hqi1, hqi2⟩ := exists_otherPair i1 i2 hi
  have hcover := f6_otherPair_cover i1 i2 p q hi hpq hpi1 hpi2 hqi1 hqi2
  set S := (CubicSupport.D8.boxN A).filter
    (fun x : Fin 4 → ℕ => k * ((x i1 : ℤ) + (x i2 : ℤ)) + d = 0) with hS
  have hmaps : ∀ x ∈ S, ((x p, x q), x i1) ∈ (((A ×ˢ A) ×ˢ A) : Finset ((ℕ × ℕ) × ℕ)) := by
    intro x hx
    rw [hS] at hx
    obtain ⟨hxbox, -⟩ := Finset.mem_filter.mp hx
    have hxA : ∀ m : Fin 4, x m ∈ A := fun m => Fintype.mem_piFinset.mp hxbox m
    exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hxA p, hxA q⟩, hxA i1⟩
  have hinj : ∀ x ∈ S, ∀ y ∈ S, ((x p, x q), x i1) = ((y p, y q), y i1) → x = y := by
    intro x hx y hy h
    rw [hS] at hx hy
    obtain ⟨-, hxeq⟩ := Finset.mem_filter.mp hx
    obtain ⟨-, hyeq⟩ := Finset.mem_filter.mp hy
    have hp1 : x p = y p := by
      have := congrArg (fun z : (ℕ × ℕ) × ℕ => z.1.1) h
      simpa using this
    have hq1 : x q = y q := by
      have := congrArg (fun z : (ℕ × ℕ) × ℕ => z.1.2) h
      simpa using this
    have hi1' : x i1 = y i1 := by
      have := congrArg (fun z : (ℕ × ℕ) × ℕ => z.2) h
      simpa using this
    have hi2' : x i2 = y i2 := by
      have hc1 : ((x i1 : ℕ) : ℤ) = ((y i1 : ℕ) : ℤ) := by rw [hi1']
      have e1 : k * ((x i1 : ℕ) : ℤ) + k * ((x i2 : ℕ) : ℤ) + d = 0 := by
        have h := hxeq
        ring_nf at h
        exact h
      have e2 : k * ((y i1 : ℕ) : ℤ) + k * ((y i2 : ℕ) : ℤ) + d = 0 := by
        have h := hyeq
        ring_nf at h
        exact h
      have hk1 : k * ((x i1 : ℕ) : ℤ) = k * ((y i1 : ℕ) : ℤ) := by rw [hc1]
      have hsub : k * ((x i2 : ℕ) : ℤ) - k * ((y i2 : ℕ) : ℤ) = 0 := by
        linarith [e1, e2, hk1]
      have hprod : k * (((x i2 : ℕ) : ℤ) - ((y i2 : ℕ) : ℤ)) = 0 := by
        calc k * (((x i2 : ℕ) : ℤ) - ((y i2 : ℕ) : ℤ))
            = k * ((x i2 : ℕ) : ℤ) - k * ((y i2 : ℕ) : ℤ) := by ring
          _ = 0 := hsub
      rcases mul_eq_zero.mp hprod with h' | h'
      · exact absurd h' hk
      · have h2 : ((x i2 : ℕ) : ℤ) = ((y i2 : ℕ) : ℤ) := by linarith [h']
        exact_mod_cast h2
    funext m
    rcases hcover m with h' | h' | h' | h'
    · rw [h']; exact hi1'
    · rw [h']; exact hi2'
    · rw [h']; exact hp1
    · rw [h']; exact hq1
  refine le_trans (Finset.card_le_card_of_injOn (fun x => ((x p, x q), x i1)) hmaps hinj) ?_
  have hcard : ((((A ×ˢ A) ×ˢ A) : Finset ((ℕ × ℕ) × ℕ)).card) = A.card ^ 3 := by
    simp only [Finset.card_product]
    ring
  rw [hcard]

/-- **The `F2` degenerate `x`-layer**: at most `N³` starting tuples have `3a₃(x i1 + x i2) + 2a₂ = 0`,
i.e. put the pair sum at the inflection point where the `F2` degeneracy polynomial collapses. -/
theorem f23_bad_x_card_le (A : Finset ℕ) (P : Polynomial ℤ) (hdeg : P.natDegree = 3)
    (i1 i2 : Fin 4) (hi : i1 ≠ i2) :
    ((CubicSupport.D8.boxN A).filter
      (fun x : Fin 4 → ℕ =>
        3 * P.coeff 3 * ((x i1 : ℤ) + (x i2 : ℤ)) + 2 * P.coeff 2 = 0)).card
      ≤ A.card ^ 3 :=
  f23_fixed_linear_card_le A i1 i2 hi (3 * P.coeff 3) (2 * P.coeff 2) (by
    intro h
    have ha3 : P.coeff 3 ≠ 0 := coeff_three_ne_zero hdeg
    have h3 : 3 * P.coeff 3 = 0 := by linarith [h]
    rcases mul_eq_zero.mp h3 with h' | h'
    · norm_num at h'
    · exact ha3 h')

/-- **The `F2` fibre over a non-degenerate `x` is at most `9N + NF`.** Here `c = x i1 + x i2` is the
prescribed pair sum; fixing `y j.1 = u` determines `y j.2 = c − u` and leaves a pair with a pinned
`P`-sum. At most three `u` are degenerate (the degeneracy polynomial is quadratic, `f23DegPoly`). -/
theorem f23Bad2_fibre_card_le (A : Finset ℕ) (P : Polynomial ℤ) (hdeg : P.natDegree = 3)
    (F : ℕ) (hF : ∀ t : ℤ, f6Phi P t ≠ 0 → (pairValueFibre A P t).card ≤ F)
    (i j : Fin 4 × Fin 4) (hi : i.1 ≠ i.2) (hj : j.1 ≠ j.2) (x : Fin 4 → ℕ)
    (hc : 2 * P.coeff 2 + 3 * P.coeff 3 * ((x i.1 : ℤ) + (x i.2 : ℤ)) ≠ 0) :
    ((f23Bad2 A P i j).filter (fun q => q.1 = x)).card ≤ 9 * A.card + A.card * F := by
  classical
  obtain ⟨p, q, hpq, hpj1, hpj2, hqj1, hqj2⟩ := exists_otherPair j.1 j.2 hj
  have hcover := f6_otherPair_cover j.1 j.2 p q hj hpq hpj1 hpj2 hqj1 hqj2
  set T : ℤ := (x i.1 : ℤ) + (x i.2 : ℤ) with hT
  set V : ℤ := ∑ m, Polynomial.eval ((x m : ℤ)) P with hV
  set Sx := (f23Bad2 A P i j).filter (fun z => z.1 = x) with hSx
  have hmapsTo : ∀ z ∈ Sx, z.2 j.1 ∈ A := by
    intro z hz
    rw [hSx] at hz
    obtain ⟨hzB, -⟩ := Finset.mem_filter.mp hz
    obtain ⟨hzcol, -⟩ := Finset.mem_filter.mp hzB
    exact Fintype.mem_piFinset.mp (Finset.mem_product.mp (Finset.mem_filter.mp hzcol).1).2 j.1
  rw [Finset.card_eq_sum_card_fiberwise hmapsTo]
  have hslice : ∀ u ∈ A,
      (Sx.filter (fun z => z.2 j.1 = u)).card
        ≤ (pairValueFibre A P (V - Polynomial.eval ((u : ℤ)) P
            - Polynomial.eval (T - (u : ℤ)) P)).card := by
    intro u _
    have hmemOn : ∀ z ∈ Sx.filter (fun z => z.2 j.1 = u),
        (z.2 p, z.2 q) ∈ pairValueFibre A P (V - Polynomial.eval ((u : ℤ)) P
          - Polynomial.eval (T - (u : ℤ)) P) := by
      intro z hz
      obtain ⟨hzS, hzj1⟩ := Finset.mem_filter.mp hz
      rw [hSx] at hzS
      obtain ⟨hzB, hzx⟩ := Finset.mem_filter.mp hzS
      obtain ⟨hzcol, hzeq⟩ := Finset.mem_filter.mp hzB
      obtain ⟨-, hzF0⟩ := Finset.mem_filter.mp hzcol
      have hzbox : z.2 ∈ CubicSupport.D8.boxN A :=
        (Finset.mem_product.mp (Finset.mem_filter.mp hzcol).1).2
      have hzA : ∀ m : Fin 4, z.2 m ∈ A := fun m => Fintype.mem_piFinset.mp hzbox m
      have hF0 : (∑ m : Fin 4, Polynomial.eval ((z.2 m : ℤ)) P) = V := by
        have h1 : (∑ m : Fin 4, Polynomial.eval ((z.1 m : ℤ)) P)
            = (∑ m : Fin 4, Polynomial.eval ((z.2 m : ℤ)) P) := by
          simpa [CubicSupport.D8.F0, CubicSupport.D8.psum] using hzF0
        have h2 : (∑ m : Fin 4, Polynomial.eval ((z.1 m : ℤ)) P) = V := by
          rw [hzx]
        linarith [h1, h2]
      -- the F2 equation pins `y j.2`
      have hzkv : Polynomial.eval ((z.2 j.2 : ℕ) : ℤ) P
          = Polynomial.eval (T - (u : ℤ)) P := by
        have h1 : ((z.2 j.1 : ℕ) : ℤ) = ((u : ℕ) : ℤ) := by rw [hzj1]
        have h2 : (((z.1 i.1 : ℕ) : ℤ) + ((z.1 i.2 : ℕ) : ℤ))
            = ((z.2 j.1 : ℕ) : ℤ) + ((z.2 j.2 : ℕ) : ℤ) := by exact_mod_cast hzeq
        rw [hzx] at h2
        have h3 : ((z.2 j.2 : ℕ) : ℤ) = T - (u : ℤ) := by
          rw [hT]
          rw [h1] at h2
          linarith [h2]
        rw [h3]
      have herase1 : (∑ m ∈ ((Finset.univ : Finset (Fin 4)).erase j.1),
          Polynomial.eval ((z.2 m : ℤ)) P) = V - Polynomial.eval ((u : ℤ)) P := by
        have h := Finset.sum_erase_add (Finset.univ : Finset (Fin 4))
          (fun m => Polynomial.eval ((z.2 m : ℤ)) P) (Finset.mem_univ j.1)
        rw [hF0] at h
        rw [show Polynomial.eval ((z.2 j.1 : ℤ)) P = Polynomial.eval ((u : ℤ)) P by rw [hzj1]] at h
        linarith [h]
      have hkj : j.2 ∈ (Finset.univ : Finset (Fin 4)).erase j.1 := by
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        exact hj.symm
      have herase2 : (∑ m ∈ (((Finset.univ : Finset (Fin 4)).erase j.1).erase j.2),
          Polynomial.eval ((z.2 m : ℤ)) P)
          = V - Polynomial.eval ((u : ℤ)) P - Polynomial.eval (T - (u : ℤ)) P := by
        have h := Finset.sum_erase_add ((Finset.univ : Finset (Fin 4)).erase j.1)
          (fun m => Polynomial.eval ((z.2 m : ℤ)) P) hkj
        rw [herase1] at h
        rw [hzkv] at h
        linarith [h]
      have hset2 : (((Finset.univ : Finset (Fin 4)).erase j.1).erase j.2)
          = ({p, q} : Finset (Fin 4)) := by
        ext m
        simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_univ, and_true, true_and]
        constructor
        · rintro ⟨hmj2, hmj1⟩
          rcases hcover m with h' | h' | h' | h'
          · exact absurd h' hmj1
          · exact absurd h' hmj2
          · exact Or.inl h'
          · exact Or.inr h'
        · rintro (rfl | rfl)
          · exact ⟨hpj2, hpj1⟩
          · exact ⟨hqj2, hqj1⟩
      have hpair : Polynomial.eval ((z.2 p : ℤ)) P + Polynomial.eval ((z.2 q : ℤ)) P
          = V - Polynomial.eval ((u : ℤ)) P - Polynomial.eval (T - (u : ℤ)) P := by
        have h := herase2
        rw [hset2, Finset.sum_pair hpq] at h
        linarith [h]
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hzA p, hzA q⟩, hpair⟩
    have hinjOn : ∀ z ∈ Sx.filter (fun z => z.2 j.1 = u),
        ∀ z' ∈ Sx.filter (fun z => z.2 j.1 = u),
        (z.2 p, z.2 q) = (z'.2 p, z'.2 q) → z = z' := by
      intro z hz z' hz' hpair
      have hzB : z ∈ f23Bad2 A P i j := (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1
      have hzB' : z' ∈ f23Bad2 A P i j := (Finset.mem_filter.mp (Finset.mem_filter.mp hz').1).1
      have hx1 : z.1 = z'.1 := by
        rw [(Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2,
          (Finset.mem_filter.mp (Finset.mem_filter.mp hz').1).2]
      have hz1 : z.2 j.1 = z'.2 j.1 := by
        rw [(Finset.mem_filter.mp hz).2, (Finset.mem_filter.mp hz').2]
      obtain ⟨-, hzeq⟩ := Finset.mem_filter.mp hzB
      obtain ⟨-, hz'eq⟩ := Finset.mem_filter.mp hzB'
      have hz2 : z.2 j.2 = z'.2 j.2 := by
        have hs : ((z.1 i.1 : ℤ) + (z.1 i.2 : ℤ)) = ((z'.1 i.1 : ℤ) + (z'.1 i.2 : ℤ)) := by
          rw [hx1]
        have hc1 : ((z.2 j.1 : ℕ) : ℤ) = ((z'.2 j.1 : ℕ) : ℤ) := by rw [hz1]
        have heq1 : (((z.1 i.1 : ℕ) : ℤ) + ((z.1 i.2 : ℕ) : ℤ))
            = ((z.2 j.1 : ℕ) : ℤ) + ((z.2 j.2 : ℕ) : ℤ) := by exact_mod_cast hzeq
        have heq2 : (((z'.1 i.1 : ℕ) : ℤ) + ((z'.1 i.2 : ℕ) : ℤ))
            = ((z'.2 j.1 : ℕ) : ℤ) + ((z'.2 j.2 : ℕ) : ℤ) := by
          exact_mod_cast hz'eq
        have hkey : ((z.2 j.1 : ℕ) : ℤ) + ((z.2 j.2 : ℕ) : ℤ)
            = ((z'.2 j.1 : ℕ) : ℤ) + ((z'.2 j.2 : ℕ) : ℤ) := by
          rw [← heq1, ← heq2]
          exact hs
        have h' : ((z.2 j.2 : ℕ) : ℤ) = ((z'.2 j.2 : ℕ) : ℤ) := by linarith [hkey, hc1]
        exact_mod_cast h'
      have hp1 : z.2 p = z'.2 p := by
        have := congrArg Prod.fst hpair
        simpa using this
      have hq1 : z.2 q = z'.2 q := by
        have := congrArg Prod.snd hpair
        simpa using this
      have hy : z.2 = z'.2 := by
        funext m
        rcases hcover m with h' | h' | h' | h'
        · rw [h']; exact hz1
        · rw [h']; exact hz2
        · rw [h']; exact hp1
        · rw [h']; exact hq1
      exact Prod.ext hx1 hy
    exact Finset.card_le_card_of_injOn (fun z => (z.2 p, z.2 q)) hmemOn hinjOn
  -- split the `u`-sum by degeneracy
  set Dg : Finset ℕ := A.filter (fun a : ℕ =>
    27 * (P.coeff 3) ^ 2
      * (V - Polynomial.eval ((a : ℤ)) P - Polynomial.eval (T - (a : ℤ)) P)
      - 2 * f6K P = 0) with hDg
  have hDgc : Dg.card ≤ 3 := f23_deg_count_le_three A P hdeg T V (by rw [hT]; exact hc)
  have hunion : A = Dg ∪ A.filter (fun a : ℕ =>
      ¬ (27 * (P.coeff 3) ^ 2
        * (V - Polynomial.eval ((a : ℤ)) P - Polynomial.eval (T - (a : ℤ)) P)
        - 2 * f6K P = 0)) := by
    rw [hDg]
    ext a
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  have hdisj : Disjoint Dg (A.filter (fun a : ℕ =>
      ¬ (27 * (P.coeff 3) ^ 2
        * (V - Polynomial.eval ((a : ℤ)) P - Polynomial.eval (T - (a : ℤ)) P)
        - 2 * f6K P = 0))) := by
    rw [Finset.disjoint_left]
    intro a h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  calc ∑ u ∈ A, (Sx.filter (fun z => z.2 j.1 = u)).card
      ≤ ∑ u ∈ A, (pairValueFibre A P (V - Polynomial.eval ((u : ℤ)) P
          - Polynomial.eval (T - (u : ℤ)) P)).card := Finset.sum_le_sum hslice
    _ = ∑ u ∈ Dg, (pairValueFibre A P (V - Polynomial.eval ((u : ℤ)) P
            - Polynomial.eval (T - (u : ℤ)) P)).card
          + ∑ u ∈ A.filter (fun a : ℕ =>
              ¬ (27 * (P.coeff 3) ^ 2
                * (V - Polynomial.eval ((a : ℤ)) P - Polynomial.eval (T - (a : ℤ)) P)
                - 2 * f6K P = 0)),
              (pairValueFibre A P (V - Polynomial.eval ((u : ℤ)) P
                - Polynomial.eval (T - (u : ℤ)) P)).card := by
        rw [← Finset.sum_union hdisj, ← hunion]
    _ ≤ ∑ _u ∈ Dg, (3 * A.card)
          + ∑ _u ∈ A.filter (fun a : ℕ =>
              ¬ (27 * (P.coeff 3) ^ 2
                * (V - Polynomial.eval ((a : ℤ)) P - Polynomial.eval (T - (a : ℤ)) P)
                - 2 * f6K P = 0)), F := by
        refine Nat.add_le_add ?_ ?_
        · refine Finset.sum_le_sum (fun u _ => ?_)
          exact pairValueFibre_card_le_three_mul A P hdeg _
        · refine Finset.sum_le_sum (fun u hu => ?_)
          refine hF _ ?_
          exact (Finset.mem_filter.mp hu).2
    _ = Dg.card * (3 * A.card) + (A.filter (fun a : ℕ =>
            ¬ (27 * (P.coeff 3) ^ 2
              * (V - Polynomial.eval ((a : ℤ)) P - Polynomial.eval (T - (a : ℤ)) P)
              - 2 * f6K P = 0))).card * F := by
        rw [Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
    _ ≤ 3 * (3 * A.card) + A.card * F := by
        have h2 : (A.filter (fun a : ℕ =>
            ¬ (27 * (P.coeff 3) ^ 2
              * (V - Polynomial.eval ((a : ℤ)) P - Polynomial.eval (T - (a : ℤ)) P)
              - 2 * f6K P = 0))).card ≤ A.card :=
          Finset.card_le_card (Finset.filter_subset _ _)
        have h3 : (3 * A.card) ≥ 0 := Nat.zero_le _
        nlinarith [hDgc, h2, h3]
    _ = 9 * A.card + A.card * F := by ring

/-- **The `F2` fibre over a degenerate `x` is at most `3N²`.** No degeneracy split is needed here:
every pair fibre costs at most `3N` and there are at most `N` choices for `y j.1`. -/
theorem f23Bad2_fibre_card_le_bad (A : Finset ℕ) (P : Polynomial ℤ) (hdeg : P.natDegree = 3)
    (i j : Fin 4 × Fin 4) (hi : i.1 ≠ i.2) (hj : j.1 ≠ j.2) (x : Fin 4 → ℕ) :
    ((f23Bad2 A P i j).filter (fun q => q.1 = x)).card ≤ 3 * A.card ^ 2 := by
  classical
  obtain ⟨p, q, hpq, hpj1, hpj2, hqj1, hqj2⟩ := exists_otherPair j.1 j.2 hj
  have hcover := f6_otherPair_cover j.1 j.2 p q hj hpq hpj1 hpj2 hqj1 hqj2
  set T : ℤ := (x i.1 : ℤ) + (x i.2 : ℤ) with hT
  set V : ℤ := ∑ m, Polynomial.eval ((x m : ℤ)) P with hV
  set Sx := (f23Bad2 A P i j).filter (fun z => z.1 = x) with hSx
  have hmapsTo : ∀ z ∈ Sx, z.2 j.1 ∈ A := by
    intro z hz
    rw [hSx] at hz
    obtain ⟨hzB, -⟩ := Finset.mem_filter.mp hz
    obtain ⟨hzcol, -⟩ := Finset.mem_filter.mp hzB
    exact Fintype.mem_piFinset.mp (Finset.mem_product.mp (Finset.mem_filter.mp hzcol).1).2 j.1
  rw [Finset.card_eq_sum_card_fiberwise hmapsTo]
  have hslice : ∀ u ∈ A,
      (Sx.filter (fun z => z.2 j.1 = u)).card
        ≤ (pairValueFibre A P (V - Polynomial.eval ((u : ℤ)) P
            - Polynomial.eval (T - (u : ℤ)) P)).card := by
    intro u _
    have hmemOn : ∀ z ∈ Sx.filter (fun z => z.2 j.1 = u),
        (z.2 p, z.2 q) ∈ pairValueFibre A P (V - Polynomial.eval ((u : ℤ)) P
          - Polynomial.eval (T - (u : ℤ)) P) := by
      intro z hz
      obtain ⟨hzS, hzj1⟩ := Finset.mem_filter.mp hz
      rw [hSx] at hzS
      obtain ⟨hzB, hzx⟩ := Finset.mem_filter.mp hzS
      obtain ⟨hzcol, hzeq⟩ := Finset.mem_filter.mp hzB
      obtain ⟨-, hzF0⟩ := Finset.mem_filter.mp hzcol
      have hzbox : z.2 ∈ CubicSupport.D8.boxN A :=
        (Finset.mem_product.mp (Finset.mem_filter.mp hzcol).1).2
      have hzA : ∀ m : Fin 4, z.2 m ∈ A := fun m => Fintype.mem_piFinset.mp hzbox m
      have hF0 : (∑ m : Fin 4, Polynomial.eval ((z.2 m : ℤ)) P) = V := by
        have h1 : (∑ m : Fin 4, Polynomial.eval ((z.1 m : ℤ)) P)
            = (∑ m : Fin 4, Polynomial.eval ((z.2 m : ℤ)) P) := by
          simpa [CubicSupport.D8.F0, CubicSupport.D8.psum] using hzF0
        have h2 : (∑ m : Fin 4, Polynomial.eval ((z.1 m : ℤ)) P) = V := by
          rw [hzx]
        linarith [h1, h2]
      have hzkv : Polynomial.eval ((z.2 j.2 : ℕ) : ℤ) P
          = Polynomial.eval (T - (u : ℤ)) P := by
        have h1 : ((z.2 j.1 : ℕ) : ℤ) = ((u : ℕ) : ℤ) := by rw [hzj1]
        have h2 : (((z.1 i.1 : ℕ) : ℤ) + ((z.1 i.2 : ℕ) : ℤ))
            = ((z.2 j.1 : ℕ) : ℤ) + ((z.2 j.2 : ℕ) : ℤ) := by exact_mod_cast hzeq
        rw [hzx] at h2
        have h3 : ((z.2 j.2 : ℕ) : ℤ) = T - (u : ℤ) := by
          rw [hT]
          rw [h1] at h2
          linarith [h2]
        rw [h3]
      have herase1 : (∑ m ∈ ((Finset.univ : Finset (Fin 4)).erase j.1),
          Polynomial.eval ((z.2 m : ℤ)) P) = V - Polynomial.eval ((u : ℤ)) P := by
        have h := Finset.sum_erase_add (Finset.univ : Finset (Fin 4))
          (fun m => Polynomial.eval ((z.2 m : ℤ)) P) (Finset.mem_univ j.1)
        rw [hF0] at h
        rw [show Polynomial.eval ((z.2 j.1 : ℤ)) P = Polynomial.eval ((u : ℤ)) P by rw [hzj1]] at h
        linarith [h]
      have hkj : j.2 ∈ (Finset.univ : Finset (Fin 4)).erase j.1 := by
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        exact hj.symm
      have herase2 : (∑ m ∈ (((Finset.univ : Finset (Fin 4)).erase j.1).erase j.2),
          Polynomial.eval ((z.2 m : ℤ)) P)
          = V - Polynomial.eval ((u : ℤ)) P - Polynomial.eval (T - (u : ℤ)) P := by
        have h := Finset.sum_erase_add ((Finset.univ : Finset (Fin 4)).erase j.1)
          (fun m => Polynomial.eval ((z.2 m : ℤ)) P) hkj
        rw [herase1] at h
        rw [hzkv] at h
        linarith [h]
      have hset2 : (((Finset.univ : Finset (Fin 4)).erase j.1).erase j.2)
          = ({p, q} : Finset (Fin 4)) := by
        ext m
        simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_univ, and_true, true_and]
        constructor
        · rintro ⟨hmj2, hmj1⟩
          rcases hcover m with h' | h' | h' | h'
          · exact absurd h' hmj1
          · exact absurd h' hmj2
          · exact Or.inl h'
          · exact Or.inr h'
        · rintro (rfl | rfl)
          · exact ⟨hpj2, hpj1⟩
          · exact ⟨hqj2, hqj1⟩
      have hpair : Polynomial.eval ((z.2 p : ℤ)) P + Polynomial.eval ((z.2 q : ℤ)) P
          = V - Polynomial.eval ((u : ℤ)) P - Polynomial.eval (T - (u : ℤ)) P := by
        have h := herase2
        rw [hset2, Finset.sum_pair hpq] at h
        linarith [h]
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hzA p, hzA q⟩, hpair⟩
    have hinjOn : ∀ z ∈ Sx.filter (fun z => z.2 j.1 = u),
        ∀ z' ∈ Sx.filter (fun z => z.2 j.1 = u),
        (z.2 p, z.2 q) = (z'.2 p, z'.2 q) → z = z' := by
      intro z hz z' hz' hpair
      have hzB : z ∈ f23Bad2 A P i j := (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1
      have hzB' : z' ∈ f23Bad2 A P i j := (Finset.mem_filter.mp (Finset.mem_filter.mp hz').1).1
      have hx1 : z.1 = z'.1 := by
        rw [(Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2,
          (Finset.mem_filter.mp (Finset.mem_filter.mp hz').1).2]
      have hz1 : z.2 j.1 = z'.2 j.1 := by
        rw [(Finset.mem_filter.mp hz).2, (Finset.mem_filter.mp hz').2]
      obtain ⟨-, hzeq⟩ := Finset.mem_filter.mp hzB
      obtain ⟨-, hz'eq⟩ := Finset.mem_filter.mp hzB'
      have hz2 : z.2 j.2 = z'.2 j.2 := by
        have hs : (((z.1 i.1 : ℕ) : ℤ) + ((z.1 i.2 : ℕ) : ℤ))
            = (((z'.1 i.1 : ℕ) : ℤ) + ((z'.1 i.2 : ℕ) : ℤ)) := by
          rw [hx1]
        have heq1 : (((z.1 i.1 : ℕ) : ℤ) + ((z.1 i.2 : ℕ) : ℤ))
            = ((z.2 j.1 : ℕ) : ℤ) + ((z.2 j.2 : ℕ) : ℤ) := by exact_mod_cast hzeq
        have heq2 : (((z'.1 i.1 : ℕ) : ℤ) + ((z'.1 i.2 : ℕ) : ℤ))
            = ((z'.2 j.1 : ℕ) : ℤ) + ((z'.2 j.2 : ℕ) : ℤ) := by exact_mod_cast hz'eq
        have hc1 : ((z.2 j.1 : ℕ) : ℤ) = ((z'.2 j.1 : ℕ) : ℤ) := by rw [hz1]
        have hkey : ((z.2 j.1 : ℕ) : ℤ) + ((z.2 j.2 : ℕ) : ℤ)
            = ((z'.2 j.1 : ℕ) : ℤ) + ((z'.2 j.2 : ℕ) : ℤ) := by
          rw [← heq1, ← heq2]
          exact hs
        have h' : ((z.2 j.2 : ℕ) : ℤ) = ((z'.2 j.2 : ℕ) : ℤ) := by linarith [hkey, hc1]
        exact_mod_cast h'
      have hp1 : z.2 p = z'.2 p := by
        have := congrArg Prod.fst hpair
        simpa using this
      have hq1 : z.2 q = z'.2 q := by
        have := congrArg Prod.snd hpair
        simpa using this
      have hy : z.2 = z'.2 := by
        funext m
        rcases hcover m with h' | h' | h' | h'
        · rw [h']; exact hz1
        · rw [h']; exact hz2
        · rw [h']; exact hp1
        · rw [h']; exact hq1
      exact Prod.ext hx1 hy
    exact Finset.card_le_card_of_injOn (fun z => (z.2 p, z.2 q)) hmemOn hinjOn
  calc ∑ u ∈ A, (Sx.filter (fun z => z.2 j.1 = u)).card
      ≤ ∑ u ∈ A, (pairValueFibre A P (V - Polynomial.eval ((u : ℤ)) P
          - Polynomial.eval (T - (u : ℤ)) P)).card := Finset.sum_le_sum hslice
    _ ≤ ∑ _u ∈ A, (3 * A.card) :=
        Finset.sum_le_sum (fun u _ => pairValueFibre_card_le_three_mul A P hdeg _)
    _ = A.card * (3 * A.card) := by rw [Finset.sum_const, smul_eq_mul]
    _ = 3 * A.card ^ 2 := by ring

/-- **Each `F2` pattern costs `N³·3N² + N⁴(9N + NF)`.** The `x`-layer splits into the degenerate
`3a₃(x i1 + x i2) + 2a₂ = 0` (at most `N³` tuples, `3N²` each) and the rest (`9N + NF` each). -/
theorem f23Bad2_card_le (A : Finset ℕ) (P : Polynomial ℤ) (hdeg : P.natDegree = 3)
    (F : ℕ) (hF : ∀ t : ℤ, f6Phi P t ≠ 0 → (pairValueFibre A P t).card ≤ F)
    (i j : Fin 4 × Fin 4) (hi : i.1 ≠ i.2) (hj : j.1 ≠ j.2) :
    (f23Bad2 A P i j).card
      ≤ A.card ^ 3 * (3 * A.card ^ 2) + A.card ^ 4 * (9 * A.card + A.card * F) := by
  classical
  set S := f23Bad2 A P i j with hS
  set BAD := (CubicSupport.D8.boxN A).filter
    (fun x : Fin 4 → ℕ => 3 * P.coeff 3 * ((x i.1 : ℤ) + (x i.2 : ℤ)) + 2 * P.coeff 2 = 0)
    with hBAD
  set GOOD := (CubicSupport.D8.boxN A).filter
    (fun x : Fin 4 → ℕ => ¬ (3 * P.coeff 3 * ((x i.1 : ℤ) + (x i.2 : ℤ))
      + 2 * P.coeff 2 = 0)) with hGOOD
  have hBc : BAD.card ≤ A.card ^ 3 := f23_bad_x_card_le A P hdeg i.1 i.2 hi
  have hmapsTo : ∀ z ∈ S, z.1 ∈ CubicSupport.D8.boxN A := by
    intro z hz
    rw [hS] at hz
    obtain ⟨hzcol, -⟩ := Finset.mem_filter.mp hz
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hzcol).1).1
  rw [Finset.card_eq_sum_card_fiberwise hmapsTo]
  have hbad : ∀ x ∈ BAD, (S.filter (fun z => z.1 = x)).card ≤ 3 * A.card ^ 2 := by
    intro x _
    rw [hS]
    exact f23Bad2_fibre_card_le_bad A P hdeg i j hi hj x
  have hgood : ∀ x ∈ GOOD, (S.filter (fun z => z.1 = x)).card ≤ 9 * A.card + A.card * F := by
    intro x hx
    rw [hGOOD] at hx
    have hn : ¬ (3 * P.coeff 3 * ((x i.1 : ℤ) + (x i.2 : ℤ)) + 2 * P.coeff 2 = 0) :=
      (Finset.mem_filter.mp hx).2
    have hc : 2 * P.coeff 2 + 3 * P.coeff 3 * ((x i.1 : ℤ) + (x i.2 : ℤ)) ≠ 0 := by
      intro h0
      exact hn (by linarith [h0])
    rw [hS]
    exact f23Bad2_fibre_card_le A P hdeg F hF i j hi hj x hc
  have hunion : CubicSupport.D8.boxN A = BAD ∪ GOOD := by
    rw [hBAD, hGOOD]
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  have hdisj : Disjoint BAD GOOD := by
    rw [hBAD, hGOOD, Finset.disjoint_left]
    intro x h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  calc ∑ x ∈ CubicSupport.D8.boxN A, (S.filter (fun z => z.1 = x)).card
      = ∑ x ∈ BAD, (S.filter (fun z => z.1 = x)).card
        + ∑ x ∈ GOOD, (S.filter (fun z => z.1 = x)).card := by
        rw [← Finset.sum_union hdisj, ← hunion]
    _ ≤ BAD.card * (3 * A.card ^ 2) + GOOD.card * (9 * A.card + A.card * F) := by
        refine Nat.add_le_add ?_ ?_
        · calc ∑ x ∈ BAD, (S.filter (fun z => z.1 = x)).card
              ≤ ∑ _x ∈ BAD, (3 * A.card ^ 2) := Finset.sum_le_sum hbad
            _ = BAD.card * (3 * A.card ^ 2) := by rw [Finset.sum_const, smul_eq_mul]
        · calc ∑ x ∈ GOOD, (S.filter (fun z => z.1 = x)).card
              ≤ ∑ _x ∈ GOOD, (9 * A.card + A.card * F) := Finset.sum_le_sum hgood
            _ = GOOD.card * (9 * A.card + A.card * F) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ A.card ^ 3 * (3 * A.card ^ 2) + A.card ^ 4 * (9 * A.card + A.card * F) := by
        refine Nat.add_le_add (Nat.mul_le_mul_right _ hBc) ?_
        have h1 : GOOD.card ≤ (CubicSupport.D8.boxN A).card :=
          Finset.card_le_card (by rw [hGOOD]; exact Finset.filter_subset _ _)
        have h2 : (CubicSupport.D8.boxN A).card = A.card ^ 4 := boxN_card' A
        exact Nat.mul_le_mul_right _ (le_trans h1 (le_of_eq h2))

/-- **The `F3` degeneracy collapses to a cubic in `s = u + v`.** Given `u² + v² = c`, the sum
`2(P(u) + P(v))` is a cubic in `u + v` with leading coefficient `−a₃` (which does *not* cancel). -/
theorem f23_sq_identity (P : Polynomial ℤ) (hdeg : P.natDegree = 3) (c u w : ℤ)
    (hc : u ^ 2 + w ^ 2 = c) :
    2 * (Polynomial.eval u P + Polynomial.eval w P)
      = -(P.coeff 3) * (u + w) ^ 3
        + (3 * P.coeff 3 * c + 2 * P.coeff 1) * (u + w)
        + 2 * (P.coeff 2 * c + 2 * P.coeff 0) := by
  rw [cubic_eval_eq P hdeg u, cubic_eval_eq P hdeg w]
  subst hc
  ring

/-- The `F3` degeneracy polynomial in `s = u + v`, scaled by two so that all coefficients are
integral. Its leading coefficient is `27a₃³ ≠ 0`. -/
noncomputable def f23SqPoly (P : Polynomial ℤ) (c V : ℤ) : Polynomial ℤ :=
  Polynomial.C (27 * (P.coeff 3) ^ 3) * Polynomial.X ^ 3
    + Polynomial.C (-(27 * (P.coeff 3) ^ 2 * (3 * P.coeff 3 * c + 2 * P.coeff 1)))
        * Polynomial.X
    + Polynomial.C (54 * (P.coeff 3) ^ 2 * V
        - 54 * (P.coeff 3) ^ 2 * (P.coeff 2 * c + 2 * P.coeff 0) - 4 * f6K P)

theorem f23SqPoly_eval (P : Polynomial ℤ) (hdeg : P.natDegree = 3) (c V u w : ℤ)
    (hc : u ^ 2 + w ^ 2 = c) :
    (f23SqPoly P c V).eval (u + w)
      = 2 * (27 * (P.coeff 3) ^ 2
          * (V - Polynomial.eval u P - Polynomial.eval w P) - 2 * f6K P) := by
  unfold f23SqPoly f6K
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X]
  rw [cubic_eval_eq P hdeg u, cubic_eval_eq P hdeg w]
  subst hc
  ring

theorem f23SqPoly_coeff_three (P : Polynomial ℤ) (c V : ℤ) :
    (f23SqPoly P c V).coeff 3 = 27 * (P.coeff 3) ^ 3 := by
  unfold f23SqPoly
  rw [Polynomial.coeff_add, Polynomial.coeff_add,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_C_mul, Polynomial.coeff_X,
    Polynomial.coeff_C]
  norm_num

theorem f23SqPoly_natDegree_le (P : Polynomial ℤ) (c V : ℤ) :
    (f23SqPoly P c V).natDegree ≤ 3 := by
  unfold f23SqPoly
  compute_degree

theorem f23SqPoly_ne_zero (P : Polynomial ℤ) (hdeg : P.natDegree = 3) (c V : ℤ) :
    f23SqPoly P c V ≠ 0 := by
  intro h
  have ha3 : P.coeff 3 ≠ 0 := coeff_three_ne_zero hdeg
  have h3 : (f23SqPoly P c V).coeff 3 = 0 := by rw [h]; simp
  rw [f23SqPoly_coeff_three] at h3
  have hc : P.coeff 3 ^ 3 = 0 := by linarith [h3]
  have hcube : P.coeff 3 ^ 3 = P.coeff 3 * P.coeff 3 * P.coeff 3 := by ring
  rw [hcube] at hc
  rcases mul_eq_zero.mp hc with h1 | h1
  · rcases mul_eq_zero.mp h1 with h2 | h2
    · exact ha3 h2
    · exact ha3 h2
  · exact ha3 h1

/-- **Given `u + v = s` and `u² + v² = c`, there are at most two pairs.** Indeed `v = s − u`, so `u`
satisfies the quadratic `2u² − 2su + (s² − c) = 0`. This is the `≤ 2` fibre of the `s ↦ (u, v)` map
used in the `F3` degeneracy count. -/
theorem f23Sq_fibre_le_two (A : Finset ℕ) (c s : ℤ) :
    ((A ×ˢ A).filter (fun p : ℕ × ℕ =>
        (p.1 : ℤ) + (p.2 : ℤ) = s ∧ (p.1 : ℤ) ^ 2 + (p.2 : ℤ) ^ 2 = c)).card ≤ 2 := by
  classical
  set S := (A ×ˢ A).filter (fun p : ℕ × ℕ =>
      (p.1 : ℤ) + (p.2 : ℤ) = s ∧ (p.1 : ℤ) ^ 2 + (p.2 : ℤ) ^ 2 = c) with hS
  set q : Polynomial ℤ := Polynomial.C 2 * Polynomial.X ^ 2 - Polynomial.C (2 * s) * Polynomial.X
    + Polynomial.C (s ^ 2 - c) with hq
  have hqev : ∀ u v : ℤ, u + v = s → u ^ 2 + v ^ 2 = c → q.eval u = 0 := by
    intro u v huv huv2
    rw [hq]
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X]
    subst huv
    rw [← huv2]
    ring
  have hq2 : q.coeff 2 = 2 := by
    rw [hq]
    rw [Polynomial.coeff_add, Polynomial.coeff_sub,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul, Polynomial.coeff_X,
      Polynomial.coeff_C]
    norm_num
  have hqne : q ≠ 0 := by
    intro h
    have h2 : q.coeff 2 = 0 := by rw [h]; simp
    rw [hq2] at h2
    norm_num at h2
  have hqd : q.natDegree ≤ 2 := by
    rw [hq]
    compute_degree
  have hmem : ∀ p ∈ S, p.1 ∈ A.filter (fun v : ℕ => q.eval ((v : ℤ)) = 0) := by
    intro p hp
    rw [hS] at hp
    obtain ⟨hpmem, hsum, hsq⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hpmem).1, hqev _ _ hsum hsq⟩
  have hinj : ∀ p ∈ S, ∀ p' ∈ S, p.1 = p'.1 → p = p' := by
    intro p hp p' hp' h
    rw [hS] at hp hp'
    obtain ⟨-, hsum, -⟩ := Finset.mem_filter.mp hp
    obtain ⟨-, hsum', -⟩ := Finset.mem_filter.mp hp'
    have hcast : ((p.1 : ℕ) : ℤ) = ((p'.1 : ℕ) : ℤ) := by rw [h]
    have h2 : ((p.2 : ℕ) : ℤ) = ((p'.2 : ℕ) : ℤ) := by linarith [hsum, hsum', hcast]
    exact Prod.ext h (by exact_mod_cast h2)
  calc S.card ≤ (A.filter (fun v : ℕ => q.eval ((v : ℤ)) = 0)).card :=
        Finset.card_le_card_of_injOn (fun p => p.1) hmem hinj
    _ = ((castA A).filter (fun z : ℤ => q.eval z = 0)).card :=
        card_filter_nat_eq_card_filter A (fun z : ℤ => q.eval z = 0)
    _ ≤ 2 := le_trans (int_roots_card_le_natDegree _ hqne (castA A)) hqd

/-- **At most six pairs `(u, v)` are degenerate for `F3`.** Every degenerate pair maps to `s = u + v`,
which is a root of `f23SqPoly` (at most three values), and each `s` has at most two preimages. -/
theorem f23Sq_deg_pair_le_six (A : Finset ℕ) (P : Polynomial ℤ) (hdeg : P.natDegree = 3)
    (c V : ℤ) :
    ((A ×ˢ A).filter (fun p : ℕ × ℕ =>
        (p.1 : ℤ) ^ 2 + (p.2 : ℤ) ^ 2 = c
        ∧ 27 * (P.coeff 3) ^ 2 * (V - Polynomial.eval ((p.1 : ℤ)) P
            - Polynomial.eval ((p.2 : ℤ)) P) - 2 * f6K P = 0)).card ≤ 6 := by
  classical
  set D := (A ×ˢ A).filter (fun p : ℕ × ℕ =>
      (p.1 : ℤ) ^ 2 + (p.2 : ℤ) ^ 2 = c
      ∧ 27 * (P.coeff 3) ^ 2 * (V - Polynomial.eval ((p.1 : ℤ)) P
          - Polynomial.eval ((p.2 : ℤ)) P) - 2 * f6K P = 0) with hD
  set R := D.image (fun p : ℕ × ℕ => ((p.1 : ℤ) + (p.2 : ℤ))) with hR
  have hmaps : ∀ p ∈ D, ((p.1 : ℤ) + (p.2 : ℤ)) ∈ R := fun p hp =>
    Finset.mem_image_of_mem _ hp
  have hall : ∀ s ∈ R, (f23SqPoly P c V).eval s = 0 := by
    intro s hs
    rw [hR] at hs
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hs
    rw [hD] at hp
    obtain ⟨hpmem, hsq, hphi⟩ := Finset.mem_filter.mp hp
    have hc : ((p.1 : ℤ)) ^ 2 + ((p.2 : ℤ)) ^ 2 = c := hsq
    have hev := f23SqPoly_eval P hdeg c V (p.1 : ℤ) (p.2 : ℤ) hc
    rw [hev, hphi]
    ring
  have hRle : R.card ≤ 3 := by
    have h := int_roots_card_le_natDegree (f23SqPoly P c V) (f23SqPoly_ne_zero P hdeg c V) R
    have heq : R.filter (fun s : ℤ => (f23SqPoly P c V).eval s = 0) = R :=
      Finset.filter_true_of_mem hall
    rw [heq] at h
    exact le_trans h (f23SqPoly_natDegree_le P c V)
  rw [Finset.card_eq_sum_card_fiberwise
    (f := fun p : ℕ × ℕ => ((p.1 : ℤ) + (p.2 : ℤ))) hmaps]
  have hfib : ∀ s ∈ R, (D.filter (fun p : ℕ × ℕ => ((p.1 : ℤ) + (p.2 : ℤ)) = s)).card ≤ 2 := by
    intro s _
    have hsub : D.filter (fun p : ℕ × ℕ => ((p.1 : ℤ) + (p.2 : ℤ)) = s)
        ⊆ (A ×ˢ A).filter (fun p : ℕ × ℕ =>
            (p.1 : ℤ) + (p.2 : ℤ) = s ∧ (p.1 : ℤ) ^ 2 + (p.2 : ℤ) ^ 2 = c) := by
      intro p hp
      rw [Finset.mem_filter] at hp ⊢
      obtain ⟨hpD, hps⟩ := hp
      rw [hD] at hpD
      obtain ⟨hpmem, hsq, -⟩ := Finset.mem_filter.mp hpD
      exact ⟨hpmem, hps, hsq⟩
    exact le_trans (Finset.card_le_card hsub) (f23Sq_fibre_le_two A c s)
  calc ∑ s ∈ R, (D.filter (fun p : ℕ × ℕ => ((p.1 : ℤ) + (p.2 : ℤ)) = s)).card
      ≤ ∑ _s ∈ R, 2 := Finset.sum_le_sum hfib
    _ = R.card * 2 := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 3 * 2 := by
        exact Nat.mul_le_mul_right _ hRle
    _ = 6 := by norm_num

/-- **The `F3` fibre over `x` is at most `18N + NF`.** Layering by the *pair* `(y j.1, y j.2)`: each pair
costs a `pairValueFibre`; at most six pairs are degenerate (costing `3N` each) and at most `N` pairs
exist at all. -/
theorem f23Bad3_fibre_card_le (A : Finset ℕ) (P : Polynomial ℤ) (hdeg : P.natDegree = 3)
    (F : ℕ) (hF : ∀ t : ℤ, f6Phi P t ≠ 0 → (pairValueFibre A P t).card ≤ F)
    (i j : Fin 4 × Fin 4) (hi : i.1 ≠ i.2) (hj : j.1 ≠ j.2) (x : Fin 4 → ℕ) :
    ((f23Bad3 A P i j).filter (fun q => q.1 = x)).card ≤ 18 * A.card + A.card * F := by
  classical
  obtain ⟨p, q, hpq, hpj1, hpj2, hqj1, hqj2⟩ := exists_otherPair j.1 j.2 hj
  have hcover := f6_otherPair_cover j.1 j.2 p q hj hpq hpj1 hpj2 hqj1 hqj2
  set T : ℤ := ((x i.1 : ℤ)) ^ 2 + ((x i.2 : ℤ)) ^ 2 with hT
  set V : ℤ := ∑ m, Polynomial.eval ((x m : ℤ)) P with hV
  set Phi : ℕ × ℕ → ℤ := fun z : ℕ × ℕ =>
    27 * (P.coeff 3) ^ 2 * (V - Polynomial.eval ((z.1 : ℤ)) P
      - Polynomial.eval ((z.2 : ℤ)) P) - 2 * f6K P with hPhi
  set Pc := (A ×ˢ A).filter (fun z : ℕ × ℕ => (z.1 : ℤ) ^ 2 + (z.2 : ℤ) ^ 2 = T) with hPc
  set Dg := Pc.filter (fun z : ℕ × ℕ => Phi z = 0) with hDg
  set Sx := (f23Bad3 A P i j).filter (fun z => z.1 = x) with hSx
  have hDgc : Dg.card ≤ 6 := by
    have heq : Dg = (A ×ˢ A).filter (fun z : ℕ × ℕ =>
        (z.1 : ℤ) ^ 2 + (z.2 : ℤ) ^ 2 = T ∧ Phi z = 0) := by
      rw [hDg, hPc, Finset.filter_filter]
    rw [heq]
    exact f23Sq_deg_pair_le_six A P hdeg T V
  have hPcc : Pc.card ≤ A.card := by
    rw [hPc]
    exact pairSqSum_card_le A T
  -- the pair map
  have hmapsTo : ∀ z ∈ Sx, (z.2 j.1, z.2 j.2) ∈ Pc := by
    intro z hz
    rw [hSx] at hz
    obtain ⟨hzB, hzx⟩ := Finset.mem_filter.mp hz
    obtain ⟨hzcol, hzeq⟩ := Finset.mem_filter.mp hzB
    have hzbox : z.2 ∈ CubicSupport.D8.boxN A :=
      (Finset.mem_product.mp (Finset.mem_filter.mp hzcol).1).2
    have hzA : ∀ m : Fin 4, z.2 m ∈ A := fun m => Fintype.mem_piFinset.mp hzbox m
    have hsq : (((z.2 j.1 : ℕ) : ℤ)) ^ 2 + (((z.2 j.2 : ℕ) : ℤ)) ^ 2 = T := by
      have h2 : (((z.1 i.1 : ℕ) : ℤ)) ^ 2 + (((z.1 i.2 : ℕ) : ℤ)) ^ 2
          = (((z.2 j.1 : ℕ) : ℤ)) ^ 2 + (((z.2 j.2 : ℕ) : ℤ)) ^ 2 := by
        have h3 := congrArg (fun n : ℕ => ((n : ℤ))) hzeq
        push_cast at h3
        exact h3
      rw [hzx] at h2
      rw [hT]
      linarith [h2]
    rw [hPc]
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hzA j.1, hzA j.2⟩, hsq⟩
  rw [Finset.card_eq_sum_card_fiberwise
    (f := fun z : (Fin 4 → ℕ) × (Fin 4 → ℕ) => (z.2 j.1, z.2 j.2)) hmapsTo]
  -- each pair slice injects into a pair value fibre
  have hslice : ∀ z₀ ∈ Pc,
      (Sx.filter (fun z => (z.2 j.1, z.2 j.2) = z₀)).card
        ≤ (pairValueFibre A P (V - Polynomial.eval ((z₀.1 : ℤ)) P
            - Polynomial.eval ((z₀.2 : ℤ)) P)).card := by
    intro z₀ _
    have hmemOn : ∀ z ∈ Sx.filter (fun z => (z.2 j.1, z.2 j.2) = z₀),
        (z.2 p, z.2 q) ∈ pairValueFibre A P (V - Polynomial.eval ((z₀.1 : ℤ)) P
          - Polynomial.eval ((z₀.2 : ℤ)) P) := by
      intro z hz
      obtain ⟨hzS, hzpair⟩ := Finset.mem_filter.mp hz
      rw [hSx] at hzS
      obtain ⟨hzB, hzx⟩ := Finset.mem_filter.mp hzS
      obtain ⟨hzcol, -⟩ := Finset.mem_filter.mp hzB
      obtain ⟨-, hzF0⟩ := Finset.mem_filter.mp hzcol
      have hzbox : z.2 ∈ CubicSupport.D8.boxN A :=
        (Finset.mem_product.mp (Finset.mem_filter.mp hzcol).1).2
      have hzA : ∀ m : Fin 4, z.2 m ∈ A := fun m => Fintype.mem_piFinset.mp hzbox m
      have hF0 : (∑ m : Fin 4, Polynomial.eval ((z.2 m : ℤ)) P) = V := by
        have h1 : (∑ m : Fin 4, Polynomial.eval ((z.1 m : ℤ)) P)
            = (∑ m : Fin 4, Polynomial.eval ((z.2 m : ℤ)) P) := by
          simpa [CubicSupport.D8.F0, CubicSupport.D8.psum] using hzF0
        have h2 : (∑ m : Fin 4, Polynomial.eval ((z.1 m : ℤ)) P) = V := by
          rw [hzx]
        linarith [h1, h2]
      have hzj1 : z.2 j.1 = z₀.1 := by
        have := congrArg Prod.fst hzpair
        simpa using this
      have hzj2 : z.2 j.2 = z₀.2 := by
        have := congrArg Prod.snd hzpair
        simpa using this
      have herase1 : (∑ m ∈ ((Finset.univ : Finset (Fin 4)).erase j.1),
          Polynomial.eval ((z.2 m : ℤ)) P) = V - Polynomial.eval ((z₀.1 : ℤ)) P := by
        have h := Finset.sum_erase_add (Finset.univ : Finset (Fin 4))
          (fun m => Polynomial.eval ((z.2 m : ℤ)) P) (Finset.mem_univ j.1)
        rw [hF0] at h
        rw [show Polynomial.eval ((z.2 j.1 : ℤ)) P = Polynomial.eval ((z₀.1 : ℤ)) P by rw [hzj1]] at h
        linarith [h]
      have hkj : j.2 ∈ (Finset.univ : Finset (Fin 4)).erase j.1 := by
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        exact hj.symm
      have herase2 : (∑ m ∈ (((Finset.univ : Finset (Fin 4)).erase j.1).erase j.2),
          Polynomial.eval ((z.2 m : ℤ)) P)
          = V - Polynomial.eval ((z₀.1 : ℤ)) P - Polynomial.eval ((z₀.2 : ℤ)) P := by
        have h := Finset.sum_erase_add ((Finset.univ : Finset (Fin 4)).erase j.1)
          (fun m => Polynomial.eval ((z.2 m : ℤ)) P) hkj
        rw [herase1] at h
        rw [show Polynomial.eval ((z.2 j.2 : ℤ)) P = Polynomial.eval ((z₀.2 : ℤ)) P by rw [hzj2]] at h
        linarith [h]
      have hset2 : (((Finset.univ : Finset (Fin 4)).erase j.1).erase j.2)
          = ({p, q} : Finset (Fin 4)) := by
        ext m
        simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_univ, and_true, true_and]
        constructor
        · rintro ⟨hmj2, hmj1⟩
          rcases hcover m with h' | h' | h' | h'
          · exact absurd h' hmj1
          · exact absurd h' hmj2
          · exact Or.inl h'
          · exact Or.inr h'
        · rintro (rfl | rfl)
          · exact ⟨hpj2, hpj1⟩
          · exact ⟨hqj2, hqj1⟩
      have hpair : Polynomial.eval ((z.2 p : ℤ)) P + Polynomial.eval ((z.2 q : ℤ)) P
          = V - Polynomial.eval ((z₀.1 : ℤ)) P - Polynomial.eval ((z₀.2 : ℤ)) P := by
        have h := herase2
        rw [hset2, Finset.sum_pair hpq] at h
        linarith [h]
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hzA p, hzA q⟩, hpair⟩
    have hinjOn : ∀ z ∈ Sx.filter (fun z => (z.2 j.1, z.2 j.2) = z₀),
        ∀ z' ∈ Sx.filter (fun z => (z.2 j.1, z.2 j.2) = z₀),
        (z.2 p, z.2 q) = (z'.2 p, z'.2 q) → z = z' := by
      intro z hz z' hz' hpair
      have hx1 : z.1 = z'.1 := by
        rw [(Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2,
          (Finset.mem_filter.mp (Finset.mem_filter.mp hz').1).2]
      have hzpair : (z.2 j.1, z.2 j.2) = (z'.2 j.1, z'.2 j.2) := by
        rw [(Finset.mem_filter.mp hz).2, (Finset.mem_filter.mp hz').2]
      have hzj1 : z.2 j.1 = z'.2 j.1 := congrArg Prod.fst hzpair
      have hzj2 : z.2 j.2 = z'.2 j.2 := congrArg Prod.snd hzpair
      have hp1 : z.2 p = z'.2 p := by
        have := congrArg Prod.fst hpair
        simpa using this
      have hq1 : z.2 q = z'.2 q := by
        have := congrArg Prod.snd hpair
        simpa using this
      have hy : z.2 = z'.2 := by
        funext m
        rcases hcover m with h' | h' | h' | h'
        · rw [h']; exact hzj1
        · rw [h']; exact hzj2
        · rw [h']; exact hp1
        · rw [h']; exact hq1
      exact Prod.ext hx1 hy
    exact Finset.card_le_card_of_injOn (fun z => (z.2 p, z.2 q)) hmemOn hinjOn
  -- degenerate split over the pairs
  have hunion : Pc = Dg ∪ Pc.filter (fun z : ℕ × ℕ => ¬ (Phi z = 0)) := by
    rw [hDg]
    ext z
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  have hdisj : Disjoint Dg (Pc.filter (fun z : ℕ × ℕ => ¬ (Phi z = 0))) := by
    rw [hDg, Finset.disjoint_left]
    intro z h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  calc ∑ z₀ ∈ Pc, (Sx.filter (fun z => (z.2 j.1, z.2 j.2) = z₀)).card
      ≤ ∑ z₀ ∈ Pc, (pairValueFibre A P (V - Polynomial.eval ((z₀.1 : ℤ)) P
          - Polynomial.eval ((z₀.2 : ℤ)) P)).card := Finset.sum_le_sum hslice
    _ = ∑ z₀ ∈ Dg, (pairValueFibre A P (V - Polynomial.eval ((z₀.1 : ℤ)) P
            - Polynomial.eval ((z₀.2 : ℤ)) P)).card
          + ∑ z₀ ∈ Pc.filter (fun z : ℕ × ℕ => ¬ (Phi z = 0)),
              (pairValueFibre A P (V - Polynomial.eval ((z₀.1 : ℤ)) P
                - Polynomial.eval ((z₀.2 : ℤ)) P)).card := by
        rw [← Finset.sum_union hdisj, ← hunion]
    _ ≤ ∑ _z₀ ∈ Dg, (3 * A.card)
          + ∑ _z₀ ∈ Pc.filter (fun z : ℕ × ℕ => ¬ (Phi z = 0)), F := by
        refine Nat.add_le_add ?_ ?_
        · refine Finset.sum_le_sum (fun z₀ _ => ?_)
          exact pairValueFibre_card_le_three_mul A P hdeg _
        · refine Finset.sum_le_sum (fun z₀ hz => ?_)
          have hne : ¬ (Phi z₀ = 0) := (Finset.mem_filter.mp hz).2
          exact hF _ (by
            rw [hPhi] at hne
            exact hne)
    _ = Dg.card * (3 * A.card)
          + (Pc.filter (fun z : ℕ × ℕ => ¬ (Phi z = 0))).card * F := by
        rw [Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
    _ ≤ 6 * (3 * A.card) + A.card * F := by
        have h2 : (Pc.filter (fun z : ℕ × ℕ => ¬ (Phi z = 0))).card ≤ A.card :=
          le_trans (Finset.card_le_card (Finset.filter_subset _ _)) hPcc
        have h3 : (3 * A.card) ≥ 0 := Nat.zero_le _
        nlinarith [hDgc, h2, h3]
    _ = 18 * A.card + A.card * F := by ring

/-- **Each `F3` pattern costs `N⁴(18N + NF)`** — no `x`-layer degeneracy, since `f23SqPoly` always has
leading coefficient `27a₃³ ≠ 0`. -/
theorem f23Bad3_card_le (A : Finset ℕ) (P : Polynomial ℤ) (hdeg : P.natDegree = 3)
    (F : ℕ) (hF : ∀ t : ℤ, f6Phi P t ≠ 0 → (pairValueFibre A P t).card ≤ F)
    (i j : Fin 4 × Fin 4) (hi : i.1 ≠ i.2) (hj : j.1 ≠ j.2) :
    (f23Bad3 A P i j).card ≤ A.card ^ 4 * (18 * A.card + A.card * F) := by
  classical
  have hb : (CubicSupport.D8.boxN A).card = A.card ^ 4 := boxN_card' A
  have hmapsTo : ∀ z ∈ f23Bad3 A P i j, z.1 ∈ CubicSupport.D8.boxN A := by
    intro z hz
    obtain ⟨hzcol, -⟩ := Finset.mem_filter.mp hz
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hzcol).1).1
  rw [Finset.card_eq_sum_card_fiberwise hmapsTo]
  calc ∑ x ∈ CubicSupport.D8.boxN A,
        ((f23Bad3 A P i j).filter (fun z => z.1 = x)).card
      ≤ ∑ _x ∈ CubicSupport.D8.boxN A, (18 * A.card + A.card * F) :=
        Finset.sum_le_sum (fun x _ => f23Bad3_fibre_card_le A P hdeg F hF i j hi hj x)
    _ = (CubicSupport.D8.boxN A).card * (18 * A.card + A.card * F) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ = A.card ^ 4 * (18 * A.card + A.card * F) := by rw [hb]

/-- **The `F2`/`F3` row, assembled**: `144` patterns per half. -/
theorem violF23_card_le (A : Finset ℕ) (P : Polynomial ℤ) (hdeg : P.natDegree = 3)
    (F : ℕ) (hF : ∀ t : ℤ, f6Phi P t ≠ 0 → (pairValueFibre A P t).card ≤ F) :
    (CubicSupport.D8.violF23 A P).card
      ≤ 144 * (A.card ^ 3 * (3 * A.card ^ 2) + A.card ^ 4 * (9 * A.card + A.card * F))
        + 144 * (A.card ^ 4 * (18 * A.card + A.card * F)) := by
  classical
  have hidx : ∀ p ∈ f23Idx, p.1.1 ≠ p.1.2 ∧ p.2.1 ≠ p.2.2 := by
    intro p hp
    rw [f23Idx] at hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    exact ⟨(Finset.mem_filter.mp hp1).2, (Finset.mem_filter.mp hp2).2⟩
  have h1 : (∑ p ∈ f23Idx, (f23Bad2 A P p.1 p.2).card)
      ≤ 144 * (A.card ^ 3 * (3 * A.card ^ 2)
          + A.card ^ 4 * (9 * A.card + A.card * F)) := by
    calc ∑ p ∈ f23Idx, (f23Bad2 A P p.1 p.2).card
        ≤ ∑ _p ∈ f23Idx, (A.card ^ 3 * (3 * A.card ^ 2)
            + A.card ^ 4 * (9 * A.card + A.card * F)) := by
          refine Finset.sum_le_sum (fun p hp => ?_)
          exact f23Bad2_card_le A P hdeg F hF p.1 p.2 (hidx p hp).1 (hidx p hp).2
      _ = f23Idx.card * (A.card ^ 3 * (3 * A.card ^ 2)
            + A.card ^ 4 * (9 * A.card + A.card * F)) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ = 144 * (A.card ^ 3 * (3 * A.card ^ 2)
            + A.card ^ 4 * (9 * A.card + A.card * F)) := by rw [f23Idx_card]
  have h2 : (∑ p ∈ f23Idx, (f23Bad3 A P p.1 p.2).card)
      ≤ 144 * (A.card ^ 4 * (18 * A.card + A.card * F)) := by
    calc ∑ p ∈ f23Idx, (f23Bad3 A P p.1 p.2).card
        ≤ ∑ _p ∈ f23Idx, (A.card ^ 4 * (18 * A.card + A.card * F)) := by
          refine Finset.sum_le_sum (fun p hp => ?_)
          exact f23Bad3_card_le A P hdeg F hF p.1 p.2 (hidx p hp).1 (hidx p hp).2
      _ = f23Idx.card * (A.card ^ 4 * (18 * A.card + A.card * F)) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ = 144 * (A.card ^ 4 * (18 * A.card + A.card * F)) := by rw [f23Idx_card]
  exact le_trans (violF23_card_le_sum A P) (Nat.add_le_add h1 h2)

/-- **The `F2`/`F3` row is `N5Bound`.** Fifth instance of the `τ` absorption; the per-pattern costs
`144·(3N⁵ + 9N⁵ + N⁵F) + 144·(18N⁵ + N⁵F)` collect to `4320N⁵ + 288N⁵F`. -/
theorem violF23_N5Bound (P : Polynomial ℤ) (hdeg : P.natDegree = 3) :
    CubicSupport.D8.N5Bound (fun A => CubicSupport.D8.violF23 A P) := by
  intro ε hε
  obtain ⟨Cτ, hCτpos, hCτ⟩ := tau_le_rpow (ε / 9) (by positivity)
  have hKc1 := f6PhiConst_ge_one P hdeg
  have hKc1R : (1 : ℝ) ≤ (f6PhiConst P : ℝ) := by exact_mod_cast hKc1
  set C1 : ℝ := 4 * Cτ * (f6PhiConst P : ℝ) ^ (ε / 3) with hC1
  refine ⟨288 * C1 + 4608, by positivity, ?_⟩
  intro M hM A hA
  have hM1 : 1 ≤ M := by omega
  have hMR : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
  have hMr : (0 : ℝ) ≤ (M : ℝ) := by positivity
  set F : ℕ := Nat.ceil (C1 * (M : ℝ) ^ ε) with hF
  have hFnn : (0 : ℝ) ≤ C1 * (M : ℝ) ^ ε := by
    rw [hC1]
    positivity
  have hFge : C1 * (M : ℝ) ^ ε ≤ (F : ℝ) := by
    rw [hF]
    exact Nat.le_ceil _
  have hFR : (F : ℝ) ≤ C1 * (M : ℝ) ^ ε + 1 := by
    have h := Nat.ceil_lt_add_one hFnn
    rw [hF]
    linarith
  have hFb : ∀ t : ℤ, f6Phi P t ≠ 0 → (pairValueFibre A P t).card ≤ F := by
    intro t ht
    by_cases hemp : (pairValueFibre A P t).Nonempty
    · have hphi' : |f6Phi P t| ≤ f6PhiConst P * (M : ℤ) ^ 3 :=
        f6_pairPhi_abs_le A P hdeg hM1 hA hemp
      have hcard := pairValueFibre_card_le_f6Phi A P hdeg t ht
      have hpos : 0 < (f6Phi P t).natAbs := by
        rw [Int.natAbs_pos]
        exact ht
      have htau := hCτ _ hpos
      have hcast : (((f6Phi P t).natAbs : ℕ) : ℝ) = ((|f6Phi P t| : ℤ) : ℝ) := by
        have h1 : (((f6Phi P t).natAbs : ℕ) : ℤ) = |f6Phi P t| := Int.natCast_natAbs _
        calc (((f6Phi P t).natAbs : ℕ) : ℝ) = ((((f6Phi P t).natAbs : ℕ) : ℤ) : ℝ) := by
              push_cast
              norm_num
          _ = ((|f6Phi P t| : ℤ) : ℝ) := by rw [h1]
      have hbdd : ((|f6Phi P t| : ℤ) : ℝ) ≤ (f6PhiConst P : ℝ) * (M : ℝ) ^ 3 := by
        have h1 : ((|f6Phi P t| : ℤ) : ℝ)
            ≤ (((f6PhiConst P * (M : ℤ) ^ 3 : ℤ)) : ℝ) := by
          exact_mod_cast hphi'
        have h2 : (((f6PhiConst P * (M : ℤ) ^ 3 : ℤ)) : ℝ)
            = (f6PhiConst P : ℝ) * (M : ℝ) ^ 3 := by
          push_cast
          ring
        linarith [h1, h2]
      have hstep : (((f6Phi P t).natAbs : ℕ) : ℝ) ^ (ε / 9)
          ≤ ((f6PhiConst P : ℝ) * (M : ℝ) ^ 3) ^ (ε / 9) := by
        rw [hcast]
        exact Real.rpow_le_rpow (by positivity) hbdd (by linarith)
      have hmul : ((f6PhiConst P : ℝ) * (M : ℝ) ^ 3) ^ (ε / 9)
          = (f6PhiConst P : ℝ) ^ (ε / 9) * ((M : ℝ) ^ 3) ^ (ε / 9) :=
        Real.mul_rpow (by linarith) (by positivity)
      have hmul2 : ((M : ℝ) ^ 3) ^ (ε / 9) = (M : ℝ) ^ (ε / 3) := by
        rw [← Real.rpow_natCast (M : ℝ) 3, ← Real.rpow_mul hMr]
        congr 1
        ring
      have hsub : (((f6Phi P t).natAbs : ℕ) : ℝ) ^ (ε / 9)
          ≤ (f6PhiConst P : ℝ) ^ (ε / 9) * (M : ℝ) ^ (ε / 3) := by
        calc (((f6Phi P t).natAbs : ℕ) : ℝ) ^ (ε / 9)
            ≤ ((f6PhiConst P : ℝ) * (M : ℝ) ^ 3) ^ (ε / 9) := hstep
          _ = (f6PhiConst P : ℝ) ^ (ε / 9) * ((M : ℝ) ^ 3) ^ (ε / 9) := hmul
          _ = (f6PhiConst P : ℝ) ^ (ε / 9) * (M : ℝ) ^ (ε / 3) := by rw [hmul2]
      have h2r : (f6PhiConst P : ℝ) ^ (ε / 9) ≤ (f6PhiConst P : ℝ) ^ (ε / 3) :=
        Real.rpow_le_rpow_of_exponent_le hKc1R (by linarith)
      have h3r : (M : ℝ) ^ (ε / 3) ≤ (M : ℝ) ^ ε :=
        Real.rpow_le_rpow_of_exponent_le hMR (by linarith)
      have hm3 : (0 : ℝ) ≤ (M : ℝ) ^ (ε / 3) := by positivity
      have hprod2 : (f6PhiConst P : ℝ) ^ (ε / 9) * (M : ℝ) ^ (ε / 3)
          ≤ (f6PhiConst P : ℝ) ^ (ε / 3) * (M : ℝ) ^ ε :=
        mul_le_mul h2r h3r hm3 (Real.rpow_nonneg (by linarith) _)
      have hfin : 4 * ((f6Phi P t).natAbs.divisors.card : ℝ) ≤ C1 * (M : ℝ) ^ ε := by
        have h1 : 4 * ((f6Phi P t).natAbs.divisors.card : ℝ)
            ≤ 4 * (Cτ * (((f6Phi P t).natAbs : ℕ) : ℝ) ^ (ε / 9)) :=
          mul_le_mul_of_nonneg_left htau (by norm_num)
        have hsub2 : (((f6Phi P t).natAbs : ℕ) : ℝ) ^ (ε / 9)
            ≤ (f6PhiConst P : ℝ) ^ (ε / 3) * (M : ℝ) ^ ε := le_trans hsub hprod2
        have h2 : 4 * (Cτ * (((f6Phi P t).natAbs : ℕ) : ℝ) ^ (ε / 9))
            ≤ 4 * (Cτ * ((f6PhiConst P : ℝ) ^ (ε / 3) * (M : ℝ) ^ ε)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsub2 hCτpos.le)
            (by norm_num)
        rw [hC1]
        calc 4 * ((f6Phi P t).natAbs.divisors.card : ℝ)
            ≤ 4 * (Cτ * (((f6Phi P t).natAbs : ℕ) : ℝ) ^ (ε / 9)) := h1
          _ ≤ 4 * (Cτ * ((f6PhiConst P : ℝ) ^ (ε / 3) * (M : ℝ) ^ ε)) := h2
          _ = 4 * Cτ * (f6PhiConst P : ℝ) ^ (ε / 3) * (M : ℝ) ^ ε := by ring
      have hcardR : ((pairValueFibre A P t).card : ℝ)
          ≤ 4 * ((f6Phi P t).natAbs.divisors.card : ℝ) := by
        exact_mod_cast hcard
      have : ((pairValueFibre A P t).card : ℝ) ≤ (F : ℝ) := by linarith [hcardR, hfin, hFge]
      exact_mod_cast this
    · rw [Finset.not_nonempty_iff_eq_empty.mp hemp]
      exact Nat.zero_le _
  have hmain := violF23_card_le A P hdeg F hFb
  have hNR : (0 : ℝ) ≤ (A.card : ℝ) := by positivity
  by_cases hN : A.card = 0
  · have hz : ((CubicSupport.D8.violF23 A P).card : ℝ) ≤ 0 := by
      have h1 := hmain
      have h0 : 144 * (A.card ^ 3 * (3 * A.card ^ 2)
            + A.card ^ 4 * (9 * A.card + A.card * F))
          + 144 * (A.card ^ 4 * (18 * A.card + A.card * F)) = 0 := by
        rw [hN]
        ring
      rw [h0] at h1
      exact_mod_cast h1
    have hr : (288 * C1 + 4608) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5 = 0 := by
      rw [hN]
      ring
    linarith
  · have hN1 : (1 : ℝ) ≤ (A.card : ℝ) := by
      have h1 : 1 ≤ A.card := Nat.one_le_iff_ne_zero.mpr hN
      exact_mod_cast h1
    have hpow1 : (1 : ℝ) ≤ (M : ℝ) ^ ε := Real.one_le_rpow hMR hε.le
    have hcast : ((CubicSupport.D8.violF23 A P).card : ℝ)
        ≤ ((144 * (A.card ^ 3 * (3 * A.card ^ 2)
            + A.card ^ 4 * (9 * A.card + A.card * F))
          + 144 * (A.card ^ 4 * (18 * A.card + A.card * F)) : ℕ) : ℝ) := by
      exact_mod_cast hmain
    have hexp : ((144 * (A.card ^ 3 * (3 * A.card ^ 2)
            + A.card ^ 4 * (9 * A.card + A.card * F))
          + 144 * (A.card ^ 4 * (18 * A.card + A.card * F)) : ℕ) : ℝ)
        = 4320 * (A.card : ℝ) ^ 5 + 288 * (A.card : ℝ) ^ 5 * (F : ℝ) := by
      push_cast
      ring
    rw [hexp] at hcast
    have h5n : (0 : ℝ) ≤ (A.card : ℝ) ^ 5 := pow_nonneg hNR 5
    have t3 : 288 * (A.card : ℝ) ^ 5 * (F : ℝ)
        ≤ 288 * (A.card : ℝ) ^ 5 * (C1 * (M : ℝ) ^ ε + 1) :=
      mul_le_mul_of_nonneg_left hFR (by positivity)
    have hm3 : (0 : ℝ) ≤ (M : ℝ) ^ ε := by positivity
    have t4 : 288 * (A.card : ℝ) ^ 5 * (C1 * (M : ℝ) ^ ε + 1)
        = 288 * (A.card : ℝ) ^ 5 * (C1 * (M : ℝ) ^ ε) + 288 * (A.card : ℝ) ^ 5 := by
      ring
    have hfin2 : 4320 * (A.card : ℝ) ^ 5
          + (288 * (A.card : ℝ) ^ 5 * (C1 * (M : ℝ) ^ ε) + 288 * (A.card : ℝ) ^ 5)
        ≤ (288 * C1 + 4608) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5 := by
      have he : (288 * C1 + 4608) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5
          = 288 * (A.card : ℝ) ^ 5 * (C1 * (M : ℝ) ^ ε)
            + 4608 * ((M : ℝ) ^ ε * (A.card : ℝ) ^ 5) := by ring
      rw [he]
      have h4608 : 4320 * (A.card : ℝ) ^ 5 + 288 * (A.card : ℝ) ^ 5
          ≤ 4608 * ((M : ℝ) ^ ε * (A.card : ℝ) ^ 5) := by
        have h := mul_le_mul_of_nonneg_left hpow1 h5n
        nlinarith [h, h5n]
      linarith [h4608]
    linarith [hcast, t3, t4, hfin2]

/-! #### The `violCross` row: reduction to the three-variable `P`-sum energy

`¬F1cross q` means `x_i = y_j` for some cross pair. The common endpoint `a := x_i = y_j` makes
`P(a)` cancel from `F0`, so each pattern costs `N` (for `a`) times the three-variable `P`-sum energy
`E3P`. This is `D6`-shaped — strictly weaker than the frozen four-variable `D8`. -/

/-- Triples over `A`. -/
def boxN3 (A : Finset ℕ) : Finset (Fin 3 → ℕ) := Fintype.piFinset (fun _ : Fin 3 => A)

/-- **The three-variable `P`-sum energy**: ordered pairs of triples with equal `P`-sum. -/
noncomputable def E3P (A : Finset ℕ) (P : Polynomial ℤ) : ℕ :=
  ((boxN3 A ×ˢ boxN3 A).filter (fun z : (Fin 3 → ℕ) × (Fin 3 → ℕ) =>
    (∑ k : Fin 3, Polynomial.eval ((z.1 k : ℤ)) P)
      = (∑ k : Fin 3, Polynomial.eval ((z.2 k : ℤ)) P))).card
/-- **The two-variable `P`-sum energy** `E2P = ∫|Σ_{a∈A} e(αP(a))|⁴`: ordered pairs of pairs of `A`
with equal `P`-sum. The Cauchy-Schwarz step `E3P ≤ N²·E2P` turns the `violCross` input into
`E2P ≪_ε M^ε N²`, which is weaker than any Hua-type sixth-moment statement. -/
noncomputable def E2P (A : Finset ℕ) (P : Polynomial ℤ) : ℕ :=
  (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun z : (ℕ × ℕ) × (ℕ × ℕ) =>
    (Polynomial.eval ((z.1.1 : ℤ)) P + Polynomial.eval ((z.1.2 : ℤ)) P)
      = (Polynomial.eval ((z.2.1 : ℤ)) P + Polynomial.eval ((z.2.2 : ℤ)) P))).card

/-- **Reconstruction at one coordinate**: a quadruple is determined by `x i` together with the
coordinates away from `i`. -/
theorem dropAt_cons (i : Fin 4) {x y : Fin 4 → ℕ} (hi : x i = y i) (h : dropAt i x = dropAt i y) :
    x = y := by
  funext m
  by_cases hmi : m = i
  · rw [hmi]
    exact hi
  · obtain ⟨k, hk'⟩ := exists_succAbove_eq i m (Ne.symm hmi)
    have h1 : dropAt i x k = dropAt i y k := congrFun h k
    simp only [dropAt, hk'] at h1
    exact h1

/-- `F0` in the `dropAt` form: the common endpoint cancels. -/
theorem f0_dropAt_cancel (A : Finset ℕ) (P : Polynomial ℤ) {q : (Fin 4 → ℕ) × (Fin 4 → ℕ)}
    (hq : q ∈ CubicSupport.D8.collisionSet A P) (i j : Fin 4) (hij : q.1 i = q.2 j) :
    (∑ k : Fin 3, Polynomial.eval ((dropAt i q.1 k : ℤ)) P)
      = (∑ k : Fin 3, Polynomial.eval ((dropAt j q.2 k : ℤ)) P) := by
  classical
  obtain ⟨-, hF0⟩ := Finset.mem_filter.mp hq
  have hF0' : (∑ m : Fin 4, Polynomial.eval ((q.1 m : ℤ)) P)
      = (∑ m : Fin 4, Polynomial.eval ((q.2 m : ℤ)) P) := by
    simpa [CubicSupport.D8.F0, CubicSupport.D8.psum] using hF0
  rw [sum_univ_eq_add_sum_succAbove i (fun m => Polynomial.eval ((q.1 m : ℤ)) P),
    sum_univ_eq_add_sum_succAbove j (fun m => Polynomial.eval ((q.2 m : ℤ)) P)] at hF0'
  simp only [dropAt]
  have hhead : Polynomial.eval ((q.1 i : ℤ)) P = Polynomial.eval ((q.2 j : ℤ)) P := by rw [hij]
  linarith [hF0', hhead]

/-- **Each `violCross` pattern costs `N · E3P`.** The injection is
`q ↦ (q.1 i, (dropAt i q.1, dropAt j q.2))`; injectivity is `dropAt_cons` on both sides. -/
theorem violCross_pat_card_le (A : Finset ℕ) (P : Polynomial ℤ) (i j : Fin 4) :
    ((CubicSupport.D8.collisionSet A P).filter (fun q => q.1 i = q.2 j)).card
      ≤ A.card * E3P A P := by
  classical
  set S := (CubicSupport.D8.collisionSet A P).filter (fun q => q.1 i = q.2 j) with hS
  set T := (A ×ˢ (boxN3 A ×ˢ boxN3 A).filter (fun z : (Fin 3 → ℕ) × (Fin 3 → ℕ) =>
    (∑ k : Fin 3, Polynomial.eval ((z.1 k : ℤ)) P)
      = (∑ k : Fin 3, Polynomial.eval ((z.2 k : ℤ)) P))) with hT
  have hmaps : ∀ q ∈ S, (q.1 i, (dropAt i q.1, dropAt j q.2)) ∈ T := by
    intro q hq
    rw [hS] at hq
    obtain ⟨hqcol, hqij⟩ := Finset.mem_filter.mp hq
    have hqbox : q.1 ∈ CubicSupport.D8.boxN A :=
      (Finset.mem_product.mp (Finset.mem_filter.mp hqcol).1).1
    have hqbox2 : q.2 ∈ CubicSupport.D8.boxN A :=
      (Finset.mem_product.mp (Finset.mem_filter.mp hqcol).1).2
    have hqA : ∀ m : Fin 4, q.1 m ∈ A := fun m => Fintype.mem_piFinset.mp hqbox m
    have hqA2 : ∀ m : Fin 4, q.2 m ∈ A := fun m => Fintype.mem_piFinset.mp hqbox2 m
    have hdrop1 : dropAt i q.1 ∈ boxN3 A := by
      rw [boxN3]
      exact Fintype.mem_piFinset.mpr (fun k => hqA _)
    have hdrop2 : dropAt j q.2 ∈ boxN3 A := by
      rw [boxN3]
      exact Fintype.mem_piFinset.mpr (fun k => hqA2 _)
    have hcancel := f0_dropAt_cancel A P hqcol i j hqij
    rw [hT]
    exact Finset.mem_product.mpr ⟨hqA i, Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hdrop1, hdrop2⟩, hcancel⟩⟩
  have hinj : ∀ q ∈ S, ∀ q' ∈ S, (q.1 i, (dropAt i q.1, dropAt j q.2))
      = (q'.1 i, (dropAt i q'.1, dropAt j q'.2)) → q = q' := by
    intro q hq q' hq' h
    rw [hS] at hq hq'
    obtain ⟨-, hqij⟩ := Finset.mem_filter.mp hq
    obtain ⟨-, hq'ij⟩ := Finset.mem_filter.mp hq'
    have ha : q.1 i = q'.1 i := congrArg Prod.fst h
    have hpair : (dropAt i q.1, dropAt j q.2) = (dropAt i q'.1, dropAt j q'.2) :=
      congrArg Prod.snd h
    have hd1 : dropAt i q.1 = dropAt i q'.1 := congrArg Prod.fst hpair
    have hd2 : dropAt j q.2 = dropAt j q'.2 := congrArg Prod.snd hpair
    have h1 : q.1 = q'.1 := dropAt_cons i ha hd1
    have ha2 : q.2 j = q'.2 j := by rw [← hqij, ha, hq'ij]
    have h2 : q.2 = q'.2 := dropAt_cons j ha2 hd2
    exact Prod.ext h1 h2
  refine le_trans (Finset.card_le_card_of_injOn
    (fun q => (q.1 i, (dropAt i q.1, dropAt j q.2))) hmaps hinj) ?_
  have hcard : T.card = A.card * E3P A P := by
    rw [hT, E3P, Finset.card_product]
  rw [hcard]

/-- `violCross` is covered by the sixteen cross patterns. -/
theorem violCross_subset_biUnion (A : Finset ℕ) (P : Polynomial ℤ) :
    CubicSupport.D8.violCross A P ⊆
      (Finset.univ.product Finset.univ).biUnion
        (fun t : Fin 4 × Fin 4 =>
          (CubicSupport.D8.collisionSet A P).filter (fun q => q.1 t.1 = q.2 t.2)) := by
  classical
  intro q hq
  obtain ⟨hqcol, hqnot⟩ := Finset.mem_filter.mp hq
  simp only [CubicSupport.D8.F1cross] at hqnot
  push_neg at hqnot
  obtain ⟨i, j, hij⟩ := hqnot
  exact Finset.mem_biUnion.mpr
    ⟨(i, j), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
      Finset.mem_filter.mpr ⟨hqcol, hij⟩⟩

/-- **The `violCross` count is at most `16 · N · E3P`.** -/
theorem violCross_card_le (A : Finset ℕ) (P : Polynomial ℤ) :
    (CubicSupport.D8.violCross A P).card ≤ 16 * (A.card * E3P A P) := by
  classical
  calc (CubicSupport.D8.violCross A P).card
      ≤ ((Finset.univ.product Finset.univ : Finset (Fin 4 × Fin 4)).biUnion
          (fun t => (CubicSupport.D8.collisionSet A P).filter
            (fun q => q.1 t.1 = q.2 t.2))).card :=
        Finset.card_le_card (violCross_subset_biUnion A P)
    _ ≤ ∑ t ∈ (Finset.univ.product Finset.univ : Finset (Fin 4 × Fin 4)),
          ((CubicSupport.D8.collisionSet A P).filter
            (fun q => q.1 t.1 = q.2 t.2)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _t ∈ (Finset.univ.product Finset.univ : Finset (Fin 4 × Fin 4)),
          (A.card * E3P A P) :=
        Finset.sum_le_sum (fun t _ => violCross_pat_card_le A P t.1 t.2)
    _ = (Finset.univ.product Finset.univ : Finset (Fin 4 × Fin 4)).card
          * (A.card * E3P A P) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ = 16 * (A.card * E3P A P) := by
        have h16 : (Finset.univ.product Finset.univ : Finset (Fin 4 × Fin 4)).card = 16 := by
          simp [Finset.card_product, Fintype.card_prod, Fintype.card_fin]
        rw [h16]

/-- **The `violCross` row, conditional on a three-variable `P`-sum energy bound.**

The remaining input is `E3P A P ≪_ε M^ε · N³`. Since `violCross` costs `16·N·E3P` and `N5Bound`
only asks for `N⁵`, the exponent `N⁴` would already suffice — the hypothesis here is one power
stronger than necessary.

**This is *not* Hua's lemma.** Hua is an interval statement (`Σ_{x≤N}`), whereas `A ⊆ [1,M]`
here is an arbitrary subset. The interval version only yields `E3P ≪ M^{3+ε}`, which suffices just
for dense `A` (`N ≳ M^{3/4}`). The intended sharper route is the Cauchy-Schwarz step
`E3P ≤ N²·E2P` followed by `E2P ≪_ε M^ε N²` (the fourth moment). Either way the input is strictly
weaker than the frozen four-variable `D8`. -/
theorem violCross_N5Bound_of_E3P (P : Polynomial ℤ)
    (hE : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ), 2 ≤ M → ∀ A : Finset ℕ,
      A ⊆ Finset.Icc 1 M → (E3P A P : ℝ) ≤ C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3) :
    CubicSupport.D8.N5Bound (fun A => CubicSupport.D8.violCross A P) := by
  classical
  intro ε hε
  obtain ⟨C, hCpos, hC⟩ := hE ε hε
  refine ⟨16 * C, by positivity, ?_⟩
  intro M hM A hA
  have hbound := violCross_card_le A P
  have hE3 := hC M hM A hA
  have hcast : ((CubicSupport.D8.violCross A P).card : ℝ)
      ≤ 16 * ((A.card : ℝ) * (E3P A P : ℝ)) := by
    have h' : ((16 * (A.card * E3P A P) : ℕ) : ℝ)
        = 16 * ((A.card : ℝ) * (E3P A P : ℝ)) := by
      push_cast
      ring
    calc ((CubicSupport.D8.violCross A P).card : ℝ)
        ≤ ((16 * (A.card * E3P A P) : ℕ) : ℝ) := by exact_mod_cast hbound
      _ = 16 * ((A.card : ℝ) * (E3P A P : ℝ)) := h'
  have hNR : (0 : ℝ) ≤ (A.card : ℝ) := by positivity
  have hMR : (0 : ℝ) ≤ (M : ℝ) := by positivity
  have hmε : (0 : ℝ) ≤ (M : ℝ) ^ ε := by positivity
  by_cases hN : A.card = 0
  · have h1 : ((A.card : ℝ) * (E3P A P : ℝ)) = 0 := by
      rw [hN]
      ring
    have h2 : (16 * C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5) = 0 := by
      rw [hN]
      ring
    rw [h2]
    have hh := hcast
    rw [h1] at hh
    linarith [hh]
  · have hN1 : (1 : ℝ) ≤ (A.card : ℝ) := by
      have h : 1 ≤ A.card := Nat.one_le_iff_ne_zero.mpr hN
      exact_mod_cast h
    have hstep : 16 * ((A.card : ℝ) * (E3P A P : ℝ))
        ≤ 16 * ((A.card : ℝ) * (C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3)) := by
      have hh : (A.card : ℝ) * (E3P A P : ℝ)
          ≤ (A.card : ℝ) * (C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3) :=
        mul_le_mul_of_nonneg_left hE3 hNR
      linarith [hh]
    have hpow : (A.card : ℝ) ^ 4 ≤ (A.card : ℝ) ^ 5 := by
      have h := pow_le_pow_right₀ hN1 (by norm_num : 4 ≤ 5)
      exact h
    have hfin : 16 * ((A.card : ℝ) * (C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3))
        ≤ 16 * C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5 := by
      have h4 : (A.card : ℝ) * ((A.card : ℝ) ^ 3) = (A.card : ℝ) ^ 4 := by ring
      have : 16 * ((A.card : ℝ) * (C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3))
          = 16 * C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4 := by ring
      rw [this]
      have hcc : (0 : ℝ) ≤ 16 * C * (M : ℝ) ^ ε := by positivity
      exact mul_le_mul_of_nonneg_left hpow hcc
    linarith [hcast, hstep, hfin]

/-! #### The `F5` row: the witness-triple count (CMR `01_D8_*` §4)

CMR fixes `x₁, x₂`, puts `h = P(x₁) + P(x₂)`, and observes that for `h ≠ 0` the pairs
`(t, x₃)` with `P(t) − P(x₃) = h` are controlled by the nonzero-difference bound
(`diff_count_le`): at most `4τ(|h|) ≪ M^η`. Hence the witness quadruples number `≪ N² · M^η`,
the `O(M^η N²)` of the table. -/

/-- The value of a cubic given by its coefficients. -/
def valf (a3 a2 a1 a0 z : ℤ) : ℤ := a3 * z ^ 3 + a2 * z ^ 2 + a1 * z + a0

/-- The `F5` witness set: quadruples `(x₁,x₂,t,x₃)` with `P(t) − P(x₃) = P(x₁) + P(x₂) ≠ 0`. -/
def f5Set (a3 a2 a1 a0 : ℤ) (A : Finset ℤ) : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
  ((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun q : (ℤ × ℤ) × (ℤ × ℤ) =>
    valf a3 a2 a1 a0 q.2.1 - valf a3 a2 a1 a0 q.2.2
        = valf a3 a2 a1 a0 q.1.1 + valf a3 a2 a1 a0 q.1.2
      ∧ (valf a3 a2 a1 a0 q.1.1 + valf a3 a2 a1 a0 q.1.2) ≠ 0)

/-- **The `F5` witness count**: `≪ N² · D`. -/
theorem f5_witness_count (a3 a2 a1 a0 : ℤ) (ha3 : a3 ≠ 0) (A : Finset ℤ) (D : ℕ)
    (hD : ∀ h : ℤ, h ≠ 0 → 4 * h.natAbs.divisors.card ≤ D) :
    (f5Set a3 a2 a1 a0 A).card ≤ A.card ^ 2 * D := by
  classical
  have hfib : ∀ k ∈ (f5Set a3 a2 a1 a0 A).image (fun q => q.1),
      ((f5Set a3 a2 a1 a0 A).filter (fun q => q.1 = k)).card ≤ D := by
    intro k _
    set T := (f5Set a3 a2 a1 a0 A).filter (fun q => q.1 = k) with hT
    by_cases hzero : valf a3 a2 a1 a0 k.1 + valf a3 a2 a1 a0 k.2 = 0
    · have hemp : T = ∅ := by
        refine Finset.eq_empty_iff_forall_notMem.mpr ?_
        intro q hq
        obtain ⟨hqS, hqk⟩ := Finset.mem_filter.mp hq
        obtain ⟨-, -, hqne⟩ := Finset.mem_filter.mp hqS
        rw [hqk] at hqne
        exact hqne hzero
      rw [hemp]
      exact Nat.zero_le _
    · have hsub : T.image (fun q => q.2) ⊆ (A.product A).filter (fun p : ℤ × ℤ =>
          valf a3 a2 a1 a0 p.1 - valf a3 a2 a1 a0 p.2
            = valf a3 a2 a1 a0 k.1 + valf a3 a2 a1 a0 k.2) := by
        intro pp hp
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
        obtain ⟨hqS, hqk⟩ := Finset.mem_filter.mp hq
        obtain ⟨hqbox, hqeq, -⟩ := Finset.mem_filter.mp hqS
        obtain ⟨-, hq2⟩ := Finset.mem_product.mp hqbox
        obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hq2
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp1, hp2⟩, ?_⟩
        rw [hqk] at hqeq
        exact hqeq
      have hinj : ∀ q ∈ T, ∀ q' ∈ T, q.2 = q'.2 → q = q' := by
        intro q hq q' hq' heq
        obtain ⟨-, hqk⟩ := Finset.mem_filter.mp hq
        obtain ⟨-, hq'k⟩ := Finset.mem_filter.mp hq'
        exact Prod.ext (by rw [hqk, hq'k]) heq
      have hle : T.card ≤ (T.image (fun q => q.2)).card :=
        Finset.card_le_card_of_injOn (fun q => q.2)
          (fun q hq => Finset.mem_image_of_mem _ hq) hinj
      calc T.card ≤ (T.image (fun q => q.2)).card := hle
        _ ≤ ((A.product A).filter (fun p : ℤ × ℤ =>
              valf a3 a2 a1 a0 p.1 - valf a3 a2 a1 a0 p.2
                = valf a3 a2 a1 a0 k.1 + valf a3 a2 a1 a0 k.2)).card :=
            Finset.card_le_card hsub
        _ ≤ 4 * (valf a3 a2 a1 a0 k.1 + valf a3 a2 a1 a0 k.2).natAbs.divisors.card :=
            CubicSupport.diff_count_le a3 a2 a1 a0 ha3 A _ hzero
        _ ≤ D := hD _ hzero
  have himage : ((f5Set a3 a2 a1 a0 A).image (fun q => q.1)).card ≤ A.card ^ 2 := by
    have hsub : (f5Set a3 a2 a1 a0 A).image (fun q => q.1) ⊆ A ×ˢ A := by
      intro k hk
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hk
      exact (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1
    calc ((f5Set a3 a2 a1 a0 A).image (fun q => q.1)).card ≤ (A ×ˢ A).card :=
          Finset.card_le_card hsub
      _ = A.card ^ 2 := by rw [Finset.card_product]; ring
  calc (f5Set a3 a2 a1 a0 A).card
      = ∑ k ∈ (f5Set a3 a2 a1 a0 A).image (fun q => q.1),
          ((f5Set a3 a2 a1 a0 A).filter (fun q => q.1 = k)).card :=
        Finset.card_eq_sum_card_fiberwise (fun q hq => Finset.mem_image_of_mem _ hq)
    _ ≤ ∑ k ∈ (f5Set a3 a2 a1 a0 A).image (fun q => q.1), D := Finset.sum_le_sum hfib
    _ = ((f5Set a3 a2 a1 a0 A).image (fun q => q.1)).card * D := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ A.card ^ 2 * D := Nat.mul_le_mul_right _ himage

/-- The number of pairs of `A` with a prescribed sum (CMR's `c_A(l)`). -/
def addPair (A : Finset ℤ) (l : ℤ) : ℕ :=
  ((A ×ˢ A).filter (fun p : ℤ × ℤ => p.1 + p.2 = l)).card

/-- The sums attained by pairs of `A`. -/
def addSumImage (A : Finset ℤ) : Finset ℤ :=
  (A ×ˢ A).image (fun p : ℤ × ℤ => p.1 + p.2)

/-- **The `F2` additive energy**: the quadruples `(x₁,x₂,y₁,y₂)` with `x₁ + x₂ = y₁ + y₂`
number `Σ_l c_A(l)²` — CMR's `Σ_l c_A(l) c'_A(−l)` with the two pair counts coinciding. -/
theorem pair_sum_energy_eq (A : Finset ℤ) :
    (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun q : (ℤ × ℤ) × (ℤ × ℤ) =>
        q.1.1 + q.1.2 = q.2.1 + q.2.2)).card
      = ∑ l ∈ addSumImage A, (addPair A l) ^ 2 := by
  unfold addPair addSumImage
  have hcard := Finset.card_eq_sum_card_fiberwise
    (s := ((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun q : (ℤ × ℤ) × (ℤ × ℤ) =>
      q.1.1 + q.1.2 = q.2.1 + q.2.2))
    (f := fun q : (ℤ × ℤ) × (ℤ × ℤ) => q.1.1 + q.1.2)
    (t := (A ×ˢ A).image (fun p : ℤ × ℤ => p.1 + p.2))
    (fun q hq => Finset.mem_image_of_mem _
      (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1)
  rw [hcard]
  refine Finset.sum_congr rfl (fun t ht => ?_)
  have hfib : ((((A ×ˢ A) ×ˢ (A ×ˢ A)).filter
      (fun q : (ℤ × ℤ) × (ℤ × ℤ) => q.1.1 + q.1.2 = q.2.1 + q.2.2)).filter
      (fun q : (ℤ × ℤ) × (ℤ × ℤ) => q.1.1 + q.1.2 = t))
      = ((A ×ˢ A).filter (fun p : ℤ × ℤ => p.1 + p.2 = t))
        ×ˢ ((A ×ˢ A).filter (fun p : ℤ × ℤ => p.1 + p.2 = t)) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_product]
    constructor
    · intro h
      obtain ⟨⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, h5⟩, h6⟩ := h
      exact ⟨⟨⟨h1, h2⟩, h6⟩, ⟨⟨h3, h4⟩, by omega⟩⟩
    · intro h
      obtain ⟨⟨⟨h1, h2⟩, h6⟩, ⟨⟨h3, h4⟩, h7⟩⟩ := h
      exact ⟨⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, by omega⟩, h6⟩
  rw [hfib, show (((A ×ˢ A).filter (fun p : ℤ × ℤ => p.1 + p.2 = t))
        ×ˢ ((A ×ˢ A).filter (fun p : ℤ × ℤ => p.1 + p.2 = t))).card
      = ((A ×ˢ A).filter (fun p : ℤ × ℤ => p.1 + p.2 = t)).card
        * ((A ×ˢ A).filter (fun p : ℤ × ℤ => p.1 + p.2 = t)).card
      from Finset.card_product _ _]
  ring

/-- The number of pairs of `A` with a prescribed two-square sum. -/
def sqPair (A : Finset ℤ) (m : ℤ) : ℕ :=
  ((A ×ˢ A).filter (fun p : ℤ × ℤ => p.1 ^ 2 + p.2 ^ 2 = m)).card

/-- The two-square sums attained by pairs of `A`. -/
def sqSumImage (A : Finset ℤ) : Finset ℤ :=
  (A ×ˢ A).image (fun p : ℤ × ℤ => p.1 ^ 2 + p.2 ^ 2)

/-- **The `F3` two-square energy**: the quadruples `(x₁,x₂,y₁,y₂)` with
`x₁² + x₂² = y₁² + y₂²` number `Σ_m c^{(2)}_A(m)²`. Together with a two-square
representation bound `c^{(2)}_A(m) ≪ M^η` this gives CMR's `N⁴` (indeed `M^η N²`) for the
`F3` row. -/
theorem sq_pair_energy_eq (A : Finset ℤ) :
    (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun q : (ℤ × ℤ) × (ℤ × ℤ) =>
        q.1.1 ^ 2 + q.1.2 ^ 2 = q.2.1 ^ 2 + q.2.2 ^ 2)).card
      = ∑ m ∈ sqSumImage A, (sqPair A m) ^ 2 := by
  unfold sqPair sqSumImage
  have hcard := Finset.card_eq_sum_card_fiberwise
    (s := ((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun q : (ℤ × ℤ) × (ℤ × ℤ) =>
      q.1.1 ^ 2 + q.1.2 ^ 2 = q.2.1 ^ 2 + q.2.2 ^ 2))
    (f := fun q : (ℤ × ℤ) × (ℤ × ℤ) => q.1.1 ^ 2 + q.1.2 ^ 2)
    (t := (A ×ˢ A).image (fun p : ℤ × ℤ => p.1 ^ 2 + p.2 ^ 2))
    (fun q hq => Finset.mem_image_of_mem _
      (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1)
  rw [hcard]
  refine Finset.sum_congr rfl (fun t ht => ?_)
  have hfib : ((((A ×ˢ A) ×ˢ (A ×ˢ A)).filter
      (fun q : (ℤ × ℤ) × (ℤ × ℤ) => q.1.1 ^ 2 + q.1.2 ^ 2 = q.2.1 ^ 2 + q.2.2 ^ 2)).filter
      (fun q : (ℤ × ℤ) × (ℤ × ℤ) => q.1.1 ^ 2 + q.1.2 ^ 2 = t))
      = ((A ×ˢ A).filter (fun p : ℤ × ℤ => p.1 ^ 2 + p.2 ^ 2 = t))
        ×ˢ ((A ×ˢ A).filter (fun p : ℤ × ℤ => p.1 ^ 2 + p.2 ^ 2 = t)) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_product]
    constructor
    · intro h
      obtain ⟨⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, h5⟩, h6⟩ := h
      exact ⟨⟨⟨h1, h2⟩, h6⟩, ⟨⟨h3, h4⟩, by omega⟩⟩
    · intro h
      obtain ⟨⟨⟨h1, h2⟩, h6⟩, ⟨⟨h3, h4⟩, h7⟩⟩ := h
      exact ⟨⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, by omega⟩, h6⟩
  rw [hfib, show (((A ×ˢ A).filter (fun p : ℤ × ℤ => p.1 ^ 2 + p.2 ^ 2 = t))
        ×ˢ ((A ×ˢ A).filter (fun p : ℤ × ℤ => p.1 ^ 2 + p.2 ^ 2 = t))).card
      = ((A ×ˢ A).filter (fun p : ℤ × ℤ => p.1 ^ 2 + p.2 ^ 2 = t)).card
        * ((A ×ˢ A).filter (fun p : ℤ × ℤ => p.1 ^ 2 + p.2 ^ 2 = t)).card
      from Finset.card_product _ _]
  ring

/-! #### The Cauchy–Schwarz step `E3P ≤ N² · E2P` (Young's inequality for `r₃ = r₂ * r₁`)

`r₃(t)` counts the triples of `A` whose `P`-values sum to `t`, `r₂(u)` the pairs. Splitting a triple
by its last coordinate gives `r₃(t) = Σ_{c∈A} r₂(t − P(c))`; Cauchy–Schwarz over the `|A|` terms
then gives `r₃(t)² ≤ N · Σ_c r₂(t − P(c))²`, and summing over `t` and exchanging the order of
summation gives `E3P ≤ N² · E2P`. -/

/-- The `P`-value sum of a triple. -/
def Psum3 (P : Polynomial ℤ) (z : Fin 3 → ℕ) : ℤ :=
  ∑ k : Fin 3, Polynomial.eval ((z k : ℤ)) P

/-- The `P`-value sum of a pair. -/
def Psum2 (P : Polynomial ℤ) (p : ℕ × ℕ) : ℤ :=
  Polynomial.eval ((p.1 : ℤ)) P + Polynomial.eval ((p.2 : ℤ)) P

/-- The `P`-value sums attained by triples of `A`. -/
def im3 (A : Finset ℕ) (P : Polynomial ℤ) : Finset ℤ :=
  (boxN3 A).image (Psum3 P)

/-- The `P`-value sums attained by pairs of `A`. -/
def im2 (A : Finset ℕ) (P : Polynomial ℤ) : Finset ℤ :=
  (A ×ˢ A).image (Psum2 P)

/-- The number of triples of `A` with `P`-value sum `t`. -/
noncomputable def r3 (A : Finset ℕ) (P : Polynomial ℤ) (t : ℤ) : ℕ :=
  ((boxN3 A).filter (fun z => Psum3 P z = t)).card

/-- The number of pairs of `A` with `P`-value sum `u`. -/
noncomputable def r2 (A : Finset ℕ) (P : Polynomial ℤ) (u : ℤ) : ℕ :=
  ((A ×ˢ A).filter (fun p => Psum2 P p = u)).card

/-- `E3P = Σ_t r₃(t)²`. -/
theorem E3P_eq_sum_r3 (A : Finset ℕ) (P : Polynomial ℤ) :
    E3P A P = ∑ t ∈ im3 A P, (r3 A P t) ^ 2 := by
  unfold E3P im3 r3 Psum3
  have hcard := Finset.card_eq_sum_card_fiberwise
    (s := (boxN3 A ×ˢ boxN3 A).filter (fun z : (Fin 3 → ℕ) × (Fin 3 → ℕ) =>
      (∑ k : Fin 3, Polynomial.eval ((z.1 k : ℤ)) P)
        = (∑ k : Fin 3, Polynomial.eval ((z.2 k : ℤ)) P)))
    (f := fun z : (Fin 3 → ℕ) × (Fin 3 → ℕ) => ∑ k : Fin 3, Polynomial.eval ((z.1 k : ℤ)) P)
    (t := (boxN3 A).image (fun z : Fin 3 → ℕ => ∑ k : Fin 3, Polynomial.eval ((z k : ℤ)) P))
    (fun z hz => Finset.mem_image_of_mem _
      (Finset.mem_product.mp (Finset.mem_filter.mp hz).1).1)
  rw [hcard]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  have hfib : (((boxN3 A ×ˢ boxN3 A).filter (fun z : (Fin 3 → ℕ) × (Fin 3 → ℕ) =>
        (∑ k : Fin 3, Polynomial.eval ((z.1 k : ℤ)) P)
          = (∑ k : Fin 3, Polynomial.eval ((z.2 k : ℤ)) P))).filter
        (fun z : (Fin 3 → ℕ) × (Fin 3 → ℕ) =>
          (∑ k : Fin 3, Polynomial.eval ((z.1 k : ℤ)) P) = t))
      = ((boxN3 A).filter (fun z : Fin 3 → ℕ =>
            (∑ k : Fin 3, Polynomial.eval ((z k : ℤ)) P) = t))
        ×ˢ ((boxN3 A).filter (fun z : Fin 3 → ℕ =>
            (∑ k : Fin 3, Polynomial.eval ((z k : ℤ)) P) = t)) := by
    have hstep1 : (((boxN3 A ×ˢ boxN3 A).filter (fun z : (Fin 3 → ℕ) × (Fin 3 → ℕ) =>
          (∑ k : Fin 3, Polynomial.eval ((z.1 k : ℤ)) P)
            = (∑ k : Fin 3, Polynomial.eval ((z.2 k : ℤ)) P))).filter
          (fun z : (Fin 3 → ℕ) × (Fin 3 → ℕ) =>
            (∑ k : Fin 3, Polynomial.eval ((z.1 k : ℤ)) P) = t))
        = (boxN3 A ×ˢ boxN3 A).filter (fun z : (Fin 3 → ℕ) × (Fin 3 → ℕ) =>
            (∑ k : Fin 3, Polynomial.eval ((z.1 k : ℤ)) P) = t
              ∧ (∑ k : Fin 3, Polynomial.eval ((z.2 k : ℤ)) P) = t) := by
      rw [Finset.filter_filter]
      refine Finset.filter_congr ?_
      rintro ⟨z1, z2⟩ -
      simp only
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h2, h1 ▸ h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1.trans h2.symm, h1⟩
    have hstep2 := Finset.filter_product (s := boxN3 A) (t := boxN3 A)
      (p := fun z : Fin 3 → ℕ => (∑ k : Fin 3, Polynomial.eval ((z k : ℤ)) P) = t)
      (q := fun z : Fin 3 → ℕ => (∑ k : Fin 3, Polynomial.eval ((z k : ℤ)) P) = t)
    rw [hstep1, hstep2]
  rw [hfib, show (((boxN3 A).filter (fun z : Fin 3 → ℕ =>
        (∑ k : Fin 3, Polynomial.eval ((z k : ℤ)) P) = t))
      ×ˢ ((boxN3 A).filter (fun z : Fin 3 → ℕ =>
        (∑ k : Fin 3, Polynomial.eval ((z k : ℤ)) P) = t))).card
      = ((boxN3 A).filter (fun z : Fin 3 → ℕ =>
          (∑ k : Fin 3, Polynomial.eval ((z k : ℤ)) P) = t)).card
        * ((boxN3 A).filter (fun z : Fin 3 → ℕ =>
          (∑ k : Fin 3, Polynomial.eval ((z k : ℤ)) P) = t)).card
      from Finset.card_product _ _]
  ring

/-- `E2P = Σ_u r₂(u)²`. -/
theorem E2P_eq_sum_r2 (A : Finset ℕ) (P : Polynomial ℤ) :
    E2P A P = ∑ u ∈ im2 A P, (r2 A P u) ^ 2 := by
  unfold E2P im2 r2 Psum2
  have hcard := Finset.card_eq_sum_card_fiberwise
    (s := ((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun z : (ℕ × ℕ) × (ℕ × ℕ) =>
      (Polynomial.eval ((z.1.1 : ℤ)) P + Polynomial.eval ((z.1.2 : ℤ)) P)
        = (Polynomial.eval ((z.2.1 : ℤ)) P + Polynomial.eval ((z.2.2 : ℤ)) P)))
    (f := fun z : (ℕ × ℕ) × (ℕ × ℕ) =>
      Polynomial.eval ((z.1.1 : ℤ)) P + Polynomial.eval ((z.1.2 : ℤ)) P)
    (t := (A ×ˢ A).image (fun p : ℕ × ℕ =>
      Polynomial.eval ((p.1 : ℤ)) P + Polynomial.eval ((p.2 : ℤ)) P))
    (fun z hz => Finset.mem_image_of_mem _
      (Finset.mem_product.mp (Finset.mem_filter.mp hz).1).1)
  rw [hcard]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  have hfib : ((((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun z : (ℕ × ℕ) × (ℕ × ℕ) =>
        (Polynomial.eval ((z.1.1 : ℤ)) P + Polynomial.eval ((z.1.2 : ℤ)) P)
          = (Polynomial.eval ((z.2.1 : ℤ)) P + Polynomial.eval ((z.2.2 : ℤ)) P))).filter
        (fun z : (ℕ × ℕ) × (ℕ × ℕ) =>
          (Polynomial.eval ((z.1.1 : ℤ)) P + Polynomial.eval ((z.1.2 : ℤ)) P) = u))
      = (((A ×ˢ A).filter (fun p : ℕ × ℕ =>
            Polynomial.eval ((p.1 : ℤ)) P + Polynomial.eval ((p.2 : ℤ)) P = u))
        ×ˢ ((A ×ˢ A).filter (fun p : ℕ × ℕ =>
            Polynomial.eval ((p.1 : ℤ)) P + Polynomial.eval ((p.2 : ℤ)) P = u))) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_product]
    constructor
    · intro h
      obtain ⟨⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, h5⟩, h6⟩ := h
      exact ⟨⟨⟨h1, h2⟩, h6⟩, ⟨⟨h3, h4⟩, by omega⟩⟩
    · intro h
      obtain ⟨⟨⟨h1, h2⟩, h6⟩, ⟨⟨h3, h4⟩, h7⟩⟩ := h
      exact ⟨⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, by omega⟩, h6⟩
  rw [hfib, show ((((A ×ˢ A).filter (fun p : ℕ × ℕ =>
          Polynomial.eval ((p.1 : ℤ)) P + Polynomial.eval ((p.2 : ℤ)) P = u))
        ×ˢ ((A ×ˢ A).filter (fun p : ℕ × ℕ =>
          Polynomial.eval ((p.1 : ℤ)) P + Polynomial.eval ((p.2 : ℤ)) P = u)))).card
      = ((A ×ˢ A).filter (fun p : ℕ × ℕ =>
          Polynomial.eval ((p.1 : ℤ)) P + Polynomial.eval ((p.2 : ℤ)) P = u)).card
        * ((A ×ˢ A).filter (fun p : ℕ × ℕ =>
          Polynomial.eval ((p.1 : ℤ)) P + Polynomial.eval ((p.2 : ℤ)) P = u)).card
      from Finset.card_product _ _]
  ring

/-- A nonzero pair fibre forces the value to be attained. -/
theorem r2_ne_zero_mem_im2 {A : Finset ℕ} {P : Polynomial ℤ} {u : ℤ}
    (h : r2 A P u ≠ 0) : u ∈ im2 A P := by
  classical
  unfold r2 at h
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h)
  obtain ⟨hpbox, hpeq⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_image.mpr ⟨p, hpbox, hpeq⟩

/-- **Splitting a triple by its last coordinate**: `r₃(t) = Σ_{c ∈ A} r₂(t − P(c))`. -/
theorem r3_eq_sum_r2 (A : Finset ℕ) (P : Polynomial ℤ) (t : ℤ) :
    r3 A P t = ∑ c ∈ A, r2 A P (t - Polynomial.eval ((c : ℤ)) P) := by
  classical
  unfold r3 r2 Psum3 Psum2
  have hcard := Finset.card_eq_sum_card_fiberwise
    (s := (boxN3 A).filter (fun z : Fin 3 → ℕ =>
      (∑ k : Fin 3, Polynomial.eval ((z k : ℤ)) P) = t))
    (f := fun z : Fin 3 → ℕ => z 2)
    (t := A)
    (fun z hz => by
      have hbox := (Finset.mem_filter.mp hz).1
      exact Fintype.mem_piFinset.mp hbox 2)
  rw [hcard]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  have hfib : ((boxN3 A).filter (fun z : Fin 3 → ℕ =>
        (∑ k : Fin 3, Polynomial.eval ((z k : ℤ)) P) = t)).filter (fun z => z 2 = c)
      = (boxN3 A).filter (fun z : Fin 3 → ℕ =>
          (∑ k : Fin 3, Polynomial.eval ((z k : ℤ)) P) = t ∧ z 2 = c) := by
    ext z
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.1.2, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩
  rw [hfib]
  refine Finset.card_bij (fun z _ => (z 0, z 1)) ?_ ?_ ?_
  · intro z hz
    obtain ⟨hbox, hsum, hlast⟩ := Finset.mem_filter.mp hz
    have h0 : z 0 ∈ A := Fintype.mem_piFinset.mp hbox 0
    have h1 : z 1 ∈ A := Fintype.mem_piFinset.mp hbox 1
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h0, h1⟩, ?_⟩
    have h3 : (∑ k : Fin 3, Polynomial.eval ((z k : ℤ)) P)
        = Polynomial.eval ((z 0 : ℤ)) P + Polynomial.eval ((z 1 : ℤ)) P
          + Polynomial.eval ((z 2 : ℤ)) P := by
      rw [Fin.sum_univ_three]
    rw [h3, hlast] at hsum
    simp only [Psum2]
    linarith
  · intro z hz z' hz' heq
    obtain ⟨-, -, hlast⟩ := Finset.mem_filter.mp hz
    obtain ⟨-, -, hlast'⟩ := Finset.mem_filter.mp hz'
    have e0 : z 0 = z' 0 := by simpa using congrArg Prod.fst heq
    have e1 : z 1 = z' 1 := by simpa using congrArg Prod.snd heq
    funext k
    have h2 : z 2 = z' 2 := hlast.trans hlast'.symm
    match k with
    | ⟨0, _⟩ => exact e0
    | ⟨1, _⟩ => exact e1
    | ⟨2, _⟩ => exact h2
  · intro w hw
    obtain ⟨hwbox, hwp⟩ := Finset.mem_filter.mp hw
    obtain ⟨hw0, hw1⟩ := Finset.mem_product.mp hwbox
    refine ⟨![w.1, w.2, c], ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · refine Fintype.mem_piFinset.mpr ?_
        intro k
        refine Fin.cases (by simpa using hw0) (fun k' => ?_) k
        refine Fin.cases (by simpa using hw1) (fun _ => by simpa using ‹c ∈ A›) k'
      · rw [Fin.sum_univ_three]
        have e0 : (![w.1, w.2, c] : Fin 3 → Nat) 0 = w.1 := rfl
        have e1 : (![w.1, w.2, c] : Fin 3 → Nat) 1 = w.2 := rfl
        have e2 : (![w.1, w.2, c] : Fin 3 → Nat) 2 = c := rfl
        refine ⟨?_, rfl⟩
        have hwp' : Polynomial.eval ((w.1 : ℤ)) P + Polynomial.eval ((w.2 : ℤ)) P
            = t - Polynomial.eval ((c : ℤ)) P := hwp
        rw [e0, e1, e2]
        linarith [hwp']
    · simp

/-- **The Cauchy–Schwarz step**: `E3P ≤ N² · E2P`. -/
theorem E3P_le_Nsq_mul_E2P (A : Finset ℕ) (P : Polynomial ℤ) :
    E3P A P ≤ A.card ^ 2 * E2P A P := by
  classical
  have hshift : ∀ c : ℕ, (∑ t ∈ im3 A P,
        (r2 A P (t - Polynomial.eval ((c : ℤ)) P)) ^ 2)
      ≤ ∑ u ∈ im2 A P, (r2 A P u) ^ 2 := by
    intro c
    set d : ℤ := Polynomial.eval ((c : ℤ)) P with hd
    -- terms with `t - d` unattached vanish, so only the filtered part counts
    have hfilter : (∑ t ∈ (im3 A P).filter (fun t => r2 A P (t - d) ≠ 0),
          (r2 A P (t - d)) ^ 2)
        = ∑ t ∈ im3 A P, (r2 A P (t - d)) ^ 2 := by
      refine Finset.sum_filter_of_ne ?_
      intro t _ htne
      intro h0
      exact htne (by rw [h0]; ring)
    -- the shift is injective on `im3` and lands in `im2` on the nonzero part
    have hinj : ∀ t ∈ (im3 A P).filter (fun t => r2 A P (t - d) ≠ 0),
        ∀ t' ∈ (im3 A P).filter (fun t => r2 A P (t - d) ≠ 0),
        t - d = t' - d → t = t' := by
      intro t _ t' _ heq
      linarith
    have himage : ((im3 A P).filter (fun t => r2 A P (t - d) ≠ 0)).image (fun t => t - d)
        ⊆ im2 A P := by
      intro u hu
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hu
      exact r2_ne_zero_mem_im2 (Finset.mem_filter.mp ht).2
    calc (∑ t ∈ im3 A P, (r2 A P (t - d)) ^ 2)
        = ∑ t ∈ (im3 A P).filter (fun t => r2 A P (t - d) ≠ 0),
            (r2 A P (t - d)) ^ 2 := hfilter.symm
      _ = ∑ u ∈ ((im3 A P).filter (fun t => r2 A P (t - d) ≠ 0)).image (fun t => t - d),
            (r2 A P u) ^ 2 := by
          rw [← Finset.sum_image (f := fun u : ℤ => (r2 A P u) ^ 2)
            (g := fun t : ℤ => t - d)]
          · intro t ht t' ht' heq
            exact hinj t ht t' ht' heq
      _ ≤ ∑ u ∈ im2 A P, (r2 A P u) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg himage (fun _ _ _ => Nat.zero_le _)
  -- Cauchy–Schwarz on the last coordinate, then exchange the sums
  have step : ∀ t : ℤ,
      (r3 A P t) ^ 2 ≤ A.card * ∑ c ∈ A, (r2 A P (t - Polynomial.eval ((c : ℤ)) P)) ^ 2 := by
    intro t
    rw [r3_eq_sum_r2]
    have h := Finset.sum_mul_sq_le_sq_mul_sq (s := A) (f := fun _ : ℕ => (1 : ℕ))
      (g := fun c : ℕ => r2 A P (t - Polynomial.eval ((c : ℤ)) P))
    simpa using h
  calc E3P A P = ∑ t ∈ im3 A P, (r3 A P t) ^ 2 := by rw [E3P_eq_sum_r3]
    _ ≤ ∑ t ∈ im3 A P, A.card * ∑ c ∈ A,
          (r2 A P (t - Polynomial.eval ((c : ℤ)) P)) ^ 2 :=
        Finset.sum_le_sum (fun t _ => step t)
    _ = A.card * ∑ t ∈ im3 A P, ∑ c ∈ A,
          (r2 A P (t - Polynomial.eval ((c : ℤ)) P)) ^ 2 := by
        rw [Finset.mul_sum]
    _ = A.card * ∑ c ∈ A, ∑ t ∈ im3 A P,
          (r2 A P (t - Polynomial.eval ((c : ℤ)) P)) ^ 2 := by
        rw [Finset.sum_comm]
    _ ≤ A.card * ∑ c ∈ A, ∑ u ∈ im2 A P, (r2 A P u) ^ 2 := by
        refine Nat.mul_le_mul_left _ (Finset.sum_le_sum (fun c _ => hshift c))
    _ = A.card * ∑ c ∈ A, E2P A P := by
        rw [E2P_eq_sum_r2]
    _ = A.card * (A.card * E2P A P) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ = A.card ^ 2 * E2P A P := by ring

/-- **The `violCross` row, conditional on the two-variable `P`-sum energy bound.**

The single remaining input is

`E2P A P ≪_ε M^ε · N²`

for arbitrary `A ⊆ [1,M]` with `N = |A|` — the fourth moment `∫|Σ_{a∈A} e(αP(a))|⁴`. This is
strictly weaker than **any** Hua-type sixth-moment statement, and it is *not* implied by Hua's
interval lemma alone (that only yields `M^{2+ε}`, enough only for dense `A`).

The chain is

`|violCross| ≤ 16·N·E3P ≤ 16·N³·E2P`  (the middle step is `E3P_le_Nsq_mul_E2P`),

so `16·N³·(C·M^ε·N²) = 16C·M^ε·N⁵` — exactly the `N5Bound` shape, with no case split needed. -/
theorem violCross_N5Bound_of_E2P (P : Polynomial ℤ)
    (hE : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ), 2 ≤ M → ∀ A : Finset ℕ,
      A ⊆ Finset.Icc 1 M → (E2P A P : ℝ) ≤ C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 2) :
    CubicSupport.D8.N5Bound (fun A => CubicSupport.D8.violCross A P) := by
  classical
  intro ε hε
  obtain ⟨C, hCpos, hC⟩ := hE ε hε
  refine ⟨16 * C, by positivity, ?_⟩
  intro M hM A hA
  have hbound := violCross_card_le A P
  have hcs := E3P_le_Nsq_mul_E2P A P
  have hE2 := hC M hM A hA
  have hNat : (CubicSupport.D8.violCross A P).card ≤ 16 * (A.card ^ 3 * E2P A P) := by
    refine le_trans hbound ?_
    have h1 : A.card * E3P A P ≤ A.card * (A.card ^ 2 * E2P A P) :=
      Nat.mul_le_mul_left _ hcs
    have h2 : A.card * (A.card ^ 2 * E2P A P) = A.card ^ 3 * E2P A P := by ring
    calc 16 * (A.card * E3P A P) ≤ 16 * (A.card * (A.card ^ 2 * E2P A P)) :=
          Nat.mul_le_mul_left 16 h1
      _ = 16 * (A.card ^ 3 * E2P A P) := by rw [h2]
  have hcast : ((CubicSupport.D8.violCross A P).card : ℝ)
      ≤ 16 * ((A.card : ℝ) ^ 3 * (E2P A P : ℝ)) := by
    have h' : ((16 * (A.card ^ 3 * E2P A P) : ℕ) : ℝ)
        = 16 * ((A.card : ℝ) ^ 3 * (E2P A P : ℝ)) := by
      push_cast
      ring
    calc ((CubicSupport.D8.violCross A P).card : ℝ)
        ≤ ((16 * (A.card ^ 3 * E2P A P) : ℕ) : ℝ) := by exact_mod_cast hNat
      _ = 16 * ((A.card : ℝ) ^ 3 * (E2P A P : ℝ)) := h'
  have hstep : 16 * ((A.card : ℝ) ^ 3 * (E2P A P : ℝ))
      ≤ 16 * ((A.card : ℝ) ^ 3 * (C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 2)) := by
    have hh : (A.card : ℝ) ^ 3 * (E2P A P : ℝ)
        ≤ (A.card : ℝ) ^ 3 * (C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hE2 (by positivity)
    linarith [hh]
  have hfin : 16 * ((A.card : ℝ) ^ 3 * (C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 2))
      = 16 * C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5 := by ring
  linarith [hcast, hstep, hfin]

/-- **The `violF1` row, assembled from the three pieces.** `violF1 ⊆ violCross ∪ sameL ∪ sameR`, so
the row follows from three `N5Bound` inputs. This makes the remaining gap explicit and separable:

* `violCross` is discharged by `violCross_N5Bound_of_E2P` (the subset `P`-sum energy input);
* `violF1SameL` / `violF1SameR` still need the **degenerate-key count**: `pairValueFibre` is only
  `M^ε`-bounded away from the roots of `Φ`, and the keys whose `t₀` lands on a root have to be
  counted separately (the `degenKeySet` shape of the `F4` row), because the uniform `F` in
  `violF1_card_le_add_cross` can only be taken to be `3N` as it stands. -/
theorem violF1_N5Bound_of_pieces (P : Polynomial ℤ)
    (hC : CubicSupport.D8.N5Bound (fun A => CubicSupport.D8.violCross A P))
    (hL : CubicSupport.D8.N5Bound (fun A => violF1SameL A P))
    (hR : CubicSupport.D8.N5Bound (fun A => violF1SameR A P)) :
    CubicSupport.D8.N5Bound (fun A => CubicSupport.D8.violF1 A P) := by
  classical
  intro ε hε
  obtain ⟨C1, hC1pos, hC1⟩ := hC ε hε
  obtain ⟨C2, hC2pos, hC2⟩ := hL ε hε
  obtain ⟨C3, hC3pos, hC3⟩ := hR ε hε
  refine ⟨C1 + C2 + C3, by positivity, ?_⟩
  intro M hM A hA
  have h1 := hC1 M hM A hA
  have h2 := hC2 M hM A hA
  have h3 := hC3 M hM A hA
  have hnat : (CubicSupport.D8.violF1 A P).card
      ≤ (CubicSupport.D8.violCross A P).card
        + (violF1SameL A P).card + (violF1SameR A P).card := by
    have hs := Finset.card_le_card (violF1_subset_violCross_union_same A P)
    have hu1 := Finset.card_union_le (CubicSupport.D8.violCross A P)
      (violF1SameL A P ∪ violF1SameR A P)
    have hu2 := Finset.card_union_le (violF1SameL A P) (violF1SameR A P)
    omega
  have hsum : ((CubicSupport.D8.violF1 A P).card : ℝ)
      ≤ ((CubicSupport.D8.violCross A P).card : ℝ)
        + (violF1SameL A P).card + (violF1SameR A P).card := by
    exact_mod_cast hnat
  have hmε : (0 : ℝ) ≤ (M : ℝ) ^ ε := by positivity
  have h5 : (0 : ℝ) ≤ (A.card : ℝ) ^ 5 := by positivity
  nlinarith [h1, h2, h3, hsum, hmε, h5]

/-- The `F1` same-side fibre key: the coordinates of `q.1` away from `i`, together with the first two
coordinates of `q.2`. The remaining information is the pair `(q.2 2, q.2 3)`. -/
def sameSideKey (i : Fin 4) (q : (Fin 4 → ℕ) × (Fin 4 → ℕ)) : (Fin 3 → ℕ) × (ℕ × ℕ) :=
  (dropAt i q.1, (q.2 0, q.2 1))

/-- The `P`-sum left for the two free coordinates, as a function of the fibre key. This is the `t₀`
that `hF` is applied to in `sameSide_left_pair_card_le`. -/
noncomputable def sameSideT0 (i j : Fin 4) (hij : i ≠ j) (P : Polynomial ℤ)
    (k : (Fin 3 → ℕ) × (ℕ × ℕ)) : ℤ :=
  (∑ m : Fin 3, Polynomial.eval ((k.1 m : ℤ)) P)
    + Polynomial.eval ((k.1 (repIdx i j hij) : ℤ)) P
    - Polynomial.eval ((k.2.1 : ℤ)) P - Polynomial.eval ((k.2.2 : ℤ)) P

/-- **At most `3N⁴` keys are degenerate.** Since `f6Phi P t` is *linear* in `t` with coefficient
`27a₃² ≠ 0`, the condition `f6Phi P (sameSideT0 k) = 0` pins the pair `(k.2.1, k.2.2)` to a single
`P`-sum. Fixing `k.1` (at most `N³` choices) leaves a `pairValueFibre`, which costs at most `3N`.

This is what makes the `F1` same-side row `N⁵` rather than `N⁶`: the degenerate keys are an
`N⁴`-sized exception, and the `3N` fibre bound blows them up only to `9N⁵`. -/
theorem sameSideT0_degenerate_card_le (i j : Fin 4) (hij : i ≠ j) (A : Finset ℕ)
    (P : Polynomial ℤ) (hdeg : P.natDegree = 3) :
    ((boxN3 A ×ˢ (A ×ˢ A)).filter
      (fun k : (Fin 3 → ℕ) × (ℕ × ℕ) => f6Phi P (sameSideT0 i j hij P k) = 0)).card
      ≤ 3 * A.card ^ 4 := by
  classical
  have ha3 : P.coeff 3 ≠ 0 := coeff_three_ne_zero hdeg
  set K := (boxN3 A ×ˢ (A ×ˢ A)).filter
    (fun k : (Fin 3 → ℕ) × (ℕ × ℕ) => f6Phi P (sameSideT0 i j hij P k) = 0) with hK
  have hbox3 : (boxN3 A).card = A.card ^ 3 := by
    rw [boxN3, Fintype.card_piFinset]
    simp [Finset.prod_const]
  have hmapsTo : ∀ k ∈ K, k.1 ∈ boxN3 A := by
    intro k hk
    rw [hK] at hk
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hk).1).1
  rw [Finset.card_eq_sum_card_fiberwise
    (f := fun k : (Fin 3 → ℕ) × (ℕ × ℕ) => k.1) hmapsTo]
  have hfib : ∀ u ∈ boxN3 A, (K.filter (fun k : (Fin 3 → ℕ) × (ℕ × ℕ) => k.1 = u)).card
      ≤ 3 * A.card := by
    intro u _
    set C : ℤ := (∑ m : Fin 3, Polynomial.eval ((u m : ℤ)) P)
      + Polynomial.eval ((u (repIdx i j hij) : ℤ)) P with hC
    set w : ℤ := 27 * (P.coeff 3) ^ 2 * C
      - 2 * (27 * (P.coeff 3) ^ 2 * P.coeff 0 + 2 * (P.coeff 2) ^ 3
        - 9 * P.coeff 3 * P.coeff 2 * P.coeff 1) with hw
    by_cases hex : ∃ t : ℤ, 27 * (P.coeff 3) ^ 2 * t = w
    · obtain ⟨t, ht⟩ := hex
      have hinj : ∀ k ∈ K.filter (fun k : (Fin 3 → ℕ) × (ℕ × ℕ) => k.1 = u),
          ∀ k' ∈ K.filter (fun k : (Fin 3 → ℕ) × (ℕ × ℕ) => k.1 = u), k.2 = k'.2 → k = k' := by
        intro k hk k' hk' h
        have h1 : k.1 = u := (Finset.mem_filter.mp hk).2
        have h2 : k'.1 = u := (Finset.mem_filter.mp hk').2
        have h3 : k.1 = k'.1 := by rw [h1, h2]
        exact Prod.ext h3 h
      have hmem : ∀ k ∈ K.filter (fun k : (Fin 3 → ℕ) × (ℕ × ℕ) => k.1 = u),
          k.2 ∈ pairValueFibre A P t := by
        intro k hk
        obtain ⟨hkK, hku⟩ := Finset.mem_filter.mp hk
        rw [hK] at hkK
        obtain ⟨hkbox, hkdeg⟩ := Finset.mem_filter.mp hkK
        obtain ⟨-, hk2⟩ := Finset.mem_product.mp hkbox
        obtain ⟨hk2a, hk2b⟩ := Finset.mem_product.mp hk2
        -- f6Phi 是线性的
        have hlin := f6Phi_eq_valueSumArg P (sameSideT0 i j hij P k)
        have hk0 : 27 * (P.coeff 3) ^ 2 * ((∑ m : Fin 3, Polynomial.eval ((u m : ℤ)) P)
              + Polynomial.eval ((u (repIdx i j hij) : ℤ)) P
              - Polynomial.eval ((k.2.1 : ℤ)) P - Polynomial.eval ((k.2.2 : ℤ)) P)
            - 2 * (27 * (P.coeff 3) ^ 2 * P.coeff 0 + 2 * (P.coeff 2) ^ 3
              - 9 * P.coeff 3 * P.coeff 2 * P.coeff 1) = 0 := by
          have hs : sameSideT0 i j hij P k
              = (∑ m : Fin 3, Polynomial.eval ((u m : ℤ)) P)
                + Polynomial.eval ((u (repIdx i j hij) : ℤ)) P
                - Polynomial.eval ((k.2.1 : ℤ)) P
                - Polynomial.eval ((k.2.2 : ℤ)) P := by
            rw [sameSideT0, hku]
          rw [hs] at hlin hkdeg
          linarith [hlin, hkdeg]
        have hkey : 27 * (P.coeff 3) ^ 2
            * (Polynomial.eval ((k.2.1 : ℤ)) P + Polynomial.eval ((k.2.2 : ℤ)) P)
            = 27 * (P.coeff 3) ^ 2 * t := by
          have hw' : w = 27 * (P.coeff 3) ^ 2 * C
              - 2 * (27 * (P.coeff 3) ^ 2 * P.coeff 0 + 2 * (P.coeff 2) ^ 3
                - 9 * P.coeff 3 * P.coeff 2 * P.coeff 1) := hw
          have hC' : C = (∑ m : Fin 3, Polynomial.eval ((u m : ℤ)) P)
              + Polynomial.eval ((u (repIdx i j hij) : ℤ)) P := hC
          rw [hC'] at hw'
          ring_nf at hk0 ⊢
          linarith [hk0, ht, hw']
        have hpt : Polynomial.eval ((k.2.1 : ℤ)) P + Polynomial.eval ((k.2.2 : ℤ)) P = t :=
          mul_left_cancel₀ (show (27 : ℤ) * (P.coeff 3) ^ 2 ≠ 0 from by
            have : (27 : ℤ) ≠ 0 := by norm_num
            exact mul_ne_zero this (pow_ne_zero 2 ha3)) hkey
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hk2a, hk2b⟩, hpt⟩
      calc (K.filter (fun k : (Fin 3 → ℕ) × (ℕ × ℕ) => k.1 = u)).card
          ≤ (pairValueFibre A P t).card :=
            Finset.card_le_card_of_injOn (fun k => k.2) hmem hinj
        _ ≤ 3 * A.card := pairValueFibre_card_le_three_mul A P hdeg t
    · push_neg at hex
      have hempty : K.filter (fun k : (Fin 3 → ℕ) × (ℕ × ℕ) => k.1 = u) = ∅ := by
        rw [← Finset.not_nonempty_iff_eq_empty]
        rintro ⟨k, hk⟩
        obtain ⟨hkK, hku⟩ := Finset.mem_filter.mp hk
        rw [hK] at hkK
        obtain ⟨-, hkdeg⟩ := Finset.mem_filter.mp hkK
        have hlin := f6Phi_eq_valueSumArg P (sameSideT0 i j hij P k)
        have hs : sameSideT0 i j hij P k
            = (∑ m : Fin 3, Polynomial.eval ((u m : ℤ)) P)
              + Polynomial.eval ((u (repIdx i j hij) : ℤ)) P
              - Polynomial.eval ((k.2.1 : ℤ)) P
              - Polynomial.eval ((k.2.2 : ℤ)) P := by
          rw [sameSideT0, hku]
        rw [hs] at hlin hkdeg
        have hC' : C = (∑ m : Fin 3, Polynomial.eval ((u m : ℤ)) P)
            + Polynomial.eval ((u (repIdx i j hij) : ℤ)) P := hC
        have hw' : w = 27 * (P.coeff 3) ^ 2 * C
            - 2 * (27 * (P.coeff 3) ^ 2 * P.coeff 0 + 2 * (P.coeff 2) ^ 3
              - 9 * P.coeff 3 * P.coeff 2 * P.coeff 1) := hw
        rw [hC'] at hw'
        have hE : 27 * (P.coeff 3) ^ 2
            * (Polynomial.eval ((k.2.1 : ℤ)) P
              + Polynomial.eval ((k.2.2 : ℤ)) P) = w := by
          ring_nf at hlin hkdeg hw' ⊢
          linarith [hlin, hkdeg, hw']
        exact hex _ hE
      rw [hempty, Finset.card_empty]
      exact Nat.zero_le _
  calc ∑ u ∈ boxN3 A, (K.filter (fun k : (Fin 3 → ℕ) × (ℕ × ℕ) => k.1 = u)).card
      ≤ ∑ _u ∈ boxN3 A, (3 * A.card) := Finset.sum_le_sum hfib
    _ = (boxN3 A).card * (3 * A.card) := by rw [Finset.sum_const, smul_eq_mul]
    _ = A.card ^ 3 * (3 * A.card) := by rw [hbox3]
    _ = 3 * A.card ^ 4 := by ring

/-- **The same-side fibre injects into a two-variable value fibre**, uniformly in the carrier set.

Given any `S ⊆ collisionSet` all of whose elements repeat on the left at `(i, j)`, the fibre of the
key `sameSideKey i` over `k` embeds into `pairValueFibre A P (sameSideT0 k)` via
`q ↦ (q.2 2, q.2 3)`:

* `q.1` is recoverable from `dropAt i q.1 = k.1` together with the repeat `q.1 i = q.1 j` (`dropAt_inj`);
* `q.2 0, q.2 1` are the `k.2` components, and `q.2 2, q.2 3` are the image coordinates.

Unlike `sameSide_left_pair_card_le` this makes no assumption on the pair fibre, so it can be applied
to the good and the degenerate part of `V` separately. -/
theorem sameSide_fibre_le (i j : Fin 4) (hij : i ≠ j) (A : Finset ℕ) (P : Polynomial ℤ)
    (S : Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ)))
    (hS : ∀ q ∈ S, q ∈ CubicSupport.D8.collisionSet A P) (hrep : ∀ q ∈ S, q.1 i = q.1 j)
    (k : (Fin 3 → ℕ) × (ℕ × ℕ)) :
    (S.filter (fun q => sameSideKey i q = k)).card
      ≤ (pairValueFibre A P (sameSideT0 i j hij P k)).card := by
  classical
  have hk1 : ∀ q ∈ S.filter (fun q => sameSideKey i q = k), dropAt i q.1 = k.1 := by
    intro q hq
    have := congrArg Prod.fst (Finset.mem_filter.mp hq).2
    simpa [sameSideKey] using this
  have hk2 : ∀ q ∈ S.filter (fun q => sameSideKey i q = k), q.2 0 = k.2.1 := by
    intro q hq
    have := congrArg (fun z => z.2.1) (Finset.mem_filter.mp hq).2
    simpa [sameSideKey] using this
  have hk3 : ∀ q ∈ S.filter (fun q => sameSideKey i q = k), q.2 1 = k.2.2 := by
    intro q hq
    have := congrArg (fun z => z.2.2) (Finset.mem_filter.mp hq).2
    simpa [sameSideKey] using this
  have hmem : ∀ q ∈ S.filter (fun q => sameSideKey i q = k),
      (q.2 2, q.2 3) ∈ pairValueFibre A P (sameSideT0 i j hij P k) := by
    intro q hq
    have hqS : q ∈ S := (Finset.mem_filter.mp hq).1
    obtain ⟨hqbox, hF0⟩ := Finset.mem_filter.mp (hS q hqS)
    have hreq : q.1 i = q.1 j := hrep q hqS
    obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hqbox
    have hA2 : q.2 2 ∈ A := Fintype.mem_piFinset.mp hq2 2
    have hA3 : q.2 3 ∈ A := Fintype.mem_piFinset.mp hq2 3
    have hji : q.1 j = k.1 (repIdx i j hij) := by
      have h := congrFun (hk1 q hq) (repIdx i j hij)
      simp only [dropAt] at h
      rw [repIdx_spec i j hij] at h
      exact h
    have hLs : (∑ m : Fin 4, Polynomial.eval ((q.1 m : ℤ)) P)
        = (∑ m : Fin 3, Polynomial.eval ((k.1 m : ℤ)) P)
          + Polynomial.eval ((k.1 (repIdx i j hij) : ℤ)) P := by
      rw [sum_univ_eq_add_sum_succAbove i (fun m => Polynomial.eval ((q.1 m : ℤ)) P), hreq, hji]
      have htail : (∑ m : Fin 3, Polynomial.eval ((q.1 (Fin.succAbove i m) : ℤ)) P)
          = (∑ m : Fin 3, Polynomial.eval ((k.1 m : ℤ)) P) := by
        refine Finset.sum_congr rfl (fun m _ => ?_)
        have h := congrFun (hk1 q hq) m
        simp only [dropAt] at h
        rw [h]
      rw [htail]
      ring
    have hR : (∑ m : Fin 4, Polynomial.eval ((q.2 m : ℤ)) P)
        = Polynomial.eval ((k.2.1 : ℤ)) P + Polynomial.eval ((k.2.2 : ℤ)) P
          + (Polynomial.eval ((q.2 2 : ℤ)) P + Polynomial.eval ((q.2 3 : ℤ)) P) := by
      simp only [Fin.sum_univ_four]
      rw [hk2 q hq, hk3 q hq]
      ring
    have hF0' : (∑ m : Fin 4, Polynomial.eval ((q.1 m : ℤ)) P)
        = (∑ m : Fin 4, Polynomial.eval ((q.2 m : ℤ)) P) := by
      simpa [CubicSupport.D8.F0, CubicSupport.D8.psum] using hF0
    have heq : (∑ m : Fin 3, Polynomial.eval ((k.1 m : ℤ)) P)
          + Polynomial.eval ((k.1 (repIdx i j hij) : ℤ)) P
        = Polynomial.eval ((k.2.1 : ℤ)) P + Polynomial.eval ((k.2.2 : ℤ)) P
          + (Polynomial.eval ((q.2 2 : ℤ)) P + Polynomial.eval ((q.2 3 : ℤ)) P) := by
      rw [← hLs, ← hR]
      exact hF0'
    unfold pairValueFibre
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hA2, hA3⟩, ?_⟩
    rw [sameSideT0]
    linarith [heq]
  have hinj : ∀ q ∈ S.filter (fun q => sameSideKey i q = k),
      ∀ q' ∈ S.filter (fun q => sameSideKey i q = k),
      (q.2 2, q.2 3) = (q'.2 2, q'.2 3) → q = q' := by
    intro q hq q' hq' heq2
    have hqS : q ∈ S := (Finset.mem_filter.mp hq).1
    have hq'S : q' ∈ S := (Finset.mem_filter.mp hq').1
    have hx : q.1 = q'.1 :=
      dropAt_inj i j hij (hrep q hqS) (hrep q' hq'S) (by
        rw [hk1 q hq, hk1 q' hq'])
    have h0 : q.2 0 = q'.2 0 := by rw [hk2 q hq, hk2 q' hq']
    have h1 : q.2 1 = q'.2 1 := by rw [hk3 q hq, hk3 q' hq']
    have h2 : q.2 2 = q'.2 2 := congrArg Prod.fst heq2
    have h3 : q.2 3 = q'.2 3 := congrArg Prod.snd heq2
    have hy : q.2 = q'.2 := by
      funext m
      fin_cases m <;> assumption
    exact Prod.ext hx hy
  exact Finset.card_le_card_of_injOn (fun q => (q.2 2, q.2 3)) hmem hinj

/-- **The same-side key map has at most `N⁵` values.** Every key is a triple from `A` (the coordinates
away from `i`) together with two coordinates of `q.2`, so the image sits inside `A³ × A²`. -/
theorem sameSideKey_image_card_le (i j : Fin 4) (A : Finset ℕ) (P : Polynomial ℤ) :
    (((CubicSupport.D8.collisionSet A P).filter (fun q => q.1 i = q.1 j)).image
      (sameSideKey i)).card ≤ A.card ^ 5 := by
  classical
  have hbox3 : (boxN3 A).card = A.card ^ 3 := by
    rw [boxN3, Fintype.card_piFinset]
    simp [Finset.prod_const]
  have hsub : ((CubicSupport.D8.collisionSet A P).filter
      (fun q => q.1 i = q.1 j)).image (sameSideKey i) ⊆ boxN3 A ×ˢ (A ×ˢ A) := by
    intro k hk
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨hqcol, -⟩ := Finset.mem_filter.mp hq
    obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hqcol).1
    have hA : ∀ m : Fin 4, q.1 m ∈ A := fun m => Fintype.mem_piFinset.mp hq1 m
    have hbox : dropAt i q.1 ∈ boxN3 A := by
      rw [boxN3]
      exact Fintype.mem_piFinset.mpr (fun m => hA _)
    refine Finset.mem_product.mpr ⟨hbox, ?_⟩
    exact Finset.mem_product.mpr
      ⟨Fintype.mem_piFinset.mp hq2 (0 : Fin 4), Fintype.mem_piFinset.mp hq2 (1 : Fin 4)⟩
  calc (((CubicSupport.D8.collisionSet A P).filter (fun q => q.1 i = q.1 j)).image
        (sameSideKey i)).card
      ≤ (boxN3 A ×ˢ (A ×ˢ A)).card := Finset.card_le_card hsub
    _ = A.card ^ 3 * (A.card * A.card) := by
        rw [Finset.card_product, hbox3, Finset.card_product]
    _ = A.card ^ 5 := by ring

/-- **The degenerate part of the same-side row costs `9N⁵`.** Its keys are degenerate keys, so there
are at most `3N⁴` of them (`sameSideT0_degenerate_card_le`), and each fibre costs at most `3N`
(`pairValueFibre_card_le_three_mul`). -/
theorem sameSide_bad_card_le (i j : Fin 4) (hij : i ≠ j) (A : Finset ℕ)
    (P : Polynomial ℤ) (hdeg : P.natDegree = 3) :
    (((CubicSupport.D8.collisionSet A P).filter (fun q => q.1 i = q.1 j)).filter
      (fun q => f6Phi P (sameSideT0 i j hij P (sameSideKey i q)) = 0)).card
      ≤ 9 * A.card ^ 5 := by
  classical
  set V := (CubicSupport.D8.collisionSet A P).filter (fun q => q.1 i = q.1 j) with hV
  set Vb := V.filter (fun q => f6Phi P (sameSideT0 i j hij P (sameSideKey i q)) = 0) with hVb
  have hVS : ∀ q ∈ Vb, q ∈ CubicSupport.D8.collisionSet A P := by
    intro q hq
    rw [hVb] at hq
    rw [hV] at hq
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  have hVr : ∀ q ∈ Vb, q.1 i = q.1 j := by
    intro q hq
    rw [hVb] at hq
    rw [hV] at hq
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
  have hkeysub : Vb.image (sameSideKey i) ⊆
      (boxN3 A ×ˢ (A ×ˢ A)).filter
        (fun k : (Fin 3 → ℕ) × (ℕ × ℕ) => f6Phi P (sameSideT0 i j hij P k) = 0) := by
    intro k hk
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hk
    rw [hVb] at hq
    obtain ⟨hqV, hqdeg⟩ := Finset.mem_filter.mp hq
    rw [hV] at hqV
    obtain ⟨hqcol, -⟩ := Finset.mem_filter.mp hqV
    obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hqcol).1
    have hA : ∀ m : Fin 4, q.1 m ∈ A := fun m => Fintype.mem_piFinset.mp hq1 m
    have hbox : dropAt i q.1 ∈ boxN3 A := by
      rw [boxN3]
      exact Fintype.mem_piFinset.mpr (fun m => hA _)
    have hpair : (q.2 0, q.2 1) ∈ A ×ˢ A :=
      Finset.mem_product.mpr
        ⟨Fintype.mem_piFinset.mp hq2 (0 : Fin 4), Fintype.mem_piFinset.mp hq2 (1 : Fin 4)⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hbox, hpair⟩, hqdeg⟩
  have hkeys : (Vb.image (sameSideKey i)).card ≤ 3 * A.card ^ 4 :=
    le_trans (Finset.card_le_card hkeysub) (sameSideT0_degenerate_card_le i j hij A P hdeg)
  have hmapsTo : ∀ q ∈ Vb, sameSideKey i q ∈ Vb.image (sameSideKey i) :=
    fun q hq => Finset.mem_image_of_mem _ hq
  rw [Finset.card_eq_sum_card_fiberwise (f := fun q => sameSideKey i q) hmapsTo]
  have hfib : ∀ k ∈ Vb.image (sameSideKey i),
      (Vb.filter (fun q => sameSideKey i q = k)).card ≤ 3 * A.card := by
    intro k _
    exact le_trans (sameSide_fibre_le i j hij A P Vb hVS hVr k)
      (pairValueFibre_card_le_three_mul A P hdeg (sameSideT0 i j hij P k))
  calc ∑ k ∈ Vb.image (sameSideKey i), (Vb.filter (fun q => sameSideKey i q = k)).card
      ≤ ∑ _k ∈ Vb.image (sameSideKey i), (3 * A.card) := Finset.sum_le_sum hfib
    _ = (Vb.image (sameSideKey i)).card * (3 * A.card) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (3 * A.card ^ 4) * (3 * A.card) := Nat.mul_le_mul_right _ hkeys
    _ = 9 * A.card ^ 5 := by ring

/-- **The `F1` same-side row costs `N⁵F + 9N⁵`.** Split `V` by whether the key's `t₀` is a root of
`f6Phi`: off the roots the fibre is `≤ F` (by `hF`) and the key image is `≤ N⁵`; on the roots the
fibre is `≤ 3N` but the key image is only `≤ 3N⁴`, giving `9N⁵`. -/
theorem sameSide_left_card_le_split (i j : Fin 4) (hij : i ≠ j) (A : Finset ℕ)
    (P : Polynomial ℤ) (hdeg : P.natDegree = 3) (F : ℕ)
    (hF : ∀ t : ℤ, f6Phi P t ≠ 0 → (pairValueFibre A P t).card ≤ F) :
    ((CubicSupport.D8.collisionSet A P).filter (fun q => q.1 i = q.1 j)).card
      ≤ A.card ^ 5 * F + 9 * A.card ^ 5 := by
  classical
  set V := (CubicSupport.D8.collisionSet A P).filter (fun q => q.1 i = q.1 j) with hV
  set Vg := V.filter (fun q => f6Phi P (sameSideT0 i j hij P (sameSideKey i q)) ≠ 0) with hVg
  set Vb := V.filter (fun q => f6Phi P (sameSideT0 i j hij P (sameSideKey i q)) = 0) with hVb
  have hunion : V = Vg ∪ Vb := by
    rw [hVg, hVb]
    ext q
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  have hdisj : Disjoint Vg Vb := by
    rw [hVg, hVb, Finset.disjoint_left]
    intro q h1 h2
    exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hb : Vb.card ≤ 9 * A.card ^ 5 := by
    rw [hVb, hV]
    exact sameSide_bad_card_le i j hij A P hdeg
  have hVgsub : Vg ⊆ V := by
    rw [hVg]
    exact Finset.filter_subset _ _
  have hVS : ∀ q ∈ Vg, q ∈ CubicSupport.D8.collisionSet A P := by
    intro q hq
    have hqV : q ∈ V := hVgsub hq
    rw [hV] at hqV
    exact (Finset.mem_filter.mp hqV).1
  have hVr : ∀ q ∈ Vg, q.1 i = q.1 j := by
    intro q hq
    have hqV : q ∈ V := hVgsub hq
    rw [hV] at hqV
    exact (Finset.mem_filter.mp hqV).2
  have hg : Vg.card ≤ A.card ^ 5 * F := by
    have hmapsTo : ∀ q ∈ Vg, sameSideKey i q ∈ Vg.image (sameSideKey i) :=
      fun q hq => Finset.mem_image_of_mem _ hq
    rw [Finset.card_eq_sum_card_fiberwise (f := fun q => sameSideKey i q) hmapsTo]
    have hfib : ∀ k ∈ Vg.image (sameSideKey i),
        (Vg.filter (fun q => sameSideKey i q = k)).card ≤ F := by
      intro k hk
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hk
      have hdeg : f6Phi P (sameSideT0 i j hij P (sameSideKey i q)) ≠ 0 := by
        have hqg : q ∈ Vg := hq
        rw [hVg] at hqg
        exact (Finset.mem_filter.mp hqg).2
      exact le_trans (sameSide_fibre_le i j hij A P Vg hVS hVr (sameSideKey i q)) (hF _ hdeg)
    calc ∑ k ∈ Vg.image (sameSideKey i), (Vg.filter (fun q => sameSideKey i q = k)).card
        ≤ ∑ _k ∈ Vg.image (sameSideKey i), F := Finset.sum_le_sum hfib
      _ = (Vg.image (sameSideKey i)).card * F := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ A.card ^ 5 * F := by
          refine Nat.mul_le_mul_right _ ?_
          refine le_trans (Finset.card_le_card ?_) (sameSideKey_image_card_le i j A P)
          intro k hk
          obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hk
          exact Finset.mem_image_of_mem _ (hVgsub hq)
  calc V.card = Vg.card + Vb.card := by
        rw [hunion, Finset.card_union_of_disjoint hdisj]
    _ ≤ A.card ^ 5 * F + 9 * A.card ^ 5 := Nat.add_le_add hg hb

/-- Swapping the two quadruples. -/
def swapPair (q : (Fin 4 → ℕ) × (Fin 4 → ℕ)) : (Fin 4 → ℕ) × (Fin 4 → ℕ) := (q.2, q.1)

theorem swapPair_invol (q : (Fin 4 → ℕ) × (Fin 4 → ℕ)) : swapPair (swapPair q) = q := rfl

theorem swapPair_injective : Function.Injective swapPair := by
  intro q q' h
  have h1 : q.2 = q'.2 := congrArg Prod.fst h
  have h2 : q.1 = q'.1 := congrArg Prod.snd h
  exact Prod.ext h2 h1

theorem swapPair_mem_collisionSet (A : Finset ℕ) (P : Polynomial ℤ)
    {q : (Fin 4 → ℕ) × (Fin 4 → ℕ)} (h : q ∈ CubicSupport.D8.collisionSet A P) :
    swapPair q ∈ CubicSupport.D8.collisionSet A P := by
  classical
  obtain ⟨hbox, hF0⟩ := Finset.mem_filter.mp h
  obtain ⟨h1, h2⟩ := Finset.mem_product.mp hbox
  refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, ?_⟩
  simpa [CubicSupport.D8.F0, CubicSupport.D8.psum, swapPair] using hF0.symm

/-- **The two same-side rows have the same size**: `swapPair` bijects `violF1SameL` onto
`violF1SameR`, because it preserves the `P`-sum collision and turns a left repeat into a right one. -/
theorem swapPair_image_violF1SameL (A : Finset ℕ) (P : Polynomial ℤ) :
    (violF1SameL A P).image swapPair = violF1SameR A P := by
  classical
  ext q
  constructor
  · intro hq
    obtain ⟨q₀, hq₀, rfl⟩ := Finset.mem_image.mp hq
    simp only [violF1SameL, Finset.mem_biUnion] at hq₀
    obtain ⟨p, hp, hq₀'⟩ := hq₀
    obtain ⟨hcol, hrep⟩ := Finset.mem_filter.mp hq₀'
    simp only [violF1SameR, Finset.mem_biUnion]
    exact ⟨p, hp, Finset.mem_filter.mpr
      ⟨swapPair_mem_collisionSet A P hcol, by simpa [swapPair] using hrep⟩⟩
  · intro hq
    simp only [violF1SameR, Finset.mem_biUnion] at hq
    obtain ⟨p, hp, hq'⟩ := hq
    obtain ⟨hcol, hrep⟩ := Finset.mem_filter.mp hq'
    refine Finset.mem_image.mpr ⟨swapPair q, ?_, swapPair_invol q⟩
    simp only [violF1SameL, Finset.mem_biUnion]
    exact ⟨p, hp, Finset.mem_filter.mpr
      ⟨swapPair_mem_collisionSet A P hcol, by simpa [swapPair] using hrep⟩⟩

theorem violF1SameR_card_eq_sameL (A : Finset ℕ) (P : Polynomial ℤ) :
    (violF1SameR A P).card = (violF1SameL A P).card := by
  rw [← swapPair_image_violF1SameL A P, Finset.card_image_of_injective _ swapPair_injective]

/-- The right same-side row inherits the left row's bound. -/
theorem violF1SameR_N5Bound_of_sameL (P : Polynomial ℤ)
    (hL : CubicSupport.D8.N5Bound (fun A => violF1SameL A P)) :
    CubicSupport.D8.N5Bound (fun A => violF1SameR A P) := by
  intro ε hε
  obtain ⟨C, hCpos, hC⟩ := hL ε hε
  refine ⟨C, hCpos, ?_⟩
  intro M hM A hA
  rw [violF1SameR_card_eq_sameL A P]
  exact hC M hM A hA

/-- The same-side row costs `12 · (N⁵F + 9N⁵)`: twelve pairs, each `N⁵F + 9N⁵`. -/
theorem violF1SameL_card_le_split (A : Finset ℕ) (P : Polynomial ℤ) (hdeg : P.natDegree = 3)
    (F : ℕ) (hF : ∀ t : ℤ, f6Phi P t ≠ 0 → (pairValueFibre A P t).card ≤ F) :
    (violF1SameL A P).card ≤ 12 * (A.card ^ 5 * F + 9 * A.card ^ 5) := by
  classical
  rw [violF1SameL]
  refine le_trans Finset.card_biUnion_le ?_
  have h12 : (Finset.univ.filter (fun p : Fin 4 × Fin 4 => p.1 ≠ p.2)).card = 12 := by decide
  calc ∑ p ∈ (Finset.univ.filter (fun p : Fin 4 × Fin 4 => p.1 ≠ p.2)),
        ((CubicSupport.D8.collisionSet A P).filter (fun q => q.1 p.1 = q.1 p.2)).card
      ≤ ∑ _p ∈ (Finset.univ.filter (fun p : Fin 4 × Fin 4 => p.1 ≠ p.2)),
          (A.card ^ 5 * F + 9 * A.card ^ 5) :=
        Finset.sum_le_sum (fun p hp =>
          sameSide_left_card_le_split p.1 p.2 (Finset.mem_filter.mp hp).2 A P hdeg F hF)
    _ = (Finset.univ.filter (fun p : Fin 4 × Fin 4 => p.1 ≠ p.2)).card
          * (A.card ^ 5 * F + 9 * A.card ^ 5) := by rw [Finset.sum_const, smul_eq_mul]
    _ = 12 * (A.card ^ 5 * F + 9 * A.card ^ 5) := by rw [h12]

/-- **The `F1` same-side row is `N5Bound`.** Sixth instance of the `τ` absorption: the pair fibre is
`≪ M^ε` off the roots of `f6Phi`, and the degenerate keys are an `N⁴`-sized exception. Constant
`12·C1 + 120`. -/
theorem violF1SameL_N5Bound (P : Polynomial ℤ) (hdeg : P.natDegree = 3) :
    CubicSupport.D8.N5Bound (fun A => violF1SameL A P) := by
  intro ε hε
  obtain ⟨Cτ, hCτpos, hCτ⟩ := tau_le_rpow (ε / 9) (by positivity)
  have hKc1 := f6PhiConst_ge_one P hdeg
  have hKc1R : (1 : ℝ) ≤ (f6PhiConst P : ℝ) := by exact_mod_cast hKc1
  set C1 : ℝ := 4 * Cτ * (f6PhiConst P : ℝ) ^ (ε / 3) with hC1
  refine ⟨12 * C1 + 120, by positivity, ?_⟩
  intro M hM A hA
  have hM1 : 1 ≤ M := by omega
  have hMR : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
  have hMr : (0 : ℝ) ≤ (M : ℝ) := by positivity
  set F : ℕ := Nat.ceil (C1 * (M : ℝ) ^ ε) with hF
  have hFnn : (0 : ℝ) ≤ C1 * (M : ℝ) ^ ε := by
    rw [hC1]
    positivity
  have hFge : C1 * (M : ℝ) ^ ε ≤ (F : ℝ) := by
    rw [hF]
    exact Nat.le_ceil _
  have hFR : (F : ℝ) ≤ C1 * (M : ℝ) ^ ε + 1 := by
    have h := Nat.ceil_lt_add_one hFnn
    rw [hF]
    linarith
  have hFb : ∀ t : ℤ, f6Phi P t ≠ 0 → (pairValueFibre A P t).card ≤ F := by
    intro t ht
    by_cases hemp : (pairValueFibre A P t).Nonempty
    · have hphi' : |f6Phi P t| ≤ f6PhiConst P * (M : ℤ) ^ 3 :=
        f6_pairPhi_abs_le A P hdeg hM1 hA hemp
      have hcard := pairValueFibre_card_le_f6Phi A P hdeg t ht
      have hpos : 0 < (f6Phi P t).natAbs := by
        rw [Int.natAbs_pos]
        exact ht
      have htau := hCτ _ hpos
      have hcast : (((f6Phi P t).natAbs : ℕ) : ℝ) = ((|f6Phi P t| : ℤ) : ℝ) := by
        have h1 : (((f6Phi P t).natAbs : ℕ) : ℤ) = |f6Phi P t| := Int.natCast_natAbs _
        calc (((f6Phi P t).natAbs : ℕ) : ℝ) = ((((f6Phi P t).natAbs : ℕ) : ℤ) : ℝ) := by
              push_cast
              norm_num
          _ = ((|f6Phi P t| : ℤ) : ℝ) := by rw [h1]
      have hbdd : ((|f6Phi P t| : ℤ) : ℝ) ≤ (f6PhiConst P : ℝ) * (M : ℝ) ^ 3 := by
        have h1 : ((|f6Phi P t| : ℤ) : ℝ)
            ≤ (((f6PhiConst P * (M : ℤ) ^ 3 : ℤ)) : ℝ) := by
          exact_mod_cast hphi'
        have h2 : (((f6PhiConst P * (M : ℤ) ^ 3 : ℤ)) : ℝ)
            = (f6PhiConst P : ℝ) * (M : ℝ) ^ 3 := by
          push_cast
          ring
        linarith [h1, h2]
      have hstep : (((f6Phi P t).natAbs : ℕ) : ℝ) ^ (ε / 9)
          ≤ ((f6PhiConst P : ℝ) * (M : ℝ) ^ 3) ^ (ε / 9) := by
        rw [hcast]
        exact Real.rpow_le_rpow (by positivity) hbdd (by linarith)
      have hmul : ((f6PhiConst P : ℝ) * (M : ℝ) ^ 3) ^ (ε / 9)
          = (f6PhiConst P : ℝ) ^ (ε / 9) * ((M : ℝ) ^ 3) ^ (ε / 9) :=
        Real.mul_rpow (by linarith) (by positivity)
      have hmul2 : ((M : ℝ) ^ 3) ^ (ε / 9) = (M : ℝ) ^ (ε / 3) := by
        rw [← Real.rpow_natCast (M : ℝ) 3, ← Real.rpow_mul hMr]
        congr 1
        ring
      have hsub : (((f6Phi P t).natAbs : ℕ) : ℝ) ^ (ε / 9)
          ≤ (f6PhiConst P : ℝ) ^ (ε / 9) * (M : ℝ) ^ (ε / 3) := by
        calc (((f6Phi P t).natAbs : ℕ) : ℝ) ^ (ε / 9)
            ≤ ((f6PhiConst P : ℝ) * (M : ℝ) ^ 3) ^ (ε / 9) := hstep
          _ = (f6PhiConst P : ℝ) ^ (ε / 9) * ((M : ℝ) ^ 3) ^ (ε / 9) := hmul
          _ = (f6PhiConst P : ℝ) ^ (ε / 9) * (M : ℝ) ^ (ε / 3) := by rw [hmul2]
      have h2r : (f6PhiConst P : ℝ) ^ (ε / 9) ≤ (f6PhiConst P : ℝ) ^ (ε / 3) :=
        Real.rpow_le_rpow_of_exponent_le hKc1R (by linarith)
      have h3r : (M : ℝ) ^ (ε / 3) ≤ (M : ℝ) ^ ε :=
        Real.rpow_le_rpow_of_exponent_le hMR (by linarith)
      have hm3 : (0 : ℝ) ≤ (M : ℝ) ^ (ε / 3) := by positivity
      have hprod2 : (f6PhiConst P : ℝ) ^ (ε / 9) * (M : ℝ) ^ (ε / 3)
          ≤ (f6PhiConst P : ℝ) ^ (ε / 3) * (M : ℝ) ^ ε :=
        mul_le_mul h2r h3r hm3 (Real.rpow_nonneg (by linarith) _)
      have hfin : 4 * ((f6Phi P t).natAbs.divisors.card : ℝ) ≤ C1 * (M : ℝ) ^ ε := by
        have h1 : 4 * ((f6Phi P t).natAbs.divisors.card : ℝ)
            ≤ 4 * (Cτ * (((f6Phi P t).natAbs : ℕ) : ℝ) ^ (ε / 9)) :=
          mul_le_mul_of_nonneg_left htau (by norm_num)
        have hsub2 : (((f6Phi P t).natAbs : ℕ) : ℝ) ^ (ε / 9)
            ≤ (f6PhiConst P : ℝ) ^ (ε / 3) * (M : ℝ) ^ ε := le_trans hsub hprod2
        have h2 : 4 * (Cτ * (((f6Phi P t).natAbs : ℕ) : ℝ) ^ (ε / 9))
            ≤ 4 * (Cτ * ((f6PhiConst P : ℝ) ^ (ε / 3) * (M : ℝ) ^ ε)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsub2 hCτpos.le)
            (by norm_num)
        rw [hC1]
        calc 4 * ((f6Phi P t).natAbs.divisors.card : ℝ)
            ≤ 4 * (Cτ * (((f6Phi P t).natAbs : ℕ) : ℝ) ^ (ε / 9)) := h1
          _ ≤ 4 * (Cτ * ((f6PhiConst P : ℝ) ^ (ε / 3) * (M : ℝ) ^ ε)) := h2
          _ = 4 * Cτ * (f6PhiConst P : ℝ) ^ (ε / 3) * (M : ℝ) ^ ε := by ring
      have hcardR : ((pairValueFibre A P t).card : ℝ)
          ≤ 4 * ((f6Phi P t).natAbs.divisors.card : ℝ) := by
        exact_mod_cast hcard
      have : ((pairValueFibre A P t).card : ℝ) ≤ (F : ℝ) := by linarith [hcardR, hfin, hFge]
      exact_mod_cast this
    · rw [Finset.not_nonempty_iff_eq_empty.mp hemp]
      exact Nat.zero_le _
  have hmain := violF1SameL_card_le_split A P hdeg F hFb
  have hcast : ((violF1SameL A P).card : ℝ)
      ≤ 12 * ((A.card : ℝ) ^ 5 * (F : ℝ) + 9 * (A.card : ℝ) ^ 5) := by
    have h' : ((12 * (A.card ^ 5 * F + 9 * A.card ^ 5) : ℕ) : ℝ)
        = 12 * ((A.card : ℝ) ^ 5 * (F : ℝ) + 9 * (A.card : ℝ) ^ 5) := by
      push_cast
      ring
    calc ((violF1SameL A P).card : ℝ)
        ≤ ((12 * (A.card ^ 5 * F + 9 * A.card ^ 5) : ℕ) : ℝ) := by exact_mod_cast hmain
      _ = 12 * ((A.card : ℝ) ^ 5 * (F : ℝ) + 9 * (A.card : ℝ) ^ 5) := h'
  have hstep : 12 * ((A.card : ℝ) ^ 5 * (F : ℝ) + 9 * (A.card : ℝ) ^ 5)
      ≤ 12 * ((A.card : ℝ) ^ 5 * (C1 * (M : ℝ) ^ ε + 1) + 9 * (A.card : ℝ) ^ 5) := by
    have hh : (A.card : ℝ) ^ 5 * (F : ℝ)
        ≤ (A.card : ℝ) ^ 5 * (C1 * (M : ℝ) ^ ε + 1) :=
      mul_le_mul_of_nonneg_left hFR (by positivity)
    linarith [hh]
  have hfin : 12 * ((A.card : ℝ) ^ 5 * (C1 * (M : ℝ) ^ ε + 1) + 9 * (A.card : ℝ) ^ 5)
      ≤ (12 * C1 + 120) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5 := by
    have hmε : (1 : ℝ) ≤ (M : ℝ) ^ ε := Real.one_le_rpow hMR hε.le
    have h5 : (0 : ℝ) ≤ (A.card : ℝ) ^ 5 := by positivity
    have key : (A.card : ℝ) ^ 5 ≤ (M : ℝ) ^ ε * (A.card : ℝ) ^ 5 := by
      simpa using mul_le_mul_of_nonneg_right hmε h5
    nlinarith [key]
  linarith [hcast, hstep, hfin]

/-- **The `F1` row, conditional on the same single input as `violCross`.** Assembling
`violCross` + the two same-side rows, of which the right one follows from the left by the swap
bijection. So `D8ViolationBound` needs only `E2P ≪_ε M^ε N²` — a single analytic statement. -/
theorem violF1_N5Bound_of_E2P (P : Polynomial ℤ) (hdeg : P.natDegree = 3)
    (hE : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ), 2 ≤ M → ∀ A : Finset ℕ,
      A ⊆ Finset.Icc 1 M → (E2P A P : ℝ) ≤ C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 2) :
    CubicSupport.D8.N5Bound (fun A => CubicSupport.D8.violF1 A P) :=
  violF1_N5Bound_of_pieces P
    (violCross_N5Bound_of_E2P P hE)
    (violF1SameL_N5Bound P hdeg)
    (violF1SameR_N5Bound_of_sameL P (violF1SameL_N5Bound P hdeg))

/-- **The exceptional fibres are cheap**: fixing one coordinate leaves a cubic equation in the other,
so every value-sum fibre has at most `3N` elements. This handles the single `u` with
`27a₃²u - 2C₀ = 0`, where `valueSum_card_le` does not apply. -/
theorem r2_le_three_mul_card (A : Finset ℕ) (P : Polynomial ℤ) (hdeg : P.natDegree = 3)
    (u : ℤ) :
    r2 A P u ≤ 3 * A.card := by
  have h : r2 A P u = (pairValueFibre A P u).card := rfl
  rw [h]
  exact pairValueFibre_card_le_three_mul A P hdeg u

/-- **Away from the exceptional value, the value-sum fibre is a divisor count.** This is CMR §3's
binary value-sum bound, transported from the coefficient form `valueSumFibre` (over `Finset ℤ`) to
the `Polynomial` form `pairValueFibre` (over `Finset ℕ`) along `p ↦ (↑p.1, ↑p.2)` and
`cubic_eval_eq`. It is exactly the bridge that lets `E2P ≪ M^ε N²` go through. -/
theorem r2_le_tau (A : Finset ℕ) (P : Polynomial ℤ) (hdeg : P.natDegree = 3) (u : ℤ)
    (hL : 27 * (P.coeff 3) ^ 2 * u
      - 2 * (27 * (P.coeff 3) ^ 2 * P.coeff 0 + 2 * (P.coeff 2) ^ 3
        - 9 * P.coeff 3 * P.coeff 2 * P.coeff 1) ≠ 0) :
    r2 A P u ≤ 4 * (27 * (P.coeff 3) ^ 2 * u
      - 2 * (27 * (P.coeff 3) ^ 2 * P.coeff 0 + 2 * (P.coeff 2) ^ 3
        - 9 * P.coeff 3 * P.coeff 2 * P.coeff 1)).natAbs.divisors.card := by
  classical
  have ha3 : P.coeff 3 ≠ 0 := coeff_three_ne_zero hdeg
  have hmem : ∀ p ∈ pairValueFibre A P u,
      (((p.1 : ℕ) : ℤ), ((p.2 : ℕ) : ℤ))
        ∈ CubicSupport.valueSumFibre (P.coeff 3) (P.coeff 2) (P.coeff 1) (P.coeff 0) (castA A) u := by
    intro p hp
    obtain ⟨hpbox, hpsum⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpbox
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · simp only [castA]
      exact Finset.mem_image_of_mem _ hp1
    · simp only [castA]
      exact Finset.mem_image_of_mem _ hp2
    · simp only [Prod.fst, Prod.snd]
      rw [← cubic_eval_eq P hdeg ((p.1 : ℕ) : ℤ), ← cubic_eval_eq P hdeg ((p.2 : ℕ) : ℤ)]
      exact hpsum
  have hinj : ∀ p ∈ pairValueFibre A P u, ∀ p' ∈ pairValueFibre A P u,
      (((p.1 : ℕ) : ℤ), ((p.2 : ℕ) : ℤ)) = (((p'.1 : ℕ) : ℤ), ((p'.2 : ℕ) : ℤ)) → p = p' := by
    intro p _ p' _ h
    have h1 : ((p.1 : ℕ) : ℤ) = ((p'.1 : ℕ) : ℤ) := congrArg Prod.fst h
    have h2 : ((p.2 : ℕ) : ℤ) = ((p'.2 : ℕ) : ℤ) := congrArg Prod.snd h
    exact Prod.ext (by exact_mod_cast h1) (by exact_mod_cast h2)
  refine le_trans ?_ (CubicSupport.valueSum_card_le ha3 (castA A) u hL)
  calc r2 A P u = (pairValueFibre A P u).card := rfl
    _ ≤ (CubicSupport.valueSumFibre (P.coeff 3) (P.coeff 2) (P.coeff 1) (P.coeff 0) (castA A) u).card :=
        Finset.card_le_card_of_injOn
          (fun p : ℕ × ℕ => (((p.1 : ℕ) : ℤ), ((p.2 : ℕ) : ℤ))) hmem hinj

/-- **`Σ_u r₂(u) = N²`**: every pair of `A` contributes to exactly one value-sum. -/
theorem sum_r2_eq (A : Finset ℕ) (P : Polynomial ℤ) :
    ∑ u ∈ im2 A P, r2 A P u = A.card ^ 2 := by
  classical
  have hmapsTo : ∀ p ∈ A ×ˢ A, Psum2 P p ∈ im2 A P :=
    fun p hp => Finset.mem_image_of_mem _ hp
  have h := Finset.card_eq_sum_card_fiberwise (f := Psum2 P) hmapsTo
  have hprod : (A ×ˢ A).card = A.card ^ 2 := by
    rw [Finset.card_product]
    ring
  rw [← hprod, h]
  exact Finset.sum_congr rfl (fun u _ => by simp only [r2])

/-- **At most one value-sum is exceptional.** `f6Phi P u` is linear in `u` with coefficient
`27a₃² ≠ 0`, so `f6Phi P u = 0` pins `u` uniquely. This is the single term that
`valueSum_card_le` cannot handle and that `r2_le_three_mul_card` must absorb. -/
theorem f6Phi_zero_card_le_one (A : Finset ℕ) (P : Polynomial ℤ) (hdeg : P.natDegree = 3) :
    ((im2 A P).filter (fun u : ℤ => f6Phi P u = 0)).card ≤ 1 := by
  classical
  have ha3 : P.coeff 3 ≠ 0 := coeff_three_ne_zero hdeg
  have hne : (27 : ℤ) * (P.coeff 3) ^ 2 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero 2 ha3)
  rw [Finset.card_le_one]
  intro u hu u' hu'
  have h1 : f6Phi P u = 0 := (Finset.mem_filter.mp hu).2
  have h2 : f6Phi P u' = 0 := (Finset.mem_filter.mp hu').2
  have e1 := f6Phi_eq_valueSumArg P u
  have e2 := f6Phi_eq_valueSumArg P u'
  have hmul : 27 * (P.coeff 3) ^ 2 * u = 27 * (P.coeff 3) ^ 2 * u' := by
    linarith [e1, e2, h1, h2]
  exact mul_left_cancel₀ hne hmul

/-- **`E2P ≪_ε M^ε N²` — the last analytic input, now discharged.** Split the value-sums by whether
`f6Phi P u = 0`: off the exceptional value `r₂(u) ≤ 4τ(|f6Phi P u|) ≪ M^{ε/3}`, so the contribution is
`≤ (4τmax)·Σ_u r₂(u) = 4τmax·N²`; at the exceptional value (at most one, by
`f6Phi_zero_card_le_one`) the trivial bound `r₂ ≤ 3N` costs `9N²`.

This is CMR §3 in its two-line energy form: `E₂P = Σ r₂²`, a max-times-sum split, and one exceptional
term. Constant `4·Cτ·Kc^{ε/9} + 9`. -/
theorem E2P_le (P : Polynomial ℤ) (hdeg : P.natDegree = 3) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ), 2 ≤ M → ∀ A : Finset ℕ,
      A ⊆ Finset.Icc 1 M → (E2P A P : ℝ) ≤ C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 2 := by
  intro ε hε
  have ha3 : P.coeff 3 ≠ 0 := coeff_three_ne_zero hdeg
  obtain ⟨Cτ, hCτpos, hCτ⟩ := tau_le_rpow (ε / 9) (by positivity)
  have hKc1 := f6PhiConst_ge_one P hdeg
  have hKc1R : (1 : ℝ) ≤ (f6PhiConst P : ℝ) := by exact_mod_cast hKc1
  set C1 : ℝ := 4 * Cτ * (f6PhiConst P : ℝ) ^ (ε / 9) with hC1
  refine ⟨C1 + 9, by positivity, ?_⟩
  intro M hM A hA
  have hM1 : 1 ≤ M := by omega
  have hMR : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
  have hMr : (0 : ℝ) ≤ (M : ℝ) := by positivity
  have hmε : (1 : ℝ) ≤ (M : ℝ) ^ ε := Real.one_le_rpow hMR hε.le
  have hNR : (0 : ℝ) ≤ (A.card : ℝ) := by positivity
  set good := (im2 A P).filter (fun u : ℤ => ¬ (f6Phi P u = 0)) with hgood
  set bad := (im2 A P).filter (fun u : ℤ => f6Phi P u = 0) with hbad
  have hER : (E2P A P : ℝ) = ∑ u ∈ im2 A P, ((r2 A P u : ℝ)) ^ 2 := by
    rw [E2P_eq_sum_r2]
    simp only [Nat.cast_sum, Nat.cast_pow]
  have hunion : im2 A P = good ∪ bad := by
    rw [hgood, hbad]
    ext u
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  have hdisj : Disjoint good bad := by
    rw [hgood, hbad, Finset.disjoint_left]
    intro u h1 h2
    exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hsplit : ∑ u ∈ im2 A P, ((r2 A P u : ℝ)) ^ 2
      = ∑ u ∈ good, ((r2 A P u : ℝ)) ^ 2 + ∑ u ∈ bad, ((r2 A P u : ℝ)) ^ 2 := by
    rw [← Finset.sum_union hdisj, ← hunion]
  have hbad_le : ∑ u ∈ bad, ((r2 A P u : ℝ)) ^ 2 ≤ 9 * (A.card : ℝ) ^ 2 := by
    have h1 : (bad.card : ℝ) ≤ 1 := by
      have h1n : bad.card ≤ 1 := by
        rw [hbad]
        exact f6Phi_zero_card_le_one A P hdeg
      exact_mod_cast h1n
    have hN2 : (0 : ℝ) ≤ 9 * (A.card : ℝ) ^ 2 :=
      mul_nonneg (by norm_num) (pow_nonneg hNR 2)
    calc ∑ u ∈ bad, ((r2 A P u : ℝ)) ^ 2
        ≤ ∑ _u ∈ bad, (9 * (A.card : ℝ) ^ 2) := by
          refine Finset.sum_le_sum (fun u _ => ?_)
          have h2 := r2_le_three_mul_card A P hdeg u
          have h2R : (r2 A P u : ℝ) ≤ 3 * (A.card : ℝ) := by
            have hcast : ((3 * A.card : ℕ) : ℝ) = 3 * (A.card : ℝ) := by push_cast; ring
            calc (r2 A P u : ℝ) ≤ ((3 * A.card : ℕ) : ℝ) := by exact_mod_cast h2
              _ = 3 * (A.card : ℝ) := hcast
          have hnn : (0 : ℝ) ≤ (r2 A P u : ℝ) := by positivity
          nlinarith [h2R, hnn]
      _ = (bad.card : ℝ) * (9 * (A.card : ℝ) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 9 * (A.card : ℝ) ^ 2 := by nlinarith [h1, hN2]
  have hterm : ∀ u ∈ good, ((r2 A P u : ℝ)) ^ 2
      ≤ (4 * Cτ * (f6PhiConst P : ℝ) ^ (ε / 9) * (M : ℝ) ^ (ε / 3)) * (r2 A P u : ℝ) := by
    intro u hu
    rw [hgood] at hu
    obtain ⟨huim, hne⟩ := Finset.mem_filter.mp hu
    have hemp : (pairValueFibre A P u).Nonempty := by
      rw [im2] at huim
      obtain ⟨p, hp, hpu⟩ := Finset.mem_image.mp huim
      refine ⟨p, Finset.mem_filter.mpr ⟨hp, ?_⟩⟩
      show Polynomial.eval ((p.1 : ℕ) : ℤ) P + Polynomial.eval ((p.2 : ℕ) : ℤ) P = u
      exact hpu
    have habs : |f6Phi P u| ≤ f6PhiConst P * (M : ℤ) ^ 3 :=
      f6_pairPhi_abs_le A P hdeg hM1 hA hemp
    have htau := r2_le_tau A P hdeg u hne
    have hpos : 1 ≤ (f6Phi P u).natAbs := by
      have h0 : (f6Phi P u).natAbs ≠ 0 := fun h => hne (Int.natAbs_eq_zero.mp h)
      omega
    have hCτ' := hCτ _ hpos
    have hcast : (((f6Phi P u).natAbs : ℕ) : ℝ) = ((|f6Phi P u| : ℤ) : ℝ) := by
      have h1 : (((f6Phi P u).natAbs : ℕ) : ℤ) = |f6Phi P u| := Int.natCast_natAbs _
      calc (((f6Phi P u).natAbs : ℕ) : ℝ) = ((((f6Phi P u).natAbs : ℕ) : ℤ) : ℝ) := by
            push_cast
            norm_num
        _ = ((|f6Phi P u| : ℤ) : ℝ) := by rw [h1]
    have hbdd2 : ((|f6Phi P u| : ℤ) : ℝ) ≤ (f6PhiConst P : ℝ) * (M : ℝ) ^ 3 := by
      have h1 : ((|f6Phi P u| : ℤ) : ℝ)
          ≤ (((f6PhiConst P * (M : ℤ) ^ 3 : ℤ)) : ℝ) := by exact_mod_cast habs
      have h2 : (((f6PhiConst P * (M : ℤ) ^ 3 : ℤ)) : ℝ)
          = (f6PhiConst P : ℝ) * (M : ℝ) ^ 3 := by
        push_cast
        ring
      linarith [h1, h2]
    have hstep : (((f6Phi P u).natAbs : ℕ) : ℝ) ^ (ε / 9)
        ≤ ((f6PhiConst P : ℝ) * (M : ℝ) ^ 3) ^ (ε / 9) := by
      rw [hcast]
      exact Real.rpow_le_rpow (by positivity) hbdd2 (by linarith)
    have hmul : ((f6PhiConst P : ℝ) * (M : ℝ) ^ 3) ^ (ε / 9)
        = (f6PhiConst P : ℝ) ^ (ε / 9) * ((M : ℝ) ^ 3) ^ (ε / 9) :=
      Real.mul_rpow (by linarith) (by positivity)
    have hmul2 : ((M : ℝ) ^ 3) ^ (ε / 9) = (M : ℝ) ^ (ε / 3) := by
      rw [← Real.rpow_natCast (M : ℝ) 3, ← Real.rpow_mul hMr]
      congr 1
      ring
    have hsub : (((f6Phi P u).natAbs : ℕ) : ℝ) ^ (ε / 9)
        ≤ (f6PhiConst P : ℝ) ^ (ε / 9) * (M : ℝ) ^ (ε / 3) := by
      calc (((f6Phi P u).natAbs : ℕ) : ℝ) ^ (ε / 9)
          ≤ ((f6PhiConst P : ℝ) * (M : ℝ) ^ 3) ^ (ε / 9) := hstep
        _ = (f6PhiConst P : ℝ) ^ (ε / 9) * ((M : ℝ) ^ 3) ^ (ε / 9) := hmul
        _ = (f6PhiConst P : ℝ) ^ (ε / 9) * (M : ℝ) ^ (ε / 3) := by rw [hmul2]
    have hb1 : ((r2 A P u : ℝ))
        ≤ 4 * (Cτ * (((f6Phi P u).natAbs : ℕ) : ℝ) ^ (ε / 9)) := by
      have hcast2 : ((4 * (f6Phi P u).natAbs.divisors.card : ℕ) : ℝ)
          = 4 * (((f6Phi P u).natAbs.divisors.card : ℕ) : ℝ) := by push_cast; ring
      calc (r2 A P u : ℝ) ≤ ((4 * (f6Phi P u).natAbs.divisors.card : ℕ) : ℝ) := by
            exact_mod_cast htau
        _ = 4 * (((f6Phi P u).natAbs.divisors.card : ℕ) : ℝ) := hcast2
        _ ≤ 4 * (Cτ * (((f6Phi P u).natAbs : ℕ) : ℝ) ^ (ε / 9)) := by
            have := mul_le_mul_of_nonneg_left hCτ' (by norm_num : (0:ℝ) ≤ 4)
            linarith [this]
    have hb2 : 4 * (Cτ * (((f6Phi P u).natAbs : ℕ) : ℝ) ^ (ε / 9))
        ≤ 4 * Cτ * (f6PhiConst P : ℝ) ^ (ε / 9) * (M : ℝ) ^ (ε / 3) := by
      have h1 : Cτ * (((f6Phi P u).natAbs : ℕ) : ℝ) ^ (ε / 9)
          ≤ Cτ * ((f6PhiConst P : ℝ) ^ (ε / 9) * (M : ℝ) ^ (ε / 3)) :=
        mul_le_mul_of_nonneg_left hsub hCτpos.le
      linarith [h1]
    have hnn : (0 : ℝ) ≤ (r2 A P u : ℝ) := by positivity
    have hK : (r2 A P u : ℝ) ≤ 4 * Cτ * (f6PhiConst P : ℝ) ^ (ε / 9) * (M : ℝ) ^ (ε / 3) :=
      le_trans hb1 hb2
    nlinarith [hK, hnn]
  have hgood_le : ∑ u ∈ good, ((r2 A P u : ℝ)) ^ 2
      ≤ C1 * (M : ℝ) ^ ε * (A.card : ℝ) ^ 2 := by
    have hKnn : (0 : ℝ) ≤ 4 * Cτ * (f6PhiConst P : ℝ) ^ (ε / 9) * (M : ℝ) ^ (ε / 3) := by positivity
    have hsumgood : ∑ u ∈ good, (r2 A P u : ℝ) ≤ (A.card : ℝ) ^ 2 := by
      have hsub : good ⊆ im2 A P := by rw [hgood]; exact Finset.filter_subset _ _
      calc ∑ u ∈ good, (r2 A P u : ℝ)
          ≤ ∑ u ∈ im2 A P, (r2 A P u : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun u _ _ => by positivity)
        _ = ((∑ u ∈ im2 A P, r2 A P u : ℕ) : ℝ) := by push_cast; ring
        _ = ((A.card ^ 2 : ℕ) : ℝ) := by rw [sum_r2_eq]
        _ = (A.card : ℝ) ^ 2 := by push_cast; ring
    calc ∑ u ∈ good, ((r2 A P u : ℝ)) ^ 2
        ≤ ∑ u ∈ good, (4 * Cτ * (f6PhiConst P : ℝ) ^ (ε / 9) * (M : ℝ) ^ (ε / 3))
            * (r2 A P u : ℝ) := Finset.sum_le_sum hterm
      _ = (4 * Cτ * (f6PhiConst P : ℝ) ^ (ε / 9) * (M : ℝ) ^ (ε / 3))
            * ∑ u ∈ good, (r2 A P u : ℝ) := by rw [Finset.mul_sum]
      _ ≤ (4 * Cτ * (f6PhiConst P : ℝ) ^ (ε / 9) * (M : ℝ) ^ (ε / 3))
            * (A.card : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hsumgood hKnn
      _ ≤ C1 * (M : ℝ) ^ ε * (A.card : ℝ) ^ 2 := by
          have hMp : (M : ℝ) ^ (ε / 3) ≤ (M : ℝ) ^ ε :=
            Real.rpow_le_rpow_of_exponent_le hMR (by linarith)
          have hN2 : (0 : ℝ) ≤ (A.card : ℝ) ^ 2 := pow_nonneg hNR 2
          have hKc : (0 : ℝ) ≤ (f6PhiConst P : ℝ) ^ (ε / 9) :=
            Real.rpow_nonneg (by linarith) _
          have hfac : (0 : ℝ) ≤ 4 * Cτ * (f6PhiConst P : ℝ) ^ (ε / 9) * (A.card : ℝ) ^ 2 :=
            mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCτpos.le) hKc) hN2
          rw [hC1]
          calc 4 * Cτ * (f6PhiConst P : ℝ) ^ (ε / 9) * (M : ℝ) ^ (ε / 3) * (A.card : ℝ) ^ 2
              = (4 * Cτ * (f6PhiConst P : ℝ) ^ (ε / 9) * (A.card : ℝ) ^ 2) * (M : ℝ) ^ (ε / 3) := by
                ring
            _ ≤ (4 * Cτ * (f6PhiConst P : ℝ) ^ (ε / 9) * (A.card : ℝ) ^ 2) * (M : ℝ) ^ ε :=
                mul_le_mul_of_nonneg_left hMp hfac
            _ = 4 * Cτ * (f6PhiConst P : ℝ) ^ (ε / 9) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 2 := by
                ring
  rw [hER, hsplit]
  nlinarith [hbad_le, hgood_le, hNR, hmε]

/-- **`D8ViolationBound` is now unconditional.** All six rows of CMR §4 eq (4) are machine-checked
theorems: `violCross` and `violF1` via the fourth-moment input `E2P_le`, the rest directly. The only
remaining gap in the reduction is therefore the frozen eighth-moment statement `D8` itself. -/
theorem D8ViolationBound_unconditional (P : Polynomial ℤ) (hdeg : P.natDegree = 3) :
    CubicSupport.D8.D8ViolationBound P := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact violCross_N5Bound_of_E2P P (E2P_le P hdeg)
  · exact violF23_N5Bound P hdeg
  · exact violF1_N5Bound_of_E2P P hdeg (E2P_le P hdeg)
  · exact violF4_N5Bound P hdeg
  · exact violF5_N5Bound P hdeg
  · exact violF6_N5Bound P hdeg

/-- The two halves of `violF23` sit inside it: `¬(F2 ∧ F3)` follows from `¬F2` (and from `¬F3`). -/
theorem violF2_subset_violF23 (A : Finset ℕ) (P : Polynomial ℤ) :
    CubicSupport.D8.violF2 A P ⊆ CubicSupport.D8.violF23 A P := by
  intro q hq
  obtain ⟨hcol, hnot⟩ := Finset.mem_filter.mp hq
  exact Finset.mem_filter.mpr ⟨hcol, fun h23 => hnot h23.1⟩

theorem violF3_subset_violF23 (A : Finset ℕ) (P : Polynomial ℤ) :
    CubicSupport.D8.violF3 A P ⊆ CubicSupport.D8.violF23 A P := by
  intro q hq
  obtain ⟨hcol, hnot⟩ := Finset.mem_filter.mp hq
  exact Finset.mem_filter.mpr ⟨hcol, fun h23 => hnot h23.2⟩

theorem violF23_subset_union_F2_F3 (A : Finset ℕ) (P : Polynomial ℤ) :
    CubicSupport.D8.violF23 A P ⊆ CubicSupport.D8.violF2 A P ∪ CubicSupport.D8.violF3 A P := by
  intro q hq
  obtain ⟨hcol, hnot⟩ := Finset.mem_filter.mp hq
  by_cases h2 : CubicSupport.D8.F2 q
  · exact Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨hcol, fun h3 => hnot ⟨h2, h3⟩⟩)
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hcol, h2⟩)

/-- `N5Bound` is monotone in the underlying set: a smaller set inherits the bound. -/
theorem N5Bound_of_subset {f g : Finset ℕ → Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ))}
    (hsub : ∀ A, f A ⊆ g A) (hg : CubicSupport.D8.N5Bound g) :
    CubicSupport.D8.N5Bound f := by
  intro ε hε
  obtain ⟨C, hCpos, hC⟩ := hg ε hε
  refine ⟨C, hCpos, ?_⟩
  intro M hM A hA
  have h1 := hC M hM A hA
  have h2 : ((f A).card : ℝ) ≤ ((g A).card : ℝ) := by
    exact_mod_cast Finset.card_le_card (hsub A)
  linarith

/-- **The `F2` half on its own**: covered by its `144` patterns. -/
theorem violF2_subset_biUnion (A : Finset ℕ) (P : Polynomial ℤ) :
    CubicSupport.D8.violF2 A P ⊆ f23Idx.biUnion (fun p => f23Bad2 A P p.1 p.2) := by
  classical
  intro q hq
  obtain ⟨hqcol, hqnot⟩ := Finset.mem_filter.mp hq
  simp only [CubicSupport.D8.F2] at hqnot
  push_neg at hqnot
  obtain ⟨i, j, hi, hj, heq⟩ := hqnot
  exact Finset.mem_biUnion.mpr
    ⟨(i, j), Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩,
     Finset.mem_filter.mpr ⟨hqcol, heq⟩⟩

/-- **The `F3` half on its own**: covered by its `144` patterns. -/
theorem violF3_subset_biUnion (A : Finset ℕ) (P : Polynomial ℤ) :
    CubicSupport.D8.violF3 A P ⊆ f23Idx.biUnion (fun p => f23Bad3 A P p.1 p.2) := by
  classical
  intro q hq
  obtain ⟨hqcol, hqnot⟩ := Finset.mem_filter.mp hq
  simp only [CubicSupport.D8.F3] at hqnot
  push_neg at hqnot
  obtain ⟨i, j, hi, hj, heq⟩ := hqnot
  exact Finset.mem_biUnion.mpr
    ⟨(i, j), Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩,
     Finset.mem_filter.mpr ⟨hqcol, heq⟩⟩

/-- **The `F2` row costs `144·(N³·3N² + N⁴(9N+NF))`** — the sharper bound, without going through
the merged `violF23`. -/
theorem violF2_card_le (A : Finset ℕ) (P : Polynomial ℤ) (hdeg : P.natDegree = 3)
    (F : ℕ) (hF : ∀ t : ℤ, f6Phi P t ≠ 0 → (pairValueFibre A P t).card ≤ F) :
    (CubicSupport.D8.violF2 A P).card
      ≤ 144 * (A.card ^ 3 * (3 * A.card ^ 2) + A.card ^ 4 * (9 * A.card + A.card * F)) := by
  classical
  refine le_trans (Finset.card_le_card (violF2_subset_biUnion A P)) ?_
  refine le_trans Finset.card_biUnion_le ?_
  calc ∑ p ∈ f23Idx, (f23Bad2 A P p.1 p.2).card
      ≤ ∑ _p ∈ f23Idx,
          (A.card ^ 3 * (3 * A.card ^ 2) + A.card ^ 4 * (9 * A.card + A.card * F)) := by
        refine Finset.sum_le_sum (fun p hp => ?_)
        rw [f23Idx] at hp
        obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
        exact f23Bad2_card_le A P hdeg F hF p.1 p.2
          (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hp2).2
    _ = f23Idx.card
          * (A.card ^ 3 * (3 * A.card ^ 2) + A.card ^ 4 * (9 * A.card + A.card * F)) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ = 144 * (A.card ^ 3 * (3 * A.card ^ 2)
          + A.card ^ 4 * (9 * A.card + A.card * F)) := by rw [f23Idx_card]

/-- **The `F3` row costs `144·N⁴(18N + NF)`** — the sharper bound. -/
theorem violF3_card_le (A : Finset ℕ) (P : Polynomial ℤ) (hdeg : P.natDegree = 3)
    (F : ℕ) (hF : ∀ t : ℤ, f6Phi P t ≠ 0 → (pairValueFibre A P t).card ≤ F) :
    (CubicSupport.D8.violF3 A P).card ≤ 144 * (A.card ^ 4 * (18 * A.card + A.card * F)) := by
  classical
  refine le_trans (Finset.card_le_card (violF3_subset_biUnion A P)) ?_
  refine le_trans Finset.card_biUnion_le ?_
  calc ∑ p ∈ f23Idx, (f23Bad3 A P p.1 p.2).card
      ≤ ∑ _p ∈ f23Idx, (A.card ^ 4 * (18 * A.card + A.card * F)) := by
        refine Finset.sum_le_sum (fun p hp => ?_)
        rw [f23Idx] at hp
        obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
        exact f23Bad3_card_le A P hdeg F hF p.1 p.2
          (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hp2).2
    _ = f23Idx.card * (A.card ^ 4 * (18 * A.card + A.card * F)) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ = 144 * (A.card ^ 4 * (18 * A.card + A.card * F)) := by rw [f23Idx_card]

/-- **The `τ`-absorbed pair-fibre bound, packaged.** For every `ε > 0` there is `C1 > 0` such that for
every `M ≥ 2` and every `A ⊆ [1,M]` there is an integer `F` with

* `pairValueFibre A P t ≤ F` for every `t` with `f6Phi P t ≠ 0`,
* `C1·M^ε ≤ F`,
* `F ≤ C1·M^ε + 1`.

This is the single copy of the divisor absorption that the rows `F2`, `F3`, `F5`, `F6`, `violCross`,
`violF1` and `E2P` all need. `C1 = 4·Cτ·(f6PhiConst P)^(ε/3)`. -/
theorem pairFibre_tau_bound (P : Polynomial ℤ) (hdeg : P.natDegree = 3) :
    ∀ ε : ℝ, 0 < ε → ∃ C1 : ℝ, 0 < C1 ∧ ∀ (M : ℕ), 2 ≤ M → ∀ (A : Finset ℕ),
      A ⊆ Finset.Icc 1 M → ∃ F : ℕ,
        (∀ t : ℤ, f6Phi P t ≠ 0 → (pairValueFibre A P t).card ≤ F)
          ∧ C1 * (M : ℝ) ^ ε ≤ (F : ℝ) ∧ (F : ℝ) ≤ C1 * (M : ℝ) ^ ε + 1 := by
  intro ε hε
  obtain ⟨Cτ, hCτpos, hCτ⟩ := tau_le_rpow (ε / 9) (by positivity)
  have hKc1 := f6PhiConst_ge_one P hdeg
  have hKc1R : (1 : ℝ) ≤ (f6PhiConst P : ℝ) := by exact_mod_cast hKc1
  refine ⟨4 * Cτ * (f6PhiConst P : ℝ) ^ (ε / 3), by positivity, ?_⟩
  intro M hM A hA
  have hM1 : 1 ≤ M := by omega
  have hMR : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
  have hMr : (0 : ℝ) ≤ (M : ℝ) := by positivity
  set C1 : ℝ := 4 * Cτ * (f6PhiConst P : ℝ) ^ (ε / 3) with hC1
  have hFnn : (0 : ℝ) ≤ C1 * (M : ℝ) ^ ε := by
    rw [hC1]
    positivity
  refine ⟨Nat.ceil (C1 * (M : ℝ) ^ ε), ?_, ?_, ?_⟩
  · intro t ht
    by_cases hemp : (pairValueFibre A P t).Nonempty
    · have hphi' : |f6Phi P t| ≤ f6PhiConst P * (M : ℤ) ^ 3 :=
        f6_pairPhi_abs_le A P hdeg hM1 hA hemp
      have hcard := pairValueFibre_card_le_f6Phi A P hdeg t ht
      have hpos : 1 ≤ (f6Phi P t).natAbs := by
        have h0 : (f6Phi P t).natAbs ≠ 0 := fun h => ht (Int.natAbs_eq_zero.mp h)
        omega
      have htau := hCτ _ hpos
      have hcast : (((f6Phi P t).natAbs : ℕ) : ℝ) = ((|f6Phi P t| : ℤ) : ℝ) := by
        have h1 : (((f6Phi P t).natAbs : ℕ) : ℤ) = |f6Phi P t| := Int.natCast_natAbs _
        calc (((f6Phi P t).natAbs : ℕ) : ℝ) = ((((f6Phi P t).natAbs : ℕ) : ℤ) : ℝ) := by
              push_cast
              norm_num
          _ = ((|f6Phi P t| : ℤ) : ℝ) := by rw [h1]
      have hbdd : ((|f6Phi P t| : ℤ) : ℝ) ≤ (f6PhiConst P : ℝ) * (M : ℝ) ^ 3 := by
        have h1 : ((|f6Phi P t| : ℤ) : ℝ)
            ≤ (((f6PhiConst P * (M : ℤ) ^ 3 : ℤ)) : ℝ) := by exact_mod_cast hphi'
        have h2 : (((f6PhiConst P * (M : ℤ) ^ 3 : ℤ)) : ℝ)
            = (f6PhiConst P : ℝ) * (M : ℝ) ^ 3 := by
          push_cast
          ring
        linarith [h1, h2]
      have hstep : (((f6Phi P t).natAbs : ℕ) : ℝ) ^ (ε / 9)
          ≤ ((f6PhiConst P : ℝ) * (M : ℝ) ^ 3) ^ (ε / 9) := by
        rw [hcast]
        exact Real.rpow_le_rpow (by positivity) hbdd (by linarith)
      have hmul : ((f6PhiConst P : ℝ) * (M : ℝ) ^ 3) ^ (ε / 9)
          = (f6PhiConst P : ℝ) ^ (ε / 9) * ((M : ℝ) ^ 3) ^ (ε / 9) :=
        Real.mul_rpow (by linarith) (by positivity)
      have hmul2 : ((M : ℝ) ^ 3) ^ (ε / 9) = (M : ℝ) ^ (ε / 3) := by
        rw [← Real.rpow_natCast (M : ℝ) 3, ← Real.rpow_mul hMr]
        congr 1
        ring
      have hsub : (((f6Phi P t).natAbs : ℕ) : ℝ) ^ (ε / 9)
          ≤ (f6PhiConst P : ℝ) ^ (ε / 9) * (M : ℝ) ^ (ε / 3) := by
        calc (((f6Phi P t).natAbs : ℕ) : ℝ) ^ (ε / 9)
            ≤ ((f6PhiConst P : ℝ) * (M : ℝ) ^ 3) ^ (ε / 9) := hstep
          _ = (f6PhiConst P : ℝ) ^ (ε / 9) * ((M : ℝ) ^ 3) ^ (ε / 9) := hmul
          _ = (f6PhiConst P : ℝ) ^ (ε / 9) * (M : ℝ) ^ (ε / 3) := by rw [hmul2]
      have h2r : (f6PhiConst P : ℝ) ^ (ε / 9) ≤ (f6PhiConst P : ℝ) ^ (ε / 3) :=
        Real.rpow_le_rpow_of_exponent_le hKc1R (by linarith)
      have h3r : (M : ℝ) ^ (ε / 3) ≤ (M : ℝ) ^ ε :=
        Real.rpow_le_rpow_of_exponent_le hMR (by linarith)
      have hm3 : (0 : ℝ) ≤ (M : ℝ) ^ (ε / 3) := by positivity
      have hprod2 : (f6PhiConst P : ℝ) ^ (ε / 9) * (M : ℝ) ^ (ε / 3)
          ≤ (f6PhiConst P : ℝ) ^ (ε / 3) * (M : ℝ) ^ ε :=
        mul_le_mul h2r h3r hm3 (Real.rpow_nonneg (by linarith) _)
      have hfin : 4 * ((f6Phi P t).natAbs.divisors.card : ℝ) ≤ C1 * (M : ℝ) ^ ε := by
        have h1 : 4 * ((f6Phi P t).natAbs.divisors.card : ℝ)
            ≤ 4 * (Cτ * (((f6Phi P t).natAbs : ℕ) : ℝ) ^ (ε / 9)) :=
          mul_le_mul_of_nonneg_left htau (by norm_num)
        have hsub2 : (((f6Phi P t).natAbs : ℕ) : ℝ) ^ (ε / 9)
            ≤ (f6PhiConst P : ℝ) ^ (ε / 3) * (M : ℝ) ^ ε := le_trans hsub hprod2
        have h2 : 4 * (Cτ * (((f6Phi P t).natAbs : ℕ) : ℝ) ^ (ε / 9))
            ≤ 4 * (Cτ * ((f6PhiConst P : ℝ) ^ (ε / 3) * (M : ℝ) ^ ε)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsub2 hCτpos.le)
            (by norm_num)
        rw [hC1]
        calc 4 * ((f6Phi P t).natAbs.divisors.card : ℝ)
            ≤ 4 * (Cτ * (((f6Phi P t).natAbs : ℕ) : ℝ) ^ (ε / 9)) := h1
          _ ≤ 4 * (Cτ * ((f6PhiConst P : ℝ) ^ (ε / 3) * (M : ℝ) ^ ε)) := h2
          _ = 4 * Cτ * (f6PhiConst P : ℝ) ^ (ε / 3) * (M : ℝ) ^ ε := by ring
      have hcardR : ((pairValueFibre A P t).card : ℝ)
          ≤ 4 * ((f6Phi P t).natAbs.divisors.card : ℝ) := by exact_mod_cast hcard
      have hFge : C1 * (M : ℝ) ^ ε ≤ ((Nat.ceil (C1 * (M : ℝ) ^ ε) : ℕ) : ℝ) :=
        Nat.le_ceil _
      have : ((pairValueFibre A P t).card : ℝ) ≤ ((Nat.ceil (C1 * (M : ℝ) ^ ε) : ℕ) : ℝ) := by
        linarith [hcardR, hfin, hFge]
      exact_mod_cast this
    · rw [Finset.not_nonempty_iff_eq_empty.mp hemp]
      exact Nat.zero_le _
  · exact Nat.le_ceil _
  · have h := Nat.ceil_lt_add_one hFnn
    linarith

/-- **The `F2` row on its own**: `144·(N³·3N² + N⁴(9N+NF)) = 1728N⁵ + 144N⁵F`, giving the constant
`144·C1 + 1872`. -/
theorem violF2_N5Bound (P : Polynomial ℤ) (hdeg : P.natDegree = 3) :
    CubicSupport.D8.N5Bound (fun A => CubicSupport.D8.violF2 A P) := by
  intro ε hε
  obtain ⟨C1, hC1pos, hC1⟩ := pairFibre_tau_bound P hdeg ε hε
  refine ⟨144 * C1 + 1872, by positivity, ?_⟩
  intro M hM A hA
  obtain ⟨F, hFb, hFge, hFR⟩ := hC1 M hM A hA
  have hmain := violF2_card_le A P hdeg F hFb
  have hM1 : 1 ≤ M := by omega
  have hMR : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
  have hmε : (1 : ℝ) ≤ (M : ℝ) ^ ε := Real.one_le_rpow hMR hε.le
  have hmainR : ((CubicSupport.D8.violF2 A P).card : ℝ)
      ≤ 144 * (12 * (A.card : ℝ) ^ 5 + (A.card : ℝ) ^ 5 * (F : ℝ)) := by
    have h1 : ((CubicSupport.D8.violF2 A P).card : ℝ)
        ≤ ((144 * (A.card ^ 3 * (3 * A.card ^ 2)
            + A.card ^ 4 * (9 * A.card + A.card * F)) : ℕ) : ℝ) := by exact_mod_cast hmain
    have h2 : ((144 * (A.card ^ 3 * (3 * A.card ^ 2)
            + A.card ^ 4 * (9 * A.card + A.card * F)) : ℕ) : ℝ)
        = 144 * (12 * (A.card : ℝ) ^ 5 + (A.card : ℝ) ^ 5 * (F : ℝ)) := by
      push_cast
      ring
    linarith [h1, h2]
  have hstep : 144 * (12 * (A.card : ℝ) ^ 5 + (A.card : ℝ) ^ 5 * (F : ℝ))
      ≤ 144 * (12 * (A.card : ℝ) ^ 5 + (A.card : ℝ) ^ 5 * (C1 * (M : ℝ) ^ ε + 1)) := by
    have hh : (A.card : ℝ) ^ 5 * (F : ℝ) ≤ (A.card : ℝ) ^ 5 * (C1 * (M : ℝ) ^ ε + 1) :=
      mul_le_mul_of_nonneg_left hFR (by positivity)
    linarith [hh]
  have hfin : 144 * (12 * (A.card : ℝ) ^ 5 + (A.card : ℝ) ^ 5 * (C1 * (M : ℝ) ^ ε + 1))
      ≤ (144 * C1 + 1872) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5 := by
    have h5 : (0 : ℝ) ≤ (A.card : ℝ) ^ 5 := by positivity
    have key : (A.card : ℝ) ^ 5 ≤ (M : ℝ) ^ ε * (A.card : ℝ) ^ 5 := by
      simpa using mul_le_mul_of_nonneg_right hmε h5
    nlinarith [key]
  linarith [hmainR, hstep, hfin]

/-- **The `F3` row on its own**: `144·N⁴(18N + NF) = 2592N⁵ + 144N⁵F`, giving `144·C1 + 2736`. -/
theorem violF3_N5Bound (P : Polynomial ℤ) (hdeg : P.natDegree = 3) :
    CubicSupport.D8.N5Bound (fun A => CubicSupport.D8.violF3 A P) := by
  intro ε hε
  obtain ⟨C1, hC1pos, hC1⟩ := pairFibre_tau_bound P hdeg ε hε
  refine ⟨144 * C1 + 2736, by positivity, ?_⟩
  intro M hM A hA
  obtain ⟨F, hFb, hFge, hFR⟩ := hC1 M hM A hA
  have hmain := violF3_card_le A P hdeg F hFb
  have hM1 : 1 ≤ M := by omega
  have hMR : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
  have hmε : (1 : ℝ) ≤ (M : ℝ) ^ ε := Real.one_le_rpow hMR hε.le
  have hmainR : ((CubicSupport.D8.violF3 A P).card : ℝ)
      ≤ 144 * (18 * (A.card : ℝ) ^ 5 + (A.card : ℝ) ^ 5 * (F : ℝ)) := by
    have h1 : ((CubicSupport.D8.violF3 A P).card : ℝ)
        ≤ ((144 * (A.card ^ 4 * (18 * A.card + A.card * F)) : ℕ) : ℝ) := by
      exact_mod_cast hmain
    have h2 : ((144 * (A.card ^ 4 * (18 * A.card + A.card * F)) : ℕ) : ℝ)
        = 144 * (18 * (A.card : ℝ) ^ 5 + (A.card : ℝ) ^ 5 * (F : ℝ)) := by
      push_cast
      ring
    linarith [h1, h2]
  have hstep : 144 * (18 * (A.card : ℝ) ^ 5 + (A.card : ℝ) ^ 5 * (F : ℝ))
      ≤ 144 * (18 * (A.card : ℝ) ^ 5 + (A.card : ℝ) ^ 5 * (C1 * (M : ℝ) ^ ε + 1)) := by
    have hh : (A.card : ℝ) ^ 5 * (F : ℝ) ≤ (A.card : ℝ) ^ 5 * (C1 * (M : ℝ) ^ ε + 1) :=
      mul_le_mul_of_nonneg_left hFR (by positivity)
    linarith [hh]
  have hfin : 144 * (18 * (A.card : ℝ) ^ 5 + (A.card : ℝ) ^ 5 * (C1 * (M : ℝ) ^ ε + 1))
      ≤ (144 * C1 + 2736) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5 := by
    have h5 : (0 : ℝ) ≤ (A.card : ℝ) ^ 5 := by positivity
    have key : (A.card : ℝ) ^ 5 ≤ (M : ℝ) ^ ε * (A.card : ℝ) ^ 5 := by
      simpa using mul_le_mul_of_nonneg_right hmε h5
    nlinarith [key]
  linarith [hmainR, hstep, hfin]

/-- **The finer interface, unconditional**: one `N5Bound` per row of CMR §4, all seven
machine-checked, and now with the split constants for `F2` and `F3`. -/
theorem D8ViolationBoundFine_unconditional (P : Polynomial ℤ) (hdeg : P.natDegree = 3) :
    CubicSupport.D8.D8ViolationBoundFine P :=
  ⟨violCross_N5Bound_of_E2P P (E2P_le P hdeg),
   violF1_N5Bound_of_E2P P hdeg (E2P_le P hdeg),
   violF2_N5Bound P hdeg,
   violF3_N5Bound P hdeg,
   violF4_N5Bound P hdeg,
   violF5_N5Bound P hdeg,
   violF6_N5Bound P hdeg⟩

end RectangleRigidity

/-! ### Divisor growth `τ ≪_ε n^ε`: engine

On a prime power `p^e` the divisor count is `e + 1`; the growth of `e + 1` is matched
by `(p^δ)^e` once `p^δ > 1`, which is the following elementary domination lemma
(note that no limits are used: the constant is produced by induction). -/
