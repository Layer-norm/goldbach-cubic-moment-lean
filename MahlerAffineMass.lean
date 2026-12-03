import Mathlib

/-!
# Mahler/affine triple mass bounds (ported, with attribution)

Source: `Flatseafly/goldbach-eighth-moment-notes`,
`lean/DraftCubicMahlerAffineProof.lean`, lines 8-1368: the `mahlerF` binary-form
machinery, the affine triple/permutation fibre and mass bounds, the divisor-growth
engine, and `mahler_affine_sixth_energy_bound`:

> For a cubic `P` and `ε > 0` there is `C > 0` such that, for every `A ⊆ {1,…,M}`,
> the number of pairs `(z,z')` of triples with equal value-sum `Σ P(z_j) = Σ P(z'_j)`
> and with a common affine-permutation triple is at most `C M^ε |A|³`.

This is the "shared affine shape" mass bound (the `E₄^{aff} ≪ N^{40/9}` strand of
`#6911`), and the intended input for the `F4` row of the `D8` reduction.
-/

open Finset Polynomial Classical
open scoped BigOperators

namespace MahlerAffineMass


def mahlerF (m n : ℤ) : ℤ :=
  18 * n ^ 4 - 3 * m ^ 3 * n

def mahlerG (m n : ℤ) : ℤ :=
  9 * n ^ 4 - m ^ 4 + 9 * m * n ^ 3

theorem mahler_poly_identity (m n : ℤ) :
    (81 * m ^ 2 - 243 * m * n + 729 * n ^ 2) * (3 * n * mahlerG m n - m * mahlerF m n) +
      243 * n ^ 3 * mahlerF m n = 24057 * n ^ 7 := by
  unfold mahlerF mahlerG
  ring

theorem mahlerF_ne_zero {m n : ℤ} (hn : 0 < n) (hcop : Int.gcd m n = 1) :
    mahlerF m n ≠ 0 := by
  intro hzero
  have hfact : 3 * n * (6 * n ^ 3 - m ^ 3) = 0 := by
    unfold mahlerF at hzero
    linarith
  have hn0 : n ≠ 0 := ne_of_gt hn
  have hsub : 6 * n ^ 3 - m ^ 3 = 0 := by
    rcases mul_eq_zero.mp hfact with h3n | hsub
    · exfalso
      rcases mul_eq_zero.mp h3n with h3 | hn'
      · norm_num at h3
      · exact hn0 hn'
    · exact hsub
  have hm3 : m ^ 3 = 6 * n ^ 3 := by linarith
  have hdvd : n ∣ m ^ 3 := ⟨6 * n ^ 2, by linarith⟩
  have hcopNat : Nat.Coprime m.natAbs n.natAbs := hcop
  have hcopPow : Nat.Coprime (m ^ 3).natAbs n.natAbs := by
    simpa [Int.natAbs_pow] using hcopNat.pow_left 3
  have hdvdNat : n.natAbs ∣ (m ^ 3).natAbs := Int.natAbs_dvd_natAbs.mpr hdvd
  have hnAbs1 : n.natAbs = 1 := Nat.eq_one_of_dvd_coprimes hcopPow hdvdNat dvd_rfl
  have hn1 : n = 1 := by omega
  rw [hn1] at hm3
  have hm_le : m ≤ 2 := by
    nlinarith [sq_nonneg m]
  have hm_ge : -2 ≤ m := by
    nlinarith [sq_nonneg m]
  interval_cases m <;> norm_num at hm3

theorem mahler_binary_forms_gcd_dvd {m n : ℤ} (hcop : Int.gcd m n = 1) :
    (Int.gcd (mahlerF m n) (mahlerG m n) : ℤ) ∣ 24057 := by
  let g : ℕ := Int.gcd (mahlerF m n) (mahlerG m n)
  have hgF : (g : ℤ) ∣ mahlerF m n := Int.gcd_dvd_left (mahlerF m n) (mahlerG m n)
  have hgG : (g : ℤ) ∣ mahlerG m n := Int.gcd_dvd_right (mahlerF m n) (mahlerG m n)
  have hcop_mn : Nat.Coprime m.natAbs n.natAbs := hcop
  have hcop_m4n : Nat.Coprime (m ^ 4).natAbs n.natAbs := by
    simpa [Int.natAbs_pow] using hcop_mn.pow_left 4
  have hGn : mahlerG m n + m ^ 4 = n * (9 * n ^ 3 + 9 * m * n ^ 2) := by
    unfold mahlerG
    ring
  have hg_cop_n : Nat.Coprime g n.natAbs := by
    refine Nat.coprime_of_dvd fun p hp hpg hpn => ?_
    have hpG : (p : ℤ) ∣ mahlerG m n := (Int.ofNat_dvd.mpr hpg).trans hgG
    have hp_n : (p : ℤ) ∣ n := Int.ofNat_dvd_left.mpr hpn
    have hp_m4 : (p : ℤ) ∣ m ^ 4 := by
      have hp_sum : (p : ℤ) ∣ mahlerG m n + m ^ 4 := by
        rw [hGn]
        exact dvd_mul_of_dvd_left hp_n _
      exact (dvd_add_right hpG).mp hp_sum
    have hp_m4_nat : p ∣ (m ^ 4).natAbs := Int.ofNat_dvd_left.mp hp_m4
    exact hp.not_dvd_one (hcop_m4n.gcd_eq_one ▸ Nat.dvd_gcd hp_m4_nat hpn)
  have hg_dvd_rhs : (g : ℤ) ∣ 24057 * n ^ 7 := by
    rw [← mahler_poly_identity m n]
    refine dvd_add ?_ ?_
    · exact dvd_mul_of_dvd_right (dvd_sub (dvd_mul_of_dvd_right hgG _) (dvd_mul_of_dvd_right hgF _)) _
    · exact dvd_mul_of_dvd_right hgF _
  have hg_cop_n7 : Nat.Coprime g (n ^ 7).natAbs := by
    simpa [Int.natAbs_pow] using hg_cop_n.pow_right 7
  have hg_dvd_nat : g ∣ (24057 * n ^ 7).natAbs := Int.ofNat_dvd_left.mp hg_dvd_rhs
  rw [Int.natAbs_mul] at hg_dvd_nat
  have hg_24057 : g ∣ 24057 := hg_cop_n7.dvd_of_dvd_mul_right hg_dvd_nat
  exact Int.ofNat_dvd.mpr hg_24057

theorem mahlerF_dvd_24057_mul_sub {m n d1 d2 : ℤ} (hcop : Int.gcd m n = 1)
    (heq : d1 * mahlerG m n = d2 * mahlerF m n) :
    mahlerF m n ∣ 24057 * d1 := by
  let g : ℕ := Int.gcd (mahlerF m n) (mahlerG m n)
  have hg_dvd : (g : ℤ) ∣ 24057 := mahler_binary_forms_gcd_dvd hcop
  have hg0 : g ≠ 0 := by
    intro hz
    rw [hz] at hg_dvd
    norm_num at hg_dvd
  have hgF : (g : ℤ) ∣ mahlerF m n := Int.gcd_dvd_left (mahlerF m n) (mahlerG m n)
  have hgG : (g : ℤ) ∣ mahlerG m n := Int.gcd_dvd_right (mahlerF m n) (mahlerG m n)
  rcases hgF with ⟨F0, hF0⟩
  rcases hgG with ⟨G0, hG0⟩
  have hcopFG : Int.gcd F0 G0 = 1 := by
    have hmul : g * Int.gcd F0 G0 = Int.gcd ((g : ℤ) * F0) ((g : ℤ) * G0) := by
      rw [Int.gcd_mul_left]
      simp [Int.natAbs_natCast]
    rw [← hF0, ← hG0] at hmul
    change g * Int.gcd F0 G0 = g at hmul
    exact Nat.mul_left_cancel (Nat.pos_of_ne_zero hg0) (by simpa using hmul)
  have heq0 : (g : ℤ) * (d1 * G0) = (g : ℤ) * (d2 * F0) := by
    calc
      (g : ℤ) * (d1 * G0) = d1 * ((g : ℤ) * G0) := by ring
      _ = d1 * mahlerG m n := by rw [← hG0]
      _ = d2 * mahlerF m n := heq
      _ = d2 * ((g : ℤ) * F0) := by rw [hF0]
      _ = (g : ℤ) * (d2 * F0) := by ring
  have hg_int0 : (g : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr hg0
  have heq0' : d1 * G0 = d2 * F0 := mul_left_cancel₀ hg_int0 heq0
  have hF0_dvd : F0 ∣ d1 := by
    have hF0_dvd_mul : F0 ∣ d1 * G0 := ⟨d2, by linarith⟩
    have hcop_nat : Nat.Coprime F0.natAbs G0.natAbs := hcopFG
    have hmul_abs : F0.natAbs ∣ d1.natAbs * G0.natAbs := by
      rw [← Int.natAbs_mul]
      exact Int.natAbs_dvd_natAbs.mpr hF0_dvd_mul
    exact Int.natAbs_dvd_natAbs.mp (hcop_nat.dvd_of_dvd_mul_right hmul_abs)
  rcases hg_dvd with ⟨k, hk⟩
  rcases hF0_dvd with ⟨t, ht⟩
  refine ⟨k * t, ?_⟩
  calc
    24057 * d1 = ((g : ℤ) * k) * (F0 * t) := by rw [hk, ht]
    _ = ((g : ℤ) * F0) * (k * t) := by ring
    _ = mahlerF m n * (k * t) := by rw [← hF0]

private theorem pow3_inj : Function.Injective (fun m : ℤ => m ^ 3) := by
  intro x y hxy
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : x ^ 3 < y ^ 3 := by
      have hsub : 0 < y - x := sub_pos.mpr hlt
      have hquad : 0 < x ^ 2 + x * y + y ^ 2 := by
        have hid : 4 * (x ^ 2 + x * y + y ^ 2) = (2 * x + y) ^ 2 + 3 * y ^ 2 := by ring
        by_contra hle
        have hsum0 : (2 * x + y) ^ 2 + 3 * y ^ 2 ≤ 0 := by linarith
        have hy0 : y = 0 := by nlinarith [sq_nonneg (2 * x + y), sq_nonneg y]
        have hx0 : x = 0 := by nlinarith [sq_nonneg (2 * x + y)]
        exact hne (hx0.trans hy0.symm)
      have hdiff : y ^ 3 - x ^ 3 = (y - x) * (x ^ 2 + x * y + y ^ 2) := by ring
      nlinarith [mul_pos hsub hquad]
    linarith [hxy, this]
  · have : y ^ 3 < x ^ 3 := by
      have hsub : 0 < x - y := sub_pos.mpr hgt
      have hquad : 0 < y ^ 2 + y * x + x ^ 2 := by
        have hid : 4 * (y ^ 2 + y * x + x ^ 2) = (2 * y + x) ^ 2 + 3 * x ^ 2 := by ring
        by_contra hle
        have hsum0 : (2 * y + x) ^ 2 + 3 * x ^ 2 ≤ 0 := by linarith
        have hx0 : x = 0 := by nlinarith [sq_nonneg (2 * y + x), sq_nonneg x]
        have hy0 : y = 0 := by nlinarith [sq_nonneg (2 * y + x)]
        exact hne (hx0.trans hy0.symm)
      have hdiff : x ^ 3 - y ^ 3 = (x - y) * (y ^ 2 + y * x + x ^ 2) := by ring
      nlinarith [mul_pos hsub hquad]
    linarith [hxy, this]

theorem mahlerF_fiber_card_le (f : ℤ) (hf : f ≠ 0) :
    ∀ S : Finset (ℤ × ℤ),
      (∀ p ∈ S, 0 < p.2 ∧ mahlerF p.1 p.2 = f) →
      S.card ≤ f.natAbs.divisors.card := by
  intro S hS
  have hmaps : ∀ p ∈ S, p.2.natAbs ∈ f.natAbs.divisors := by
    intro p hp
    rcases hS p hp with ⟨hn, hfeq⟩
    have hdvd : p.2 ∣ f := by
      rw [← hfeq]
      exact ⟨18 * p.2 ^ 3 - 3 * p.1 ^ 3, by unfold mahlerF; ring⟩
    exact Nat.mem_divisors.mpr ⟨Int.natAbs_dvd_natAbs.mpr hdvd, Int.natAbs_ne_zero.mpr hf⟩
  have hinj : Set.InjOn (fun p : ℤ × ℤ => p.2.natAbs) (↑S : Set (ℤ × ℤ)) := by
    intro p₁ hp₁ p₂ hp₂ hnat
    rcases hS p₁ hp₁ with ⟨hn₁, hfeq₁⟩
    rcases hS p₂ hp₂ with ⟨hn₂, hfeq₂⟩
    have h1 : (p₁.2.natAbs : ℤ) = p₁.2 := Int.natAbs_of_nonneg hn₁.le
    have h2 : (p₂.2.natAbs : ℤ) = p₂.2 := Int.natAbs_of_nonneg hn₂.le
    have hnat' : p₁.2.natAbs = p₂.2.natAbs := hnat
    have hn_eq : p₁.2 = p₂.2 := by rw [← h1, ← h2, hnat']
    have hm3_eq : 3 * p₁.2 * p₁.1 ^ 3 = 3 * p₂.2 * p₂.1 ^ 3 := by
      unfold mahlerF at hfeq₁ hfeq₂
      rw [hn_eq] at hfeq₁ ⊢
      linarith
    rw [hn_eq] at hm3_eq
    have h3n0 : 3 * p₂.2 ≠ 0 := by omega
    have hm_cube : p₁.1 ^ 3 = p₂.1 ^ 3 := mul_left_cancel₀ h3n0 hm3_eq
    have hm_eq : p₁.1 = p₂.1 := pow3_inj hm_cube
    exact Prod.ext hm_eq hn_eq
  exact Finset.card_le_card_of_injOn (fun p : ℤ × ℤ => p.2.natAbs) hmaps hinj

def IsAffineMahlerTriple (x y z : ℤ) : Prop :=
  x = z ∨ ∃ m n : ℤ, 0 < n ∧ Int.gcd m n = 1 ∧
    (x - z) * mahlerG m n = (x - y) * mahlerF m n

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

theorem mahler_affine_pair_fiber_bound (M : ℕ) (_hM : 1 ≤ M) (A : Finset ℕ)
    (hA : A ⊆ Finset.Icc 1 M) (D1 : ℕ)
    (hD1 : ∀ j : ℕ, 1 ≤ j → j ≤ 24057 * M → j.divisors.card ≤ D1)
    {x z : ℕ} (hx : x ∈ A) (hz : z ∈ A) (hxz : x ≠ z) :
    (A.filter (fun y : ℕ => IsAffineMahlerTriple (x : ℤ) (y : ℤ) (z : ℤ))).card ≤ 2 * D1 ^ 2 := by
  classical
  let d1 : ℤ := (x : ℤ) - (z : ℤ)
  have hd1_ne : d1 ≠ 0 := by dsimp [d1]; omega
  have hxM : x ≤ M := (Finset.mem_Icc.mp (hA hx)).2
  have hzM : z ≤ M := (Finset.mem_Icc.mp (hA hz)).2
  have hx1 : 1 ≤ x := (Finset.mem_Icc.mp (hA hx)).1
  have hz1 : 1 ≤ z := (Finset.mem_Icc.mp (hA hz)).1
  let target : ℤ := 24057 * d1
  have htarget_ne : target ≠ 0 := mul_ne_zero (by norm_num) hd1_ne
  have htarget_abs_le : target.natAbs ≤ 24057 * M := by
    dsimp [target, d1]
    omega
  have htarget_abs_pos : 1 ≤ target.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr htarget_ne)
  have hdiv_target : target.natAbs.divisors.card ≤ D1 := hD1 target.natAbs htarget_abs_pos htarget_abs_le
  let S := A.filter (fun y : ℕ => IsAffineMahlerTriple (x : ℤ) (y : ℤ) (z : ℤ))
  let Fset := signedDivisors target
  let Pset (f : ℤ) : Finset (ℤ × ℤ) :=
    (Finset.Icc (-2 * (f.natAbs : ℤ) - 2) (2 * (f.natAbs : ℤ) + 2) ×ˢ
      Finset.Icc (1 : ℤ) (f.natAbs : ℤ)).filter
      (fun p => 0 < p.2 ∧ mahlerF p.1 p.2 = f)
  let W : Finset (Σ f : ℤ, ℤ × ℤ) := Fset.sigma Pset
  have hchoose : ∀ y ∈ S, ∃ w ∈ W,
      d1 * mahlerG w.2.1 w.2.2 = ((x : ℤ) - (y : ℤ)) * w.1 := by
    intro y hy
    have htr := (Finset.mem_filter.mp hy).2
    rcases htr with hxz_eq | ⟨m, n, hn, hcop, heq⟩
    · exfalso; exact hxz (by omega)
    · let f := mahlerF m n
      have hf_ne : f ≠ 0 := mahlerF_ne_zero hn hcop
      have hf_dvd : f ∣ target := mahlerF_dvd_24057_mul_sub hcop heq
      have hf_mem : f ∈ Fset := signedDivisors_mem htarget_ne hf_dvd
      have hn_dvd_f : n ∣ f := ⟨18 * n ^ 3 - 3 * m ^ 3, by dsimp [f]; unfold mahlerF; ring⟩
      have hn_le_f : n ≤ f.natAbs := by
        have := Int.natAbs_le_of_dvd_ne_zero hn_dvd_f hf_ne
        omega
      have hm_cube_eq : 3 * n * m ^ 3 = 18 * n ^ 4 - f := by
        dsimp [f]; unfold mahlerF at *; linarith
      have hm_bound : m.natAbs ≤ 2 * f.natAbs + 2 := by
        by_contra hbig
        have hlt : 2 * (f.natAbs : ℤ) + 2 < (m.natAbs : ℤ) := by omega
        have hn_le : n ≤ (f.natAbs : ℤ) := hn_le_f
        have hupper : ((3 * n * m ^ 3).natAbs : ℤ) ≤ 18 * n ^ 4 + (f.natAbs : ℤ) := by
          rw [hm_cube_eq]
          have htri : (18 * n ^ 4 - f).natAbs ≤ (18 * n ^ 4).natAbs + f.natAbs :=
            Int.natAbs_sub_le (18 * n ^ 4) f
          have htriZ : ((18 * n ^ 4 - f).natAbs : ℤ) ≤ ((18 * n ^ 4).natAbs : ℤ) + (f.natAbs : ℤ) := by
            exact_mod_cast htri
          have h18 : ((18 * n ^ 4).natAbs : ℤ) = 18 * n ^ 4 := Int.natAbs_of_nonneg (by positivity)
          linarith
        have hmul_abs : ((3 * n * m ^ 3).natAbs : ℤ) = 3 * n * (m.natAbs : ℤ) ^ 3 := by
          rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow]
          push_cast
          rw [abs_of_pos hn]
        have hrhs : 18 * n ^ 4 + (f.natAbs : ℤ) ≤ n * (18 * (f.natAbs : ℤ) ^ 3 + (f.natAbs : ℤ)) := by
          have h1 : n ^ 3 ≤ (f.natAbs : ℤ) ^ 3 := pow_le_pow_left₀ (le_of_lt hn) hn_le 3
          nlinarith
        have hdiv3n : 3 * (m.natAbs : ℤ) ^ 3 ≤ 18 * (f.natAbs : ℤ) ^ 3 + (f.natAbs : ℤ) := by
          nlinarith
        have hcub : (2 * (f.natAbs : ℤ) + 2) ^ 3 < (m.natAbs : ℤ) ^ 3 :=
          pow_lt_pow_left₀ hlt (by positivity) (by norm_num)
        nlinarith [sq_nonneg (f.natAbs : ℤ)]
      have hm_mem : m ∈ Finset.Icc (-2 * (f.natAbs : ℤ) - 2) (2 * (f.natAbs : ℤ) + 2) := by
        rw [Finset.mem_Icc]
        omega
      have hn_mem : n ∈ Finset.Icc (1 : ℤ) (f.natAbs : ℤ) := by
        rw [Finset.mem_Icc]
        omega
      refine ⟨⟨f, (m, n)⟩, Finset.mem_sigma.mpr ⟨hf_mem, Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hm_mem, hn_mem⟩, hn, rfl⟩⟩, heq⟩
  choose g hg_mem hg_eq using hchoose
  have hS_le_W : S.card ≤ W.card := by
    refine Finset.card_le_card_of_injOn (fun y => if hy : y ∈ S then g y hy else ⟨0, (0, 0)⟩) ?_ ?_
    · intro y hy
      dsimp only
      split_ifs with h'
      · exact hg_mem y hy
      · exact absurd (Finset.mem_coe.mp hy) h'
    · intro y₁ hy₁ y₂ hy₂ hEq
      have hy₁' : y₁ ∈ S := Finset.mem_coe.mp hy₁
      have hy₂' : y₂ ∈ S := Finset.mem_coe.mp hy₂
      have hEq' : g y₁ hy₁' = g y₂ hy₂' := by
        dsimp only at hEq
        split_ifs at hEq
        exact hEq
      have h1 := hg_eq y₁ hy₁'
      have h2 := hg_eq y₂ hy₂'
      rw [hEq'] at h1
      have hf0 : (g y₂ hy₂').1 ≠ 0 := signedDivisors_ne_zero (Finset.mem_sigma.mp (hg_mem y₂ hy₂')).1
      have hsub : ((x : ℤ) - (y₁ : ℤ)) * (g y₂ hy₂').1 = ((x : ℤ) - (y₂ : ℤ)) * (g y₂ hy₂').1 := by
        linarith
      have hxy : (x : ℤ) - (y₁ : ℤ) = (x : ℤ) - (y₂ : ℤ) := mul_right_cancel₀ hf0 hsub
      omega
  have hW_le : W.card ≤ 2 * D1 ^ 2 := by
    dsimp [W]
    rw [Finset.card_sigma]
    have hsum : ∑ f ∈ Fset, (Pset f).card ≤ ∑ _f ∈ Fset, D1 := by
      apply Finset.sum_le_sum
      intro f hf
      have hf_ne : f ≠ 0 := signedDivisors_ne_zero hf
      have hP_le := mahlerF_fiber_card_le f hf_ne (Pset f) (fun p hp => (Finset.mem_filter.mp hp).2)
      have hf_dvd : f ∣ target := by
        unfold Fset signedDivisors at hf
        rcases Finset.mem_union.mp hf with hf1 | hf2
        · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hf1
          exact Int.natAbs_dvd_natAbs.mp (Nat.dvd_of_mem_divisors hd)
        · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hf2
          have hd' : d ∣ target.natAbs := Nat.dvd_of_mem_divisors hd
          exact Int.natAbs_dvd_natAbs.mp (by simpa using hd')
      have hf_abs_le : f.natAbs ≤ 24057 * M :=
        le_trans (Int.natAbs_le_of_dvd_ne_zero hf_dvd htarget_ne) htarget_abs_le
      have hf_abs_pos : 1 ≤ f.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hf_ne)
      exact hP_le.trans (hD1 f.natAbs hf_abs_pos hf_abs_le)
    calc
      ∑ f ∈ Fset, (Pset f).card ≤ ∑ _f ∈ Fset, D1 := hsum
      _ = Fset.card * D1 := by simp [sum_const]
      _ ≤ (2 * target.natAbs.divisors.card) * D1 :=
          Nat.mul_le_mul_right D1 (signedDivisors_card target)
      _ ≤ (2 * D1) * D1 := Nat.mul_le_mul_right D1 (Nat.mul_le_mul_left 2 hdiv_target)
      _ = 2 * D1 ^ 2 := by ring
  exact hS_le_W.trans hW_le

theorem mahler_affine_family_mass_bound (M : ℕ) (hM : 1 ≤ M) (A : Finset ℕ)
    (hA : A ⊆ Finset.Icc 1 M) (D1 : ℕ)
    (hD1 : ∀ j : ℕ, 1 ≤ j → j ≤ 24057 * M → j.divisors.card ≤ D1)
    (hD1_pos : 1 ≤ D1) :
    (((A ×ˢ (A ×ˢ A)).filter (fun t : ℕ × ℕ × ℕ =>
      IsAffineMahlerTriple (t.1 : ℤ) (t.2.1 : ℤ) (t.2.2 : ℤ))).card) ≤ 3 * D1 ^ 2 * A.card ^ 2 := by
  let S := (A ×ˢ (A ×ˢ A)).filter (fun t : ℕ × ℕ × ℕ =>
    IsAffineMahlerTriple (t.1 : ℤ) (t.2.1 : ℤ) (t.2.2 : ℤ))
  let S_eq := S.filter (fun t => t.1 = t.2.2)
  let S_ne := S.filter (fun t => t.1 ≠ t.2.2)
  have hsplit : S.card ≤ S_eq.card + S_ne.card := by
    have hsub : S ⊆ S_eq ∪ S_ne := by
      intro t ht
      by_cases h : t.1 = t.2.2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ht, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, h⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hEq : S_eq.card ≤ A.card ^ 2 := by
    have hinj : Set.InjOn (fun t : ℕ × ℕ × ℕ => (t.1, t.2.1)) (↑S_eq : Set (ℕ × ℕ × ℕ)) := by
      intro t₁ ht₁ t₂ ht₂ heq
      have h1 : t₁.1 = t₁.2.2 := (Finset.mem_filter.mp ht₁).2
      have h2 : t₂.1 = t₂.2.2 := (Finset.mem_filter.mp ht₂).2
      have hf := congrArg Prod.fst heq
      have hs := congrArg Prod.snd heq
      dsimp only at hf hs
      exact Prod.ext hf (Prod.ext hs (by omega))
    have hmaps : ∀ t ∈ S_eq, (t.1, t.2.1) ∈ A ×ˢ A := by
      intro t ht
      have hmem := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1
      exact Finset.mem_product.mpr ⟨(Finset.mem_product.mp hmem).1,
        (Finset.mem_product.mp (Finset.mem_product.mp hmem).2).1⟩
    calc
      S_eq.card ≤ (A ×ˢ A).card := Finset.card_le_card_of_injOn _ hmaps hinj
      _ = A.card ^ 2 := by rw [Finset.card_product]; ring
  have hNe : S_ne.card ≤ 2 * D1 ^ 2 * A.card ^ 2 := by
    let Pne := (A ×ˢ A).filter (fun p => p.1 ≠ p.2)
    let B := Pne.sigma fun p =>
      A.filter (fun y : ℕ => IsAffineMahlerTriple (p.1 : ℤ) (y : ℤ) (p.2 : ℤ))
    have hinj : Set.InjOn (fun t : ℕ × ℕ × ℕ => (⟨(t.1, t.2.2), t.2.1⟩ : Σ _ : ℕ × ℕ, ℕ))
        (↑S_ne : Set (ℕ × ℕ × ℕ)) := by
      intro t₁ _ t₂ _ heq
      have hfst : (t₁.1, t₁.2.2) = (t₂.1, t₂.2.2) := congrArg Sigma.fst heq
      have hsnd : t₁.2.1 = t₂.2.1 := eq_of_heq (Sigma.ext_iff.mp heq).2
      have hfst1 : t₁.1 = t₂.1 := (Prod.ext_iff.mp hfst).1
      have hfst2 : t₁.2.2 = t₂.2.2 := (Prod.ext_iff.mp hfst).2
      exact Prod.ext hfst1 (Prod.ext hsnd hfst2)
    have hmaps : ∀ t ∈ S_ne, (⟨(t.1, t.2.2), t.2.1⟩ : Σ _ : ℕ × ℕ, ℕ) ∈ B := by
      intro t ht
      have htS := (Finset.mem_filter.mp ht).1
      have ht_ne := (Finset.mem_filter.mp ht).2
      have hmem := (Finset.mem_filter.mp htS).1
      have htr := (Finset.mem_filter.mp htS).2
      have h1 := (Finset.mem_product.mp hmem).1
      have h2 := (Finset.mem_product.mp (Finset.mem_product.mp hmem).2).1
      have h3 := (Finset.mem_product.mp (Finset.mem_product.mp hmem).2).2
      exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1, h3⟩, ht_ne⟩,
        Finset.mem_filter.mpr ⟨h2, htr⟩⟩
    have hcard_le : S_ne.card ≤ B.card := Finset.card_le_card_of_injOn _ hmaps hinj
    have hB_le : B.card ≤ 2 * D1 ^ 2 * A.card ^ 2 := by
      dsimp [B]
      rw [Finset.card_sigma]
      have hsum : ∑ p ∈ Pne,
          (A.filter (fun y : ℕ => IsAffineMahlerTriple (p.1 : ℤ) (y : ℤ) (p.2 : ℤ))).card ≤
          ∑ _p ∈ Pne, 2 * D1 ^ 2 := by
        apply Finset.sum_le_sum
        intro p hp
        have hpA := (Finset.mem_filter.mp hp).1
        have hp_ne := (Finset.mem_filter.mp hp).2
        exact mahler_affine_pair_fiber_bound M hM A hA D1 hD1
          (Finset.mem_product.mp hpA).1 (Finset.mem_product.mp hpA).2 hp_ne
      calc
        ∑ p ∈ Pne, (A.filter (fun y : ℕ => IsAffineMahlerTriple (p.1 : ℤ) (y : ℤ) (p.2 : ℤ))).card
          ≤ ∑ _p ∈ Pne, 2 * D1 ^ 2 := hsum
        _ = Pne.card * (2 * D1 ^ 2) := by simp [sum_const]
        _ ≤ (A ×ˢ A).card * (2 * D1 ^ 2) :=
            Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
        _ = 2 * D1 ^ 2 * A.card ^ 2 := by rw [Finset.card_product]; ring
    exact hcard_le.trans hB_le
  have h1_le_D1sq : 1 ≤ D1 ^ 2 := Nat.pow_pos hD1_pos
  calc
    S.card ≤ S_eq.card + S_ne.card := hsplit
    _ ≤ A.card ^ 2 + 2 * D1 ^ 2 * A.card ^ 2 := Nat.add_le_add hEq hNe
    _ ≤ D1 ^ 2 * A.card ^ 2 + 2 * D1 ^ 2 * A.card ^ 2 := by
        exact Nat.add_le_add_right (Nat.le_mul_of_pos_left _ h1_le_D1sq) _
    _ = 3 * D1 ^ 2 * A.card ^ 2 := by ring

def IsAffineMahlerPermTriple (t : Fin 3 → ℕ) : Prop :=
  ∃ π : Equiv.Perm (Fin 3),
    IsAffineMahlerTriple (t (π 0) : ℤ) (t (π 1) : ℤ) (t (π 2) : ℤ)

theorem mahler_affine_perm_mass_bound (M : ℕ) (hM : 1 ≤ M) (A : Finset ℕ)
    (hA : A ⊆ Finset.Icc 1 M) (D1 : ℕ)
    (hD1 : ∀ j : ℕ, 1 ≤ j → j ≤ 24057 * M → j.divisors.card ≤ D1)
    (hD1_pos : 1 ≤ D1) :
    ((Fintype.piFinset fun _ : Fin 3 => A).filter IsAffineMahlerPermTriple).card ≤
      18 * D1 ^ 2 * A.card ^ 2 := by
  classical
  let T := Fintype.piFinset fun _ : Fin 3 => A
  let S := T.filter IsAffineMahlerPermTriple
  let M0 := (A ×ˢ (A ×ˢ A)).filter (fun t : ℕ × ℕ × ℕ =>
    IsAffineMahlerTriple (t.1 : ℤ) (t.2.1 : ℤ) (t.2.2 : ℤ))
  let W := (Finset.univ : Finset (Equiv.Perm (Fin 3))).product M0
  have hS_le_W : S.card ≤ W.card := by
    have hchoose : ∀ t ∈ S, ∃ w ∈ W,
        t (w.1 0) = w.2.1 ∧ t (w.1 1) = w.2.2.1 ∧ t (w.1 2) = w.2.2.2 := by
      intro t ht
      have htT := (Finset.mem_filter.mp ht).1
      have htP := (Finset.mem_filter.mp ht).2
      rcases htP with ⟨π, hπ⟩
      have h0 : t (π 0) ∈ A := (Fintype.mem_piFinset.mp htT) (π 0)
      have h1 : t (π 1) ∈ A := (Fintype.mem_piFinset.mp htT) (π 1)
      have h2 : t (π 2) ∈ A := (Fintype.mem_piFinset.mp htT) (π 2)
      refine ⟨(π, (t (π 0), t (π 1), t (π 2))), ?_, rfl, rfl, rfl⟩
      exact Finset.mem_product.mpr ⟨Finset.mem_univ π,
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h0, Finset.mem_product.mpr ⟨h1, h2⟩⟩, hπ⟩⟩
    choose g hg_mem hg_eq using hchoose
    refine Finset.card_le_card_of_injOn
      (fun t => if ht : t ∈ S then g t ht else (Equiv.refl _, (0, 0, 0))) ?_ ?_
    · intro t ht
      dsimp only
      split_ifs with h'
      · exact hg_mem t ht
      · exact absurd (Finset.mem_coe.mp ht) h'
    · intro t₁ ht₁ t₂ ht₂ hEq
      have ht₁' : t₁ ∈ S := Finset.mem_coe.mp ht₁
      have ht₂' : t₂ ∈ S := Finset.mem_coe.mp ht₂
      have hEq' : g t₁ ht₁' = g t₂ ht₂' := by
        dsimp only at hEq
        split_ifs at hEq
        exact hEq
      have hπ : (g t₁ ht₁').1 = (g t₂ ht₂').1 := congrArg Prod.fst hEq'
      have hm : (g t₁ ht₁').2 = (g t₂ ht₂').2 := congrArg Prod.snd hEq'
      have h1 := hg_eq t₁ ht₁'
      have h2 := hg_eq t₂ ht₂'
      rw [hπ, hm] at h1
      funext i
      have hi := ((g t₂ ht₂').1).apply_symm_apply i
      have hfin : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := fun j => by fin_cases j <;> simp
      rcases hfin (((g t₂ ht₂').1).symm i) with hj | hj | hj
      · rw [← hi, hj]; exact h1.1.trans h2.1.symm
      · rw [← hi, hj]; exact h1.2.1.trans h2.2.1.symm
      · rw [← hi, hj]; exact h1.2.2.trans h2.2.2.symm
  have hW_card : W.card ≤ 18 * D1 ^ 2 * A.card ^ 2 := by
    dsimp [W]
    rw [Finset.card_product, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    have hM0 := mahler_affine_family_mass_bound M hM A hA D1 hD1 hD1_pos
    have h3 : Nat.factorial 3 = 6 := by decide
    rw [h3]
    calc
      6 * M0.card ≤ 6 * (3 * D1 ^ 2 * A.card ^ 2) := Nat.mul_le_mul_left 6 hM0
      _ = 18 * D1 ^ 2 * A.card ^ 2 := by ring
  exact hS_le_W.trans hW_card

private theorem divisorPower (K : ℕ) (_hK : 0 < K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 0 < n → (n.divisors.card : ℝ) ^ K ≤ C * n := by
  have hl := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) K
    (by norm_num : (1 : ℝ) < 2)).bound (by norm_num : (0 : ℝ) < 1)
  obtain ⟨E, hE⟩ := Filter.eventually_atTop.mp hl
  let c : ℝ := (2 : ℝ) ^ K * ((E : ℝ) + 1) ^ K
  have hc : 1 ≤ c := by
    dsimp [c]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
      (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) E]))
  have small (e : ℕ) : ((e : ℝ) + 1) ^ K ≤ c * (2 : ℝ) ^ e := by
    by_cases h : e ≤ E
    · calc
        ((e : ℝ) + 1) ^ K ≤ ((E : ℝ) + 1) ^ K := pow_le_pow_left₀ (by positivity)
          (by exact_mod_cast Nat.add_le_add_right h 1) K
        _ ≤ c := le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
        _ ≤ c * (2 : ℝ) ^ e := le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
    · have he := hE e (by omega)
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul] at he
      have he1 : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast (by omega : 1 ≤ e)
      have h2e : (e : ℝ) + 1 ≤ 2 * (e : ℝ) := by linarith
      have hE1 : (1 : ℝ) ≤ ((E : ℝ) + 1) ^ K :=
        one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) E])
      calc
        ((e : ℝ) + 1) ^ K ≤ (2 * (e : ℝ)) ^ K := pow_le_pow_left₀ (by positivity) h2e K
        _ = (2 : ℝ) ^ K * (e : ℝ) ^ K := by rw [mul_pow]
        _ ≤ (2 : ℝ) ^ K * (2 : ℝ) ^ e := mul_le_mul_of_nonneg_left he (by positivity)
        _ ≤ c * (2 : ℝ) ^ e := mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_right (by positivity) hE1) (by positivity)
  let P : ℕ := 2 ^ K
  refine ⟨c ^ P, one_le_pow₀ hc, ?_⟩
  intro n hn
  have hprod : (∏ p ∈ n.primeFactors, (p : ℝ) ^ (n.factorization p)) = n := by
    exact_mod_cast (by
      simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn.ne' :
      (∏ p ∈ n.primeFactors, p ^ (n.factorization p)) = n)
  have hlocal (p : ℕ) (hp : p ∈ n.primeFactors) :
      ((n.factorization p : ℝ) + 1) ^ K ≤ (if p < P then c else 1) * (p : ℝ) ^ (n.factorization p) := by
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    split_ifs with h
    · exact (small _).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by norm_num) h2 _) (by linarith))
    · rw [one_mul]
      have he : ∀ e : ℕ, (e : ℝ) + 1 ≤ (2 : ℝ) ^ e := by
        intro e
        induction e with
        | zero => norm_num
        | succ e ih =>
          push_cast
          rw [pow_succ]
          linarith [show (0 : ℝ) ≤ e by positivity]
      calc
        _ ≤ ((2 : ℝ) ^ n.factorization p) ^ K := pow_le_pow_left₀ (by positivity) (he _) _
        _ = ((2 : ℝ) ^ K) ^ n.factorization p := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
        _ ≤ _ := pow_le_pow_left₀ (by positivity)
          (by exact_mod_cast (show 2 ^ K ≤ p by omega)) _
  have hcount : ((n.primeFactors.filter (· < P)).card) ≤ P := by
    have : n.primeFactors.filter (· < P) ⊆ range P := fun _ h => mem_range.mpr (mem_filter.mp h).2
    simpa using card_le_card this
  have hfactor : (∏ p ∈ n.primeFactors, if p < P then c else 1) ≤ c ^ P := by
    rw [← prod_filter, prod_const]
    exact pow_le_pow_right₀ hc hcount
  rw [Nat.card_divisors hn.ne', Nat.cast_prod, ← prod_pow]
  simp only [Nat.cast_add, Nat.cast_one]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, (if p < P then c else 1) * (p : ℝ) ^ (n.factorization p) :=
      prod_le_prod₀ (fun _ _ => by positivity) hlocal
    _ ≤ _ := by
      rw [prod_mul_distrib, hprod]
      exact mul_le_mul_of_nonneg_right hfactor (by positivity)

theorem divisor_bound {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 0 < m → (m.divisors.card : ℝ) ≤ C * (m : ℝ) ^ δ := by
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / δ)
  have hKpos : 0 < K := by
    by_contra! h0
    have hK0 : K = 0 := by omega
    rw [hK0, Nat.cast_zero] at hK
    have : 0 < 1 / δ := one_div_pos.mpr hδ
    linarith
  have hK_le : (1 : ℝ) / (K : ℝ) ≤ δ := by
    have hKR : (0 : ℝ) < K := by exact_mod_cast hKpos
    have h1 : 1 < (K : ℝ) * δ := (div_lt_iff₀ hδ).mp hK
    exact (div_le_iff₀ hKR).mpr (by linarith)
  obtain ⟨C, hC1, hpow⟩ := divisorPower K hKpos
  let p : ℝ := 1 / (K : ℝ)
  have hp0 : 0 ≤ p := by dsimp [p]; positivity
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC1
  have hC0 : 0 ≤ C := hCpos.le
  refine ⟨C ^ p, Real.rpow_pos_of_pos hCpos p, fun m hm => ?_⟩
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hKR : (K : ℝ) ≠ 0 := by exact_mod_cast hKpos.ne'
  have h1 := Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg m.divisors.card) K)
    (hpow m hm) hp0
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg m.divisors.card),
    Real.mul_rpow hC0 (Nat.cast_nonneg m)] at h1
  have hKp : (K : ℝ) * p = 1 := by dsimp [p]; field_simp [hKR]
  rw [hKp, Real.rpow_one] at h1
  have hm_exp : (m : ℝ) ^ p ≤ (m : ℝ) ^ δ :=
    Real.rpow_le_rpow_of_exponent_le hm1 hK_le
  exact h1.trans (mul_le_mul_of_nonneg_left hm_exp (Real.rpow_nonneg hC0 p))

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

private theorem quad_roots_card_le (A : Finset ℕ) (c2 c1 c0 : ℤ) (hc2 : c2 ≠ 0) :
    (A.filter (fun u : ℕ => c2 * (u : ℤ) ^ 2 + c1 * (u : ℤ) + c0 = 0)).card ≤ 2 := by
  classical
  let Q : Polynomial ℤ := Polynomial.C c2 * Polynomial.X ^ 2 + Polynomial.C c1 * Polynomial.X + Polynomial.C c0
  have hQdeg : Q.natDegree ≤ 2 := by
    dsimp [Q]
    apply (Polynomial.natDegree_add_le _ _).trans
    apply max_le
    · apply (Polynomial.natDegree_add_le _ _).trans
      apply max_le
      · exact (Polynomial.natDegree_mul_le).trans (by simp)
      · exact (Polynomial.natDegree_mul_le).trans (by simp)
    · simp
  have hQ0 : Q ≠ 0 := by
    intro hzero
    have hcoeff : Q.coeff 2 = c2 := by
      dsimp [Q]
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C]
      norm_num
    rw [hzero, Polynomial.coeff_zero] at hcoeff
    exact hc2 hcoeff.symm
  let emb : ℕ ↪ ℤ := ⟨Int.ofNat, fun _ _ h => Int.ofNat.inj h⟩
  have hc : (A.filter (fun u : ℕ => c2 * (u : ℤ) ^ 2 + c1 * (u : ℤ) + c0 = 0)).card =
      ((A.filter (fun u : ℕ => c2 * (u : ℤ) ^ 2 + c1 * (u : ℤ) + c0 = 0)).map emb).card :=
    (Finset.card_map emb).symm
  have hsub : (A.filter (fun u : ℕ => c2 * (u : ℤ) ^ 2 + c1 * (u : ℤ) + c0 = 0)).map emb ⊆
      Q.roots.toFinset := by
    intro z hz
    rcases Finset.mem_map.mp hz with ⟨u, hu, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ0]
    have hu_eq := (Finset.mem_filter.mp hu).2
    dsimp [Q]
    change Polynomial.eval (u : ℤ) (Polynomial.C c2 * Polynomial.X ^ 2 + Polynomial.C c1 * Polynomial.X + Polynomial.C c0) = 0
    simpa [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C] using hu_eq
  calc
    (A.filter (fun u : ℕ => c2 * (u : ℤ) ^ 2 + c1 * (u : ℤ) + c0 = 0)).card
      = ((A.filter (fun u : ℕ => c2 * (u : ℤ) ^ 2 + c1 * (u : ℤ) + c0 = 0)).map emb).card := hc
    _ ≤ Q.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ Q.roots.card := Multiset.toFinset_card_le Q.roots
    _ ≤ Q.natDegree := Polynomial.card_roots' Q
    _ ≤ 2 := hQdeg

private theorem cubic_eval_natAbs_le (P : Polynomial ℤ) (hdeg : P.natDegree = 3)
    (M : ℕ) (hM : 1 ≤ M) {x : ℕ} (hx : x ∈ Finset.Icc 1 M) :
    (P.eval (x : ℤ)).natAbs ≤ ∑ i ∈ range 4, (P.coeff i).natAbs * M ^ 3 := by
  have hxM : x ≤ M := (Finset.mem_Icc.mp hx).2
  rw [cubic_eval_eq P hdeg (x : ℤ)]
  have hx3 : (x : ℤ).natAbs ^ 3 ≤ M ^ 3 := by simpa using Nat.pow_le_pow_left hxM 3
  have hx2 : (x : ℤ).natAbs ^ 2 ≤ M ^ 3 := by
    have h1 : x ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left hxM 2
    have h2 : M ^ 2 ≤ M ^ 3 := by
      calc M ^ 2 = M ^ 2 * 1 := by ring
      _ ≤ M ^ 2 * M := Nat.mul_le_mul_left (M ^ 2) hM
      _ = M ^ 3 := by ring
    simpa using h1.trans h2
  have hx1 : (x : ℤ).natAbs ≤ M ^ 3 := by
    have hM3 : M ≤ M ^ 3 := by
      calc M = M * 1 := by ring
      _ ≤ M * M ^ 2 := Nat.mul_le_mul_left M (Nat.pow_pos hM)
      _ = M ^ 3 := by ring
    simpa using hxM.trans hM3
  have h1M : 1 ≤ M ^ 3 := Nat.pow_pos hM
  have h0 : (P.coeff 0).natAbs ≤ (P.coeff 0).natAbs * M ^ 3 := Nat.le_mul_of_pos_right _ h1M
  have h1 : (P.coeff 1 * (x : ℤ)).natAbs ≤ (P.coeff 1).natAbs * M ^ 3 := by
    rw [Int.natAbs_mul]; exact Nat.mul_le_mul_left _ hx1
  have h2 : (P.coeff 2 * (x : ℤ) ^ 2).natAbs ≤ (P.coeff 2).natAbs * M ^ 3 := by
    rw [Int.natAbs_mul, Int.natAbs_pow]; exact Nat.mul_le_mul_left _ hx2
  have h3 : (P.coeff 3 * (x : ℤ) ^ 3).natAbs ≤ (P.coeff 3).natAbs * M ^ 3 := by
    rw [Int.natAbs_mul, Int.natAbs_pow]; exact Nat.mul_le_mul_left _ hx3
  have htri : (P.coeff 3 * (x : ℤ) ^ 3 + P.coeff 2 * (x : ℤ) ^ 2 + P.coeff 1 * (x : ℤ) + P.coeff 0).natAbs ≤
      (P.coeff 3 * (x : ℤ) ^ 3).natAbs + (P.coeff 2 * (x : ℤ) ^ 2).natAbs +
        (P.coeff 1 * (x : ℤ)).natAbs + (P.coeff 0).natAbs :=
    (Int.natAbs_add_le _ _).trans (Nat.add_le_add_right
      ((Int.natAbs_add_le _ _).trans (Nat.add_le_add_right (Int.natAbs_add_le _ _) _)) _)
  have hsum_range : (∑ i ∈ range 4, (P.coeff i).natAbs * M ^ 3) =
      (P.coeff 0).natAbs * M ^ 3 + (P.coeff 1).natAbs * M ^ 3 +
      (P.coeff 2).natAbs * M ^ 3 + (P.coeff 3).natAbs * M ^ 3 := by
    simp [Finset.sum_range_succ]
  have hsum4 := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h3 h2) h1) h0
  linarith [htri, hsum4, hsum_range]

private theorem cubic_factor_id (P : Polynomial ℤ) (hdeg : P.natDegree = 3) (s : ℤ)
    (u v : ℕ) (huv : P.eval (u : ℤ) + P.eval (v : ℤ) = s) :
    let a := P.coeff 3
    let b := P.coeff 2
    let c := P.coeff 1
    let e := P.coeff 0
    let ell : ℤ := 9 * a * c - 3 * b ^ 2
    let c0 : ℤ := 27 * a ^ 2 * e - 9 * a * b * c + 2 * b ^ 3
    let rhs : ℤ := 27 * a ^ 2 * s - 2 * c0
    ((3 * a * (u : ℤ) + b) + (3 * a * (v : ℤ) + b)) *
      ((3 * a * (u : ℤ) + b) ^ 2 - (3 * a * (u : ℤ) + b) * (3 * a * (v : ℤ) + b) +
        (3 * a * (v : ℤ) + b) ^ 2 + ell) = rhs := by
  intro a b c e ell c0 rhs
  have hu := cubic_depress a b c e (u : ℤ)
  have hv := cubic_depress a b c e (v : ℤ)
  rw [← cubic_eval_eq P hdeg (u : ℤ)] at hu
  rw [← cubic_eval_eq P hdeg (v : ℤ)] at hv
  dsimp [ell, c0, rhs]
  calc
    ((3 * a * (u : ℤ) + b) + (3 * a * (v : ℤ) + b)) *
        ((3 * a * (u : ℤ) + b) ^ 2 - (3 * a * (u : ℤ) + b) * (3 * a * (v : ℤ) + b) +
          (3 * a * (v : ℤ) + b) ^ 2 + (9 * a * c - 3 * b ^ 2))
      = ((3 * a * (u : ℤ) + b) ^ 3 + (9 * a * c - 3 * b ^ 2) * (3 * a * (u : ℤ) + b) +
          (27 * a ^ 2 * e - 9 * a * b * c + 2 * b ^ 3)) +
        ((3 * a * (v : ℤ) + b) ^ 3 + (9 * a * c - 3 * b ^ 2) * (3 * a * (v : ℤ) + b) +
          (27 * a ^ 2 * e - 9 * a * b * c + 2 * b ^ 3)) -
        2 * (27 * a ^ 2 * e - 9 * a * b * c + 2 * b ^ 3) := by ring
    _ = 27 * a ^ 2 * P.eval (u : ℤ) + 27 * a ^ 2 * P.eval (v : ℤ) -
          2 * (27 * a ^ 2 * e - 9 * a * b * c + 2 * b ^ 3) := by rw [← hu, ← hv]
    _ = 27 * a ^ 2 * s - 2 * (27 * a ^ 2 * e - 9 * a * b * c + 2 * b ^ 3) := by
        rw [← huv]; ring

private theorem cubic_pair_sum_rhs_zero (P : Polynomial ℤ) (hdeg : P.natDegree = 3)
    (A : Finset ℕ) (s : ℤ) (D2 : ℕ) (hD2_pos : 1 ≤ D2) (ha0 : P.coeff 3 ≠ 0)
    (hrhs0 : 27 * (P.coeff 3) ^ 2 * s - 2 * (27 * (P.coeff 3) ^ 2 * (P.coeff 0) -
      9 * (P.coeff 3) * (P.coeff 2) * (P.coeff 1) + 2 * (P.coeff 2) ^ 3) = 0) :
    ((A ×ˢ A).filter (fun p : ℕ × ℕ => P.eval (p.1 : ℤ) + P.eval (p.2 : ℤ) = s)).card ≤
      (4 + (2 * (P.coeff 2).natAbs + 1) +
        (4 * (9 * (P.coeff 3).natAbs * (P.coeff 1).natAbs + 3 * (P.coeff 2).natAbs ^ 2) + 3) ^ 2) *
        D2 := by
  classical
  let a := P.coeff 3
  let b := P.coeff 2
  let c := P.coeff 1
  let ell : ℤ := 9 * a * c - 3 * b ^ 2
  let S := (A ×ˢ A).filter (fun p : ℕ × ℕ => P.eval (p.1 : ℤ) + P.eval (p.2 : ℤ) = s)
  let S1 := S.filter (fun p => 3 * a * ((p.1 : ℤ) + (p.2 : ℤ)) + 2 * b = 0)
  let S2 := S.filter (fun p =>
    (3 * a * (p.1 : ℤ) + b) ^ 2 - (3 * a * (p.1 : ℤ) + b) * (3 * a * (p.2 : ℤ) + b) +
      (3 * a * (p.2 : ℤ) + b) ^ 2 + ell = 0)
  have hsub : S ⊆ S1 ∪ S2 := by
    intro p hp
    have heq := cubic_factor_id P hdeg s p.1 p.2 (Finset.mem_filter.mp hp).2
    dsimp only at heq
    change _ = _ at heq
    rw [hrhs0] at heq
    rcases mul_eq_zero.mp heq with hL | hR
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, by linarith⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, hR⟩)
  have hS1_le : S1.card ≤ 2 * b.natAbs + 1 := by
    let fsum : ℕ × ℕ → ℕ := fun p => p.1
    have hmaps : ∀ p ∈ S1, p.1 ≤ 2 * b.natAbs := by
      intro p hp
      have hlin := (Finset.mem_filter.mp hp).2
      have hsum_eq : (3 * a) * ((p.1 : ℤ) + (p.2 : ℤ)) = -(2 * b) := by linarith
      have heq_abs := congrArg Int.natAbs hsum_eq
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_mul] at heq_abs
      have hp_abs : ((p.1 : ℤ) + (p.2 : ℤ)).natAbs = p.1 + p.2 := by exact_mod_cast rfl
      have h3_abs : (3 : ℤ).natAbs = 3 := rfl
      have h2_abs : (2 : ℤ).natAbs = 2 := rfl
      rw [h3_abs, hp_abs, h2_abs] at heq_abs
      have ha_pos : 1 ≤ a.natAbs := Int.natAbs_pos.mpr ha0
      have hle_prod : p.1 ≤ (3 * a.natAbs) * (p.1 + p.2) := by nlinarith
      omega
    have hinj : Set.InjOn fsum (↑S1 : Set (ℕ × ℕ)) := by
      intro p₁ hp₁ p₂ hp₂ hf
      have h1 := (Finset.mem_filter.mp hp₁).2
      have h2 := (Finset.mem_filter.mp hp₂).2
      have hp1_eq : p₁.1 = p₂.1 := hf
      have h3a0 : 3 * a ≠ 0 := mul_ne_zero (by norm_num) ha0
      have hp_sum : (p₁.1 : ℤ) + (p₁.2 : ℤ) = (p₂.1 : ℤ) + (p₂.2 : ℤ) :=
        mul_left_cancel₀ h3a0 (by linarith)
      exact Prod.ext hp1_eq (by omega)
    calc
      S1.card ≤ (Finset.range (2 * b.natAbs + 1)).card :=
        Finset.card_le_card_of_injOn fsum (fun p hp => Finset.mem_range.mpr (Nat.lt_succ_of_le (hmaps p hp))) hinj
      _ = 2 * b.natAbs + 1 := Finset.card_range _
  have hS2_le : S2.card ≤ (4 * (9 * a.natAbs * c.natAbs + 3 * b.natAbs ^ 2) + 3) ^ 2 := by
    let Lbound : ℕ := 2 * (9 * a.natAbs * c.natAbs + 3 * b.natAbs ^ 2) + 1
    let Box := Finset.Icc (-(Lbound : ℤ)) (Lbound : ℤ) ×ˢ Finset.Icc (-(Lbound : ℤ)) (Lbound : ℤ)
    have hmaps : ∀ p ∈ S2, (3 * a * (p.1 : ℤ) + b, 3 * a * (p.2 : ℤ) + b) ∈ Box := by
      intro p hp
      have hq := (Finset.mem_filter.mp hp).2
      set X := 3 * a * (p.1 : ℤ) + b
      set Y := 3 * a * (p.2 : ℤ) + b
      have h2id : X ^ 2 + Y ^ 2 + (X - Y) ^ 2 = -2 * ell := by linarith
      have hell_le : -2 * ell ≤ 2 * ((9 * a.natAbs * c.natAbs + 3 * b.natAbs ^ 2 : ℕ) : ℤ) := by
        dsimp [ell]
        have hac : -(a * c) ≤ |a| * |c| := by
          rw [← abs_mul]
          exact neg_le_abs _
        have hb2 : b ^ 2 = |b| ^ 2 := (sq_abs b).symm
        push_cast
        linarith
      have hLge : (Lbound : ℤ) ≥ 2 * ((9 * a.natAbs * c.natAbs + 3 * b.natAbs ^ 2 : ℕ) : ℤ) + 1 := by
        dsimp [Lbound]; push_cast; linarith
      have hX2 : X ^ 2 ≤ (Lbound : ℤ) ^ 2 := by
        have : X ^ 2 ≤ -2 * ell := by nlinarith [sq_nonneg Y, sq_nonneg (X - Y)]
        nlinarith
      have hY2 : Y ^ 2 ≤ (Lbound : ℤ) ^ 2 := by
        have : Y ^ 2 ≤ -2 * ell := by nlinarith [sq_nonneg X, sq_nonneg (X - Y)]
        nlinarith
      have hXL : -(Lbound : ℤ) ≤ X ∧ X ≤ (Lbound : ℤ) := by constructor <;> nlinarith
      have hYL : -(Lbound : ℤ) ≤ Y ∧ Y ≤ (Lbound : ℤ) := by constructor <;> nlinarith
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr hXL, Finset.mem_Icc.mpr hYL⟩
    have hinj : Set.InjOn (fun p : ℕ × ℕ => (3 * a * (p.1 : ℤ) + b, 3 * a * (p.2 : ℤ) + b))
        (↑S2 : Set (ℕ × ℕ)) := by
      intro p₁ _ p₂ _ hEq
      have h1 : 3 * a * (p₁.1 : ℤ) + b = 3 * a * (p₂.1 : ℤ) + b := congrArg Prod.fst hEq
      have h2 : 3 * a * (p₁.2 : ℤ) + b = 3 * a * (p₂.2 : ℤ) + b := congrArg Prod.snd hEq
      have h3a0 : 3 * a ≠ 0 := mul_ne_zero (by norm_num) ha0
      have hp1 : (p₁.1 : ℤ) = (p₂.1 : ℤ) := mul_left_cancel₀ h3a0 (by linarith)
      have hp2 : (p₁.2 : ℤ) = (p₂.2 : ℤ) := mul_left_cancel₀ h3a0 (by linarith)
      exact Prod.ext (by omega) (by omega)
    have hBox_card : Box.card = (2 * Lbound + 1) ^ 2 := by
      dsimp [Box]
      rw [Finset.card_product, Int.card_Icc]
      have hlen : ((Lbound : ℤ) + 1 - -(Lbound : ℤ)).toNat = 2 * Lbound + 1 := by omega
      rw [hlen]; ring
    have hL_eq : 2 * Lbound + 1 = 4 * (9 * a.natAbs * c.natAbs + 3 * b.natAbs ^ 2) + 3 := by
      dsimp [Lbound]; ring
    calc
      S2.card ≤ Box.card := Finset.card_le_card_of_injOn _ hmaps hinj
      _ = (4 * (9 * a.natAbs * c.natAbs + 3 * b.natAbs ^ 2) + 3) ^ 2 := by rw [hBox_card, hL_eq]
  calc
    S.card ≤ (S1 ∪ S2).card := Finset.card_le_card hsub
    _ ≤ S1.card + S2.card := Finset.card_union_le _ _
    _ ≤ (2 * b.natAbs + 1) +
        (4 * (9 * a.natAbs * c.natAbs + 3 * b.natAbs ^ 2) + 3) ^ 2 := Nat.add_le_add hS1_le hS2_le
    _ ≤ (4 + (2 * b.natAbs + 1) +
        (4 * (9 * a.natAbs * c.natAbs + 3 * b.natAbs ^ 2) + 3) ^ 2) * D2 := by
        have hle1 : (2 * b.natAbs + 1) +
            (4 * (9 * a.natAbs * c.natAbs + 3 * b.natAbs ^ 2) + 3) ^ 2 ≤
            4 + (2 * b.natAbs + 1) +
            (4 * (9 * a.natAbs * c.natAbs + 3 * b.natAbs ^ 2) + 3) ^ 2 := by omega
        exact hle1.trans (Nat.le_mul_of_pos_right _ hD2_pos)

private theorem cubic_pair_sum_rhs_ne_zero (P : Polynomial ℤ) (hdeg : P.natDegree = 3)
    (M : ℕ) (hM : 1 ≤ M) (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 M)
    (s : ℤ) (D2 : ℕ) (ha0 : P.coeff 3 ≠ 0)
    (hD2 : ∀ j : ℕ, 1 ≤ j →
      j ≤ (54 * (P.coeff 3).natAbs ^ 2 *
        (∑ i ∈ range 4, (P.coeff i).natAbs * M ^ 3) +
        2 * (27 * (P.coeff 3).natAbs ^ 2 * (P.coeff 0).natAbs +
          9 * (P.coeff 3).natAbs * (P.coeff 2).natAbs * (P.coeff 1).natAbs +
          2 * (P.coeff 2).natAbs ^ 3) + 1) →
      j.divisors.card ≤ D2)
    (hrhs0 : 27 * (P.coeff 3) ^ 2 * s - 2 * (27 * (P.coeff 3) ^ 2 * (P.coeff 0) -
      9 * (P.coeff 3) * (P.coeff 2) * (P.coeff 1) + 2 * (P.coeff 2) ^ 3) ≠ 0) :
    ((A ×ˢ A).filter (fun p : ℕ × ℕ => P.eval (p.1 : ℤ) + P.eval (p.2 : ℤ) = s)).card ≤ 4 * D2 := by
  classical
  let a := P.coeff 3
  let b := P.coeff 2
  let c := P.coeff 1
  let e := P.coeff 0
  let ell : ℤ := 9 * a * c - 3 * b ^ 2
  let c0 : ℤ := 27 * a ^ 2 * e - 9 * a * b * c + 2 * b ^ 3
  let rhs : ℤ := 27 * a ^ 2 * s - 2 * c0
  let S := (A ×ˢ A).filter (fun p : ℕ × ℕ => P.eval (p.1 : ℤ) + P.eval (p.2 : ℤ) = s)
  by_cases hS_empty : S = ∅
  · change S.card ≤ 4 * D2
    rw [hS_empty, Finset.card_empty]
    exact Nat.zero_le _
  · obtain ⟨p₀, hp₀⟩ := Finset.nonempty_iff_ne_empty.mpr hS_empty
    have hp₀A := (Finset.mem_filter.mp hp₀).1
    have hp₀_eq := (Finset.mem_filter.mp hp₀).2
    have hu0_mem := (Finset.mem_product.mp hp₀A).1
    have hv0_mem := (Finset.mem_product.mp hp₀A).2
    have hs_bound : s.natAbs ≤ 2 * (∑ i ∈ range 4, (P.coeff i).natAbs * M ^ 3) := by
      rw [← hp₀_eq]
      have h1 := cubic_eval_natAbs_le P hdeg M hM (hA hu0_mem)
      have h2 := cubic_eval_natAbs_le P hdeg M hM (hA hv0_mem)
      have htri := Int.natAbs_add_le (P.eval (p₀.1 : ℤ)) (P.eval (p₀.2 : ℤ))
      omega
    have hc0_bound : c0.natAbs ≤ 27 * a.natAbs ^ 2 * e.natAbs +
        9 * a.natAbs * b.natAbs * c.natAbs + 2 * b.natAbs ^ 3 := by
      dsimp [c0]
      have t1 : (27 * a ^ 2 * e).natAbs = 27 * a.natAbs ^ 2 * e.natAbs := by
        rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow]; rfl
      have t2 : (9 * a * b * c).natAbs = 9 * a.natAbs * b.natAbs * c.natAbs := by
        rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul]; rfl
      have t3 : (2 * b ^ 3).natAbs = 2 * b.natAbs ^ 3 := by
        rw [Int.natAbs_mul, Int.natAbs_pow]; rfl
      have htri := (Int.natAbs_add_le (27 * a ^ 2 * e - 9 * a * b * c) (2 * b ^ 3)).trans
        (Nat.add_le_add_right (Int.natAbs_sub_le _ _) _)
      rw [t1, t2, t3] at htri
      exact htri
    have hrhs_bound : rhs.natAbs ≤ 54 * a.natAbs ^ 2 *
        (∑ i ∈ range 4, (P.coeff i).natAbs * M ^ 3) +
        2 * (27 * a.natAbs ^ 2 * e.natAbs + 9 * a.natAbs * b.natAbs * c.natAbs + 2 * b.natAbs ^ 3) + 1 := by
      dsimp [rhs]
      have hmul : (27 * a ^ 2 * s).natAbs = 27 * a.natAbs ^ 2 * s.natAbs := by
        rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow]; rfl
      have h1 : (27 * a ^ 2 * s).natAbs ≤ 54 * a.natAbs ^ 2 * (∑ i ∈ range 4, (P.coeff i).natAbs * M ^ 3) := by
        rw [hmul]; nlinarith [hs_bound]
      have h2 : (2 * c0).natAbs = 2 * c0.natAbs := by rw [Int.natAbs_mul]; rfl
      have h3 : (27 * a ^ 2 * s - 2 * c0).natAbs ≤ (27 * a ^ 2 * s).natAbs + (2 * c0).natAbs :=
        Int.natAbs_sub_le _ _
      omega
    have hrhs_pos : 1 ≤ rhs.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hrhs0)
    have hdiv_rhs : rhs.natAbs.divisors.card ≤ D2 := hD2 rhs.natAbs hrhs_pos hrhs_bound
    let Dset := signedDivisors rhs
    let S_by_d (d : ℤ) : Finset (ℕ × ℕ) :=
      S.filter (fun p => (3 * a * (p.1 : ℤ) + b) + (3 * a * (p.2 : ℤ) + b) = d)
    have hsub : S ⊆ Dset.biUnion S_by_d := by
      intro p hp
      have hfac := cubic_factor_id P hdeg s p.1 p.2 (Finset.mem_filter.mp hp).2
      have hdvd : (3 * a * (p.1 : ℤ) + b) + (3 * a * (p.2 : ℤ) + b) ∣ rhs := ⟨_, hfac.symm⟩
      exact Finset.mem_biUnion.mpr ⟨_, signedDivisors_mem hrhs0 hdvd, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
    have hfib (d : ℤ) (hd : d ∈ Dset) : (S_by_d d).card ≤ 2 := by
      have hd_ne : d ≠ 0 := signedDivisors_ne_zero hd
      let f : ℕ × ℕ → ℕ := fun p => p.1
      have hinj : Set.InjOn f (↑(S_by_d d) : Set (ℕ × ℕ)) := by
        intro p₁ hp₁ p₂ hp₂ hf
        have h1 := (Finset.mem_filter.mp hp₁).2
        have h2 := (Finset.mem_filter.mp hp₂).2
        have hp1_eq : p₁.1 = p₂.1 := hf
        have h3a0 : 3 * a ≠ 0 := mul_ne_zero (by norm_num) ha0
        have hp_sum : (p₁.1 : ℤ) + (p₁.2 : ℤ) = (p₂.1 : ℤ) + (p₂.2 : ℤ) :=
          mul_left_cancel₀ h3a0 (by linarith)
        exact Prod.ext hp1_eq (by omega)
      have hmaps : ∀ p ∈ S_by_d d, p.1 ∈ A.filter (fun u : ℕ =>
          (d * (27 * a ^ 2)) * (u : ℤ) ^ 2 + (d * (18 * a * b - 9 * a * d)) * (u : ℤ) +
            (d * (3 * b ^ 2 - 3 * b * d + d ^ 2 + ell) - rhs) = 0) := by
        intro p hp
        have hpS := (Finset.mem_filter.mp hp).1
        have hsum := (Finset.mem_filter.mp hp).2
        have hpA := (Finset.mem_filter.mp hpS).1
        have hfac := cubic_factor_id P hdeg s p.1 p.2 (Finset.mem_filter.mp hpS).2
        refine Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hpA).1, ?_⟩
        set X := 3 * a * (p.1 : ℤ) + b
        set Y := 3 * a * (p.2 : ℤ) + b
        have hfac2 : d * (3 * X ^ 2 - 3 * d * X + d ^ 2 + ell) = rhs := by
          have hid : (X + Y) * (X ^ 2 - X * Y + Y ^ 2 + ell) =
              (X + Y) * (3 * X ^ 2 - 3 * (X + Y) * X + (X + Y) ^ 2 + ell) := by ring
          dsimp only at hfac
          rw [hid, hsum] at hfac
          exact hfac
        have hX_exp : d * (3 * X ^ 2 - 3 * d * X + d ^ 2 + ell) - rhs =
            (d * (27 * a ^ 2)) * (p.1 : ℤ) ^ 2 + (d * (18 * a * b - 9 * a * d)) * (p.1 : ℤ) +
              (d * (3 * b ^ 2 - 3 * b * d + d ^ 2 + ell) - rhs) := by
          dsimp [X]; ring
        linarith
      have hc2_ne : d * (27 * a ^ 2) ≠ 0 := mul_ne_zero hd_ne (mul_ne_zero (by norm_num) (pow_ne_zero 2 ha0))
      calc
        (S_by_d d).card ≤ (A.filter (fun u : ℕ =>
            (d * (27 * a ^ 2)) * (u : ℤ) ^ 2 + (d * (18 * a * b - 9 * a * d)) * (u : ℤ) +
              (d * (3 * b ^ 2 - 3 * b * d + d ^ 2 + ell) - rhs) = 0)).card :=
          Finset.card_le_card_of_injOn f hmaps hinj
        _ ≤ 2 := quad_roots_card_le A _ _ _ hc2_ne
    calc
      S.card ≤ (Dset.biUnion S_by_d).card := Finset.card_le_card hsub
      _ ≤ ∑ d ∈ Dset, (S_by_d d).card := Finset.card_biUnion_le
      _ ≤ ∑ _d ∈ Dset, 2 := Finset.sum_le_sum hfib
      _ = Dset.card * 2 := by simp [sum_const]
      _ ≤ (2 * rhs.natAbs.divisors.card) * 2 := Nat.mul_le_mul_right 2 (signedDivisors_card rhs)
      _ ≤ (2 * D2) * 2 := Nat.mul_le_mul_right 2 (Nat.mul_le_mul_left 2 hdiv_rhs)
      _ = 4 * D2 := by ring

theorem cubic_pair_sum_fiber_bound (P : Polynomial ℤ) (hdeg : P.natDegree = 3)
    (M : ℕ) (hM : 1 ≤ M) (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 M)
    (s : ℤ) (D2 : ℕ)
    (hD2 : ∀ j : ℕ, 1 ≤ j →
      j ≤ (54 * (P.coeff 3).natAbs ^ 2 *
        (∑ i ∈ range 4, (P.coeff i).natAbs * M ^ 3) +
        2 * (27 * (P.coeff 3).natAbs ^ 2 * (P.coeff 0).natAbs +
          9 * (P.coeff 3).natAbs * (P.coeff 2).natAbs * (P.coeff 1).natAbs +
          2 * (P.coeff 2).natAbs ^ 3) + 1) →
      j.divisors.card ≤ D2)
    (hD2_pos : 1 ≤ D2) :
    ((A ×ˢ A).filter (fun p : ℕ × ℕ => P.eval (p.1 : ℤ) + P.eval (p.2 : ℤ) = s)).card ≤
      (4 + (2 * (P.coeff 2).natAbs + 1) +
        (4 * (9 * (P.coeff 3).natAbs * (P.coeff 1).natAbs + 3 * (P.coeff 2).natAbs ^ 2) + 3) ^ 2) *
        D2 := by
  have hP0 : P ≠ 0 := fun h0 => by simp [h0] at hdeg
  have ha0 : P.coeff 3 ≠ 0 := by
    have hl := Polynomial.leadingCoeff_ne_zero.mpr hP0
    rw [Polynomial.leadingCoeff, hdeg] at hl
    exact hl
  by_cases hrhs0 : 27 * (P.coeff 3) ^ 2 * s - 2 * (27 * (P.coeff 3) ^ 2 * (P.coeff 0) -
      9 * (P.coeff 3) * (P.coeff 2) * (P.coeff 1) + 2 * (P.coeff 2) ^ 3) = 0
  · exact cubic_pair_sum_rhs_zero P hdeg A s D2 hD2_pos ha0 hrhs0
  · refine (cubic_pair_sum_rhs_ne_zero P hdeg M hM A hA s D2 ha0 hD2 hrhs0).trans ?_
    exact Nat.mul_le_mul_right D2 (by omega)

private theorem mahler_affine_S_at_card_le (P : Polynomial ℤ) (A : Finset ℕ)
    (C0 D : ℕ)
    (hpair : ∀ s : ℤ,
      ((A ×ˢ A).filter (fun p : ℕ × ℕ => P.eval (p.1 : ℤ) + P.eval (p.2 : ℤ) = s)).card ≤ C0 * D)
    (hmah : ((Fintype.piFinset fun _ : Fin 3 => A).filter IsAffineMahlerPermTriple).card ≤
      18 * D ^ 2 * A.card ^ 2)
    (t : Fin 6 × Fin 6 × Fin 6) (ht_ord : t.1 < t.2.1 ∧ t.2.1 < t.2.2) :
    let w : (Fin 3 → ℕ) → ℤ := fun u => ∑ j : Fin 3, P.eval (u j : ℤ)
    let T := Fintype.piFinset fun _ : Fin 3 => A
    let tripleAt : ((Fin 3 → ℕ) × (Fin 3 → ℕ)) → Fin 3 → Fin 6 → ℕ := fun z _ =>
      fun i => if h : i.val < 3 then z.1 ⟨i.val, h⟩ else z.2 ⟨i.val - 3, by omega⟩
    ((T.product T).filter (fun z : (Fin 3 → ℕ) × (Fin 3 → ℕ) =>
      w z.1 = w z.2 ∧
      IsAffineMahlerPermTriple (fun r : Fin 3 =>
        match r with
        | 0 => tripleAt z 0 t.1
        | 1 => tripleAt z 0 t.2.1
        | 2 => tripleAt z 0 t.2.2))).card ≤ 18 * D ^ 2 * A.card ^ 2 * (C0 * D * A.card) := by
  let w : (Fin 3 → ℕ) → ℤ := fun u => ∑ j : Fin 3, P.eval (u j : ℤ)
  let T := Fintype.piFinset fun _ : Fin 3 => A
  let tripleAt : ((Fin 3 → ℕ) × (Fin 3 → ℕ)) → Fin 3 → Fin 6 → ℕ := fun z _ =>
    fun i => if h : i.val < 3 then z.1 ⟨i.val, h⟩ else z.2 ⟨i.val - 3, by omega⟩
  let S_at := (T.product T).filter (fun z : (Fin 3 → ℕ) × (Fin 3 → ℕ) =>
    w z.1 = w z.2 ∧
    IsAffineMahlerPermTriple (fun r : Fin 3 =>
      match r with
      | 0 => tripleAt z 0 t.1
      | 1 => tripleAt z 0 t.2.1
      | 2 => tripleAt z 0 t.2.2))
  let f3 : Fin 3 → Fin 6 := fun r => match r with | 0 => t.1 | 1 => t.2.1 | 2 => t.2.2
  have hf3_inj : Function.Injective f3 := by
    intro r₁ r₂ hr
    fin_cases r₁ <;> fin_cases r₂ <;> simp [f3] at hr <;> omega
  let rem : Finset (Fin 6) := Finset.univ.filter (fun i : Fin 6 => i ≠ t.1 ∧ i ≠ t.2.1 ∧ i ≠ t.2.2)
  have hunion_rem : rem ∪ Finset.image f3 Finset.univ = Finset.univ := by
    ext i
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_image]
    simp only [Finset.mem_univ, true_and]
    constructor
    · intro _; trivial
    · intro _
      by_cases h1 : i = t.1
      · right; exact ⟨0, h1.symm⟩
      · by_cases h2 : i = t.2.1
        · right; exact ⟨1, h2.symm⟩
        · by_cases h3 : i = t.2.2
          · right; exact ⟨2, h3.symm⟩
          · left; exact ⟨h1, h2, h3⟩
  have hdisj_rem : Disjoint rem (Finset.image f3 Finset.univ) := by
    rw [Finset.disjoint_left]
    intro i hi hfi
    rcases Finset.mem_image.mp hfi with ⟨r, _, rfl⟩
    have hi' := (Finset.mem_filter.mp hi).2
    fin_cases r <;> simp [f3] at hi'
  have hrem_card : rem.card = 3 := by
    have himg : (Finset.image f3 Finset.univ).card = 3 := by
      rw [Finset.card_image_of_injective _ hf3_inj, Finset.card_fin]
    have hsum_card := Finset.card_union_of_disjoint hdisj_rem
    rw [hunion_rem, Finset.card_fin, himg] at hsum_card
    omega
  let g3 : Fin 3 → Fin 6 := fun r => (rem.orderEmbOfFin hrem_card) r
  have hg3_inj : Function.Injective g3 := (rem.orderEmbOfFin hrem_card).injective
  have hg3_mem : ∀ r : Fin 3, g3 r ∈ rem := fun r => Finset.orderEmbOfFin_mem rem hrem_card r
  have himg_g : Finset.image g3 Finset.univ = rem := by
    refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr fun r _ => hg3_mem r) ?_
    rw [Finset.card_image_of_injective _ hg3_inj, Finset.card_fin, hrem_card]
  let sigma6 : Fin 6 → ℤ := fun i => if i.val < 3 then 1 else -1
  have hsum6 : ∀ z : (Fin 3 → ℕ) × (Fin 3 → ℕ),
      (∑ i : Fin 6, sigma6 i * P.eval (tripleAt z 0 i : ℤ)) = w z.1 - w z.2 := by
    intro z
    simp only [Fin.sum_univ_six, sigma6, tripleAt, w, Fin.sum_univ_three]
    norm_num; ring
  have hrem_pigeon : ∃ r₁ r₂ r₃ : Fin 3, r₁ ≠ r₂ ∧ r₁ ≠ r₃ ∧ r₂ ≠ r₃ ∧
      sigma6 (g3 r₁) = sigma6 (g3 r₂) := by
    have h0 : sigma6 (g3 0) = 1 ∨ sigma6 (g3 0) = -1 := by dsimp [sigma6]; split_ifs <;> simp
    have h1 : sigma6 (g3 1) = 1 ∨ sigma6 (g3 1) = -1 := by dsimp [sigma6]; split_ifs <;> simp
    have h2 : sigma6 (g3 2) = 1 ∨ sigma6 (g3 2) = -1 := by dsimp [sigma6]; split_ifs <;> simp
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact ⟨0, 1, 2, by decide, by decide, by decide, h0.trans h1.symm⟩
    · exact ⟨0, 1, 2, by decide, by decide, by decide, h0.trans h1.symm⟩
    · exact ⟨0, 2, 1, by decide, by decide, by decide, h0.trans h2.symm⟩
    · exact ⟨1, 2, 0, by decide, by decide, by decide, h1.trans h2.symm⟩
    · exact ⟨1, 2, 0, by decide, by decide, by decide, h1.trans h2.symm⟩
    · exact ⟨0, 2, 1, by decide, by decide, by decide, h0.trans h2.symm⟩
    · exact ⟨0, 1, 2, by decide, by decide, by decide, h0.trans h1.symm⟩
    · exact ⟨0, 1, 2, by decide, by decide, by decide, h0.trans h1.symm⟩
  rcases hrem_pigeon with ⟨r₁, r₂, r₃, hr12, hr13, hr23, hsig_eq⟩
  have hperm_univ : ({r₁, r₂, r₃} : Finset (Fin 3)) = Finset.univ := by
    have hcard3 : ({r₁, r₂, r₃} : Finset (Fin 3)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hr12, hr13]),
        Finset.card_insert_of_notMem (by simp [hr23]), Finset.card_singleton]
    exact Finset.eq_univ_of_card _ (by simpa using hcard3)
  let Mset := (Fintype.piFinset fun _ : Fin 3 => A).filter IsAffineMahlerPermTriple
  let B := (Mset ×ˢ A).sigma fun ma =>
    let T0 := ∑ r : Fin 3, sigma6 (f3 r) * P.eval (ma.1 r : ℤ)
    let T_all := -(T0 + sigma6 (g3 r₃) * P.eval (ma.2 : ℤ))
    let s_target := if sigma6 (g3 r₁) = 1 then T_all else -T_all
    (A ×ˢ A).filter (fun p : ℕ × ℕ => P.eval (p.1 : ℤ) + P.eval (p.2 : ℤ) = s_target)
  have hmaps : ∀ z ∈ S_at,
      (⟨(fun r : Fin 3 => tripleAt z 0 (f3 r), tripleAt z 0 (g3 r₃)),
        (tripleAt z 0 (g3 r₁), tripleAt z 0 (g3 r₂))⟩ :
        Σ _ : (Fin 3 → ℕ) × ℕ, ℕ × ℕ) ∈ B := by
    intro z hz
    have hzT := (Finset.mem_filter.mp hz).1
    have hz1 := (Finset.mem_product.mp hzT).1
    have hz2 := (Finset.mem_product.mp hzT).2
    have hzw := (Finset.mem_filter.mp hz).2.1
    have hzm := (Finset.mem_filter.mp hz).2.2
    have hmemA : ∀ i : Fin 6, tripleAt z 0 i ∈ A := by
      intro i
      dsimp [tripleAt]
      split_ifs with hi
      · exact (Fintype.mem_piFinset.mp hz1) ⟨i.val, hi⟩
      · exact (Fintype.mem_piFinset.mp hz2) ⟨i.val - 3, by omega⟩
    have hm_mem : (fun r : Fin 3 => tripleAt z 0 (f3 r)) ∈ Mset := by
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun r => hmemA (f3 r), ?_⟩
      have hfun : (fun r : Fin 3 => tripleAt z 0 (f3 r)) =
          (fun r : Fin 3 => match r with
            | 0 => tripleAt z 0 t.1
            | 1 => tripleAt z 0 t.2.1
            | 2 => tripleAt z 0 t.2.2) := by
        funext r; fin_cases r <;> rfl
      rwa [hfun]
    have hsum_zero : (∑ i : Fin 6, sigma6 i * P.eval (tripleAt z 0 i : ℤ)) = 0 := by
      rw [hsum6 z, hzw, sub_self]
    have hsplit : (∑ i : Fin 6, sigma6 i * P.eval (tripleAt z 0 i : ℤ)) =
        (∑ r : Fin 3, sigma6 (f3 r) * P.eval (tripleAt z 0 (f3 r) : ℤ)) +
        (∑ r : Fin 3, sigma6 (g3 r) * P.eval (tripleAt z 0 (g3 r) : ℤ)) := by
      have hunion_symm : Finset.image f3 Finset.univ ∪ rem = Finset.univ := by
        rw [Finset.union_comm]; exact hunion_rem
      rw [← hunion_symm, Finset.sum_union hdisj_rem.symm, Finset.sum_image (fun x _ y _ h => hf3_inj h)]
      congr 1
      rw [← himg_g, Finset.sum_image (fun x _ y _ h => hg3_inj h)]
    have hrem_sum : (∑ r : Fin 3, sigma6 (g3 r) * P.eval (tripleAt z 0 (g3 r) : ℤ)) =
        sigma6 (g3 r₁) * P.eval (tripleAt z 0 (g3 r₁) : ℤ) +
        sigma6 (g3 r₂) * P.eval (tripleAt z 0 (g3 r₂) : ℤ) +
        sigma6 (g3 r₃) * P.eval (tripleAt z 0 (g3 r₃) : ℤ) := by
      rw [← hperm_univ, Finset.sum_insert (by simp [hr12, hr13]),
        Finset.sum_insert (by simp [hr23]), Finset.sum_singleton]
      ring
    rw [hsplit, hrem_sum] at hsum_zero
    refine Finset.mem_sigma.mpr ⟨Finset.mem_product.mpr ⟨hm_mem, hmemA (g3 r₃)⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hmemA (g3 r₁), hmemA (g3 r₂)⟩, ?_⟩⟩
    dsimp only
    have hsig_pm : sigma6 (g3 r₁) = 1 ∨ sigma6 (g3 r₁) = -1 := by
      dsimp [sigma6]; split_ifs <;> simp
    rcases hsig_pm with hpos | hneg
    · have hs2 : sigma6 (g3 r₂) = 1 := hsig_eq.symm.trans hpos
      rw [hpos, hs2] at hsum_zero
      split_ifs
      linarith
    · have hs2 : sigma6 (g3 r₂) = -1 := hsig_eq.symm.trans hneg
      rw [hneg, hs2] at hsum_zero
      split_ifs <;> linarith
  have hinj : Set.InjOn (fun z : (Fin 3 → ℕ) × (Fin 3 → ℕ) =>
      (⟨(fun r : Fin 3 => tripleAt z 0 (f3 r), tripleAt z 0 (g3 r₃)),
        (tripleAt z 0 (g3 r₁), tripleAt z 0 (g3 r₂))⟩ :
        Σ _ : (Fin 3 → ℕ) × ℕ, ℕ × ℕ)) (↑S_at : Set ((Fin 3 → ℕ) × (Fin 3 → ℕ))) := by
    intro z₁ _ z₂ _ hEq
    have hfst : (fun r : Fin 3 => tripleAt z₁ 0 (f3 r), tripleAt z₁ 0 (g3 r₃)) =
        (fun r : Fin 3 => tripleAt z₂ 0 (f3 r), tripleAt z₂ 0 (g3 r₃)) := congrArg Sigma.fst hEq
    have hsnd : (tripleAt z₁ 0 (g3 r₁), tripleAt z₁ 0 (g3 r₂)) =
        (tripleAt z₂ 0 (g3 r₁), tripleAt z₂ 0 (g3 r₂)) := eq_of_heq (Sigma.ext_iff.mp hEq).2
    have h_all : ∀ i : Fin 6, tripleAt z₁ 0 i = tripleAt z₂ 0 i := by
      intro i
      by_cases h1 : i = t.1
      · rw [h1]; exact congrFun (congrArg Prod.fst hfst) 0
      · by_cases h2 : i = t.2.1
        · rw [h2]; exact congrFun (congrArg Prod.fst hfst) 1
        · by_cases h3 : i = t.2.2
          · rw [h3]; exact congrFun (congrArg Prod.fst hfst) 2
          · have hi_rem : i ∈ rem := Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1, h2, h3⟩
            have hi_img : i ∈ Finset.image g3 Finset.univ := himg_g ▸ hi_rem
            rcases Finset.mem_image.mp hi_img with ⟨r, _, rfl⟩
            have hr_cases : r = r₁ ∨ r = r₂ ∨ r = r₃ := by
              have hmem : r ∈ ({r₁, r₂, r₃} : Finset (Fin 3)) := by
                rw [hperm_univ]; exact Finset.mem_univ r
              simpa [Finset.mem_insert, Finset.mem_singleton] using hmem
            rcases hr_cases with rfl | rfl | rfl
            · exact congrArg Prod.fst hsnd
            · exact congrArg Prod.snd hsnd
            · exact congrArg Prod.snd hfst
    have hz1 : z₁.1 = z₂.1 := by
      funext j
      have := h_all ⟨j.val, by omega⟩
      simpa [tripleAt, j.isLt] using this
    have hz2 : z₁.2 = z₂.2 := by
      funext j
      have := h_all ⟨j.val + 3, by omega⟩
      simpa [tripleAt] using this
    exact Prod.ext hz1 hz2
  have hle_B : S_at.card ≤ B.card := Finset.card_le_card_of_injOn _ hmaps hinj
  have hB_card : B.card ≤ 18 * D ^ 2 * A.card ^ 2 * (C0 * D * A.card) := by
    dsimp [B]
    rw [Finset.card_sigma]
    have hsum : ∑ ma ∈ Mset ×ˢ A,
        ((A ×ˢ A).filter (fun p : ℕ × ℕ => P.eval (p.1 : ℤ) + P.eval (p.2 : ℤ) =
          if sigma6 (g3 r₁) = 1 then
            -(∑ r : Fin 3, sigma6 (f3 r) * P.eval (ma.1 r : ℤ) +
              sigma6 (g3 r₃) * P.eval (ma.2 : ℤ))
          else
            -( -(∑ r : Fin 3, sigma6 (f3 r) * P.eval (ma.1 r : ℤ) +
              sigma6 (g3 r₃) * P.eval (ma.2 : ℤ))))).card ≤
        ∑ _ma ∈ Mset ×ˢ A, C0 * D := Finset.sum_le_sum (fun ma _ => hpair _)
    calc
      _ ≤ ∑ _ma ∈ Mset ×ˢ A, C0 * D := hsum
      _ = (Mset ×ˢ A).card * (C0 * D) := by simp [sum_const]
      _ = Mset.card * A.card * (C0 * D) := by rw [Finset.card_product]
      _ ≤ (18 * D ^ 2 * A.card ^ 2) * A.card * (C0 * D) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hmah)
      _ = 18 * D ^ 2 * A.card ^ 2 * (C0 * D * A.card) := by ring
  exact hle_B.trans hB_card

theorem mahler_affine_sixth_energy_bound :
    ∀ P : Polynomial ℤ, P.natDegree = 3 → ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Finset.Icc 1 M,
        let w : (Fin 3 → ℕ) → ℤ := fun t => ∑ j : Fin 3, P.eval (t j : ℤ)
        let T := Fintype.piFinset fun _ : Fin 3 => A
        let tripleAt : ((Fin 3 → ℕ) × (Fin 3 → ℕ)) → Fin 3 → Fin 6 → ℕ := fun z _ =>
          fun i => if h : i.val < 3 then z.1 ⟨i.val, h⟩ else z.2 ⟨i.val - 3, by omega⟩
        ((T.product T).filter (fun z : (Fin 3 → ℕ) × (Fin 3 → ℕ) =>
          w z.1 = w z.2 ∧
          ∃ i₁ i₂ i₃ : Fin 6, i₁ < i₂ ∧ i₂ < i₃ ∧
            IsAffineMahlerPermTriple (fun r : Fin 3 =>
              match r with
              | 0 => tripleAt z 0 i₁
              | 1 => tripleAt z 0 i₂
              | 2 => tripleAt z 0 i₃))).card ≤ C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 := by
  intro P hdeg ε hε
  obtain ⟨Cdiv, hCdiv_pos, hdiv⟩ := divisor_bound (show 0 < ε / 10 by linarith)
  let a := P.coeff 3
  let b := P.coeff 2
  let c := P.coeff 1
  let e := P.coeff 0
  let C0 : ℕ := 4 + (2 * b.natAbs + 1) +
    (4 * (9 * a.natAbs * c.natAbs + 3 * b.natAbs ^ 2) + 3) ^ 2
  let Kp : ℕ := max 24057
    (54 * a.natAbs ^ 2 * (∑ i ∈ range 4, (P.coeff i).natAbs) +
      2 * (27 * a.natAbs ^ 2 * e.natAbs + 9 * a.natAbs * b.natAbs * c.natAbs + 2 * b.natAbs ^ 3) + 1)
  have hKp_pos : 1 ≤ Kp := by
    dsimp [Kp]
    exact le_trans (by decide : 1 ≤ 24057) (le_max_left _ _)
  let C_eps : ℝ := Cdiv * (Kp : ℝ) ^ (3 * (ε / 10))
  have hC_eps_pos : 0 < C_eps := by positivity
  let C_tot : ℝ := 360 * (C0 : ℝ) * C_eps ^ 3 + 1
  refine ⟨C_tot, by positivity, fun M hM A hA => ?_⟩
  have hM1 : 1 ≤ M := by omega
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
  let D_top : ℝ := C_eps * (M : ℝ) ^ (3 * (ε / 10))
  have hD_bound : ∀ j : ℕ, 1 ≤ j → j ≤ Kp * M ^ 3 → (j.divisors.card : ℝ) ≤ D_top := by
    intro j hj1 hjM
    have hj_pos : 0 < j := hj1
    have hjR : (j : ℝ) ≤ (Kp : ℝ) * (M : ℝ) ^ 3 := by exact_mod_cast hjM
    have h1 := hdiv j hj_pos
    have hexp : (j : ℝ) ^ (ε / 10) ≤ ((Kp : ℝ) * (M : ℝ) ^ 3) ^ (ε / 10) :=
      Real.rpow_le_rpow (by positivity) hjR (by positivity)
    have hpow_mul : ((Kp : ℝ) * (M : ℝ) ^ 3) ^ (ε / 10) =
        (Kp : ℝ) ^ (ε / 10) * (M : ℝ) ^ (3 * (ε / 10)) := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (M : ℝ) 3,
        ← Real.rpow_mul (by positivity)]
      ring_nf
    have hKp_le : (Kp : ℝ) ^ (ε / 10) ≤ (Kp : ℝ) ^ (3 * (ε / 10)) := by
      apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hKp_pos)
      linarith
    calc
      (j.divisors.card : ℝ) ≤ Cdiv * (j : ℝ) ^ (ε / 10) := h1
      _ ≤ Cdiv * ((Kp : ℝ) ^ (ε / 10) * (M : ℝ) ^ (3 * (ε / 10))) :=
          mul_le_mul_of_nonneg_left (hexp.trans_eq hpow_mul) hCdiv_pos.le
      _ ≤ Cdiv * ((Kp : ℝ) ^ (3 * (ε / 10)) * (M : ℝ) ^ (3 * (ε / 10))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hKp_le (by positivity)) hCdiv_pos.le
      _ = D_top := by dsimp [D_top, C_eps]; ring
  let D : ℕ := Nat.floor D_top
  have hD_top_ge1 : 1 ≤ D_top := by
    have h1M3 : 1 ≤ Kp * M ^ 3 := Nat.mul_pos hKp_pos (Nat.pow_pos hM1)
    have h1 := hD_bound 1 (le_refl 1) h1M3
    simp only [Nat.divisors_one, Finset.card_singleton, Nat.cast_one] at h1
    exact h1
  have hD_ge1 : 1 ≤ D := Nat.le_floor hD_top_ge1
  have hD1 : ∀ j : ℕ, 1 ≤ j → j ≤ 24057 * M → j.divisors.card ≤ D := by
    intro j hj1 hjM
    have h24 : 24057 ≤ Kp := le_max_left _ _
    have hM_le : M ≤ M ^ 3 := by
      calc M = M * 1 := by ring
      _ ≤ M * M ^ 2 := Nat.mul_le_mul_left M (Nat.pow_pos hM1)
      _ = M ^ 3 := by ring
    have hjM3 : j ≤ Kp * M ^ 3 := hjM.trans (Nat.mul_le_mul h24 hM_le)
    exact Nat.le_floor (hD_bound j hj1 hjM3)
  have hD2 : ∀ j : ℕ, 1 ≤ j →
      j ≤ (54 * a.natAbs ^ 2 * (∑ i ∈ range 4, (P.coeff i).natAbs * M ^ 3) +
        2 * (27 * a.natAbs ^ 2 * e.natAbs + 9 * a.natAbs * b.natAbs * c.natAbs + 2 * b.natAbs ^ 3) + 1) →
      j.divisors.card ≤ D := by
    intro j hj1 hjM
    have hsum_eq : (∑ i ∈ range 4, (P.coeff i).natAbs * M ^ 3) =
        (∑ i ∈ range 4, (P.coeff i).natAbs) * M ^ 3 := by
      rw [← Finset.sum_mul]
    have hM3_ge1 : 1 ≤ M ^ 3 := Nat.pow_pos hM1
    have h2 : (54 * a.natAbs ^ 2 * (∑ i ∈ range 4, (P.coeff i).natAbs) +
      2 * (27 * a.natAbs ^ 2 * e.natAbs + 9 * a.natAbs * b.natAbs * c.natAbs + 2 * b.natAbs ^ 3) + 1) ≤ Kp :=
      le_max_right _ _
    have hKp_bound : 54 * a.natAbs ^ 2 * (∑ i ∈ range 4, (P.coeff i).natAbs * M ^ 3) +
        2 * (27 * a.natAbs ^ 2 * e.natAbs + 9 * a.natAbs * b.natAbs * c.natAbs + 2 * b.natAbs ^ 3) + 1 ≤
        Kp * M ^ 3 := by
      rw [hsum_eq]
      have hrem_le : 2 * (27 * a.natAbs ^ 2 * e.natAbs + 9 * a.natAbs * b.natAbs * c.natAbs + 2 * b.natAbs ^ 3) + 1 ≤
          (2 * (27 * a.natAbs ^ 2 * e.natAbs + 9 * a.natAbs * b.natAbs * c.natAbs + 2 * b.natAbs ^ 3) + 1) * M ^ 3 :=
        Nat.le_mul_of_pos_right _ hM3_ge1
      have hmul_Kp := Nat.mul_le_mul_right (M ^ 3) h2
      nlinarith
    exact Nat.le_floor (hD_bound j hj1 (hjM.trans hKp_bound))
  let w : (Fin 3 → ℕ) → ℤ := fun t => ∑ j : Fin 3, P.eval (t j : ℤ)
  let T := Fintype.piFinset fun _ : Fin 3 => A
  let tripleAt : ((Fin 3 → ℕ) × (Fin 3 → ℕ)) → Fin 3 → Fin 6 → ℕ := fun z _ =>
    fun i => if h : i.val < 3 then z.1 ⟨i.val, h⟩ else z.2 ⟨i.val - 3, by omega⟩
  let S := (T.product T).filter (fun z : (Fin 3 → ℕ) × (Fin 3 → ℕ) =>
    w z.1 = w z.2 ∧
    ∃ i₁ i₂ i₃ : Fin 6, i₁ < i₂ ∧ i₂ < i₃ ∧
      IsAffineMahlerPermTriple (fun r : Fin 3 =>
        match r with
        | 0 => tripleAt z 0 i₁
        | 1 => tripleAt z 0 i₂
        | 2 => tripleAt z 0 i₃))
  let idxTriples : Finset (Fin 6 × Fin 6 × Fin 6) :=
    (Finset.univ : Finset (Fin 6 × Fin 6 × Fin 6)).filter (fun t => t.1 < t.2.1 ∧ t.2.1 < t.2.2)
  have hidx_card : idxTriples.card = 20 := by decide
  let S_at (t : Fin 6 × Fin 6 × Fin 6) : Finset ((Fin 3 → ℕ) × (Fin 3 → ℕ)) :=
    (T.product T).filter (fun z : (Fin 3 → ℕ) × (Fin 3 → ℕ) =>
      w z.1 = w z.2 ∧
      IsAffineMahlerPermTriple (fun r : Fin 3 =>
        match r with
        | 0 => tripleAt z 0 t.1
        | 1 => tripleAt z 0 t.2.1
        | 2 => tripleAt z 0 t.2.2))
  have hS_sub : S ⊆ idxTriples.biUnion S_at := by
    intro z hz
    rcases (Finset.mem_filter.mp hz).2 with ⟨hw, i₁, i₂, i₃, h12, h23, hmah⟩
    exact Finset.mem_biUnion.mpr ⟨(i₁, i₂, i₃),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h12, h23⟩,
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1, hw, hmah⟩⟩
  have hSat_card : ∀ t ∈ idxTriples, (S_at t).card ≤ 18 * D ^ 2 * A.card ^ 2 * (C0 * D * A.card) := by
    intro t ht
    exact mahler_affine_S_at_card_le P A C0 D
      (fun s => cubic_pair_sum_fiber_bound P hdeg M hM1 A hA s D hD2 hD_ge1)
      (mahler_affine_perm_mass_bound M hM1 A hA D hD1 hD_ge1)
      t (Finset.mem_filter.mp ht).2
  have hS_nat : S.card ≤ 360 * C0 * D ^ 3 * A.card ^ 3 := by
    calc
      S.card ≤ (idxTriples.biUnion S_at).card := Finset.card_le_card hS_sub
      _ ≤ ∑ t ∈ idxTriples, (S_at t).card := Finset.card_biUnion_le
      _ ≤ ∑ _t ∈ idxTriples, 18 * D ^ 2 * A.card ^ 2 * (C0 * D * A.card) := Finset.sum_le_sum hSat_card
      _ = idxTriples.card * (18 * D ^ 2 * A.card ^ 2 * (C0 * D * A.card)) := by simp [sum_const]
      _ = 360 * C0 * D ^ 3 * A.card ^ 3 := by rw [hidx_card]; ring
  have hS_real : (S.card : ℝ) ≤ 360 * (C0 : ℝ) * (D : ℝ) ^ 3 * (A.card : ℝ) ^ 3 := by
    exact_mod_cast hS_nat
  have hD_le_top : (D : ℝ) ≤ D_top := Nat.floor_le (le_trans zero_le_one hD_top_ge1)
  have hD3 : (D : ℝ) ^ 3 ≤ D_top ^ 3 := pow_le_pow_left₀ (by positivity) hD_le_top 3
  have hD_top3 : D_top ^ 3 = C_eps ^ 3 * (M : ℝ) ^ (9 * (ε / 10)) := by
    dsimp [D_top]
    rw [mul_pow, ← Real.rpow_natCast ((M : ℝ) ^ (3 * (ε / 10))) 3,
      ← Real.rpow_mul hMpos.le]
    ring_nf
  have hM1R : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
  have hM_exp : (M : ℝ) ^ (9 * (ε / 10)) ≤ (M : ℝ) ^ ε := by
    apply Real.rpow_le_rpow_of_exponent_le hM1R
    linarith
  calc
    (S.card : ℝ) ≤ 360 * (C0 : ℝ) * (D : ℝ) ^ 3 * (A.card : ℝ) ^ 3 := hS_real
    _ ≤ 360 * (C0 : ℝ) * (C_eps ^ 3 * (M : ℝ) ^ (9 * (ε / 10))) * (A.card : ℝ) ^ 3 := by
        gcongr
        exact hD3.trans_eq hD_top3
    _ ≤ 360 * (C0 : ℝ) * (C_eps ^ 3 * (M : ℝ) ^ ε) * (A.card : ℝ) ^ 3 := by
        gcongr
    _ = (360 * (C0 : ℝ) * C_eps ^ 3) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 := by ring
    _ ≤ C_tot * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 := by
        have hC_le : 360 * (C0 : ℝ) * C_eps ^ 3 ≤ C_tot := by dsimp [C_tot]; linarith
        gcongr

end MahlerAffineMass
