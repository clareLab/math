module

public import B0072.Basic
public import SelbergOrthogonality.DegreeGapTwo
public import SelbergOrthogonality.Factorization.Surgery
public import Mathlib.NumberTheory.Real.Irrational

@[expose] public section

noncomputable section

namespace B0072

open Complex

theorem eq_zero_of_factor_eq_zero {F b c : ArithmeticFunction ℂ} {m : ℕ} {g : ℂ → ℂ}
    (hg : Differentiable ℂ g)
    (hgs : ∀ s : ℂ, 1 < s.re → LSeriesHasSum (fun n => F n) s (g s / (s - 1) ^ m))
    (hc : SelbergClass c) (hbc : F = b * c) {G : GammaFactor} {m' : ℕ} {h : ℂ → ℂ}
    (hb : HasFunctionalEquation b G m' h) {s : ℂ} (hs : s ≠ 1) (hh : h s = 0) : g s = 0 := by
  obtain ⟨-, -, -, Gc, mc, hc', hFc⟩ := hc
  have hB := (hasFunctionalEquation_iff b G m' h).mp hb
  have hC := (hasFunctionalEquation_iff c Gc mc hc').mp hFc
  have hP := hB.mul hC
  subst hbc
  have he := eq_mul_pow_of_lSeriesHasSum (a := b * c) hg hP.entire hgs hP.series
  have hs' := congrFun he s
  simp only [hh, zero_mul] at hs'
  exact (mul_eq_zero.mp hs').resolve_right (pow_ne_zero _ (sub_ne_zero.mpr hs))

theorem exists_nat_inv_of_trivial_zeros {b : ArithmeticFunction ℂ} {G : GammaFactor} {m' : ℕ}
    {h : ℂ → ℂ} (hb : HasFunctionalEquation b G m' h)
    (hz : ∀ s : ℂ, s.re < 0 → h s = 0 → ∃ n : ℕ, s = ((-(n * √2) : ℝ) : ℂ)) (j : Fin G.r) :
    ∃ k : ℕ, 0 < k ∧ G.lambda j = 1 / (k * √2) := by
  have hB := (hasFunctionalEquation_iff b G m' h).mp hb
  have hl := G.lambda_pos j
  have hμ := G.mu_re_nonneg j
  set s : ℕ → ℂ := fun ν => -(G.mu j + ν) / G.lambda j
  have hre (ν : ℕ) (hν : 0 < ν) : (s ν).re < 0 := by
    simp only [s, div_ofReal_re, neg_re, add_re, natCast_re]
    exact div_neg_of_neg_of_pos (by have : (0 : ℝ) < ν := Nat.cast_pos.mpr hν; linarith) hl
  have hk (ν : ℕ) : G.toArchimedean.weight j * s ν + G.toArchimedean.shift j = -ν := by
    change (G.lambda j : ℂ) * (-(G.mu j + ν) / G.lambda j) + G.mu j = -ν
    have : (G.lambda j : ℂ) ≠ 0 := ofReal_ne_zero.mpr hl.ne'
    field_simp
    ring
  have hzero (ν : ℕ) (hν : 0 < ν) : ∃ n : ℕ, s ν = ((-(n * √2) : ℝ) : ℂ) :=
    hz _ (hre ν hν) (hB.zero_of_pole j (hre ν hν) ν (hk ν))
  obtain ⟨n₁, h₁⟩ := hzero 1 one_pos
  obtain ⟨n₂, h₂⟩ := hzero 2 two_pos
  have hd : s 1 - s 2 = ((1 / G.lambda j : ℝ) : ℂ) := by
    have : (G.lambda j : ℂ) ≠ 0 := ofReal_ne_zero.mpr hl.ne'
    simp only [s]
    push_cast
    field_simp
    ring
  rw [h₁, h₂, ← ofReal_sub] at hd
  have hd' := ofReal_injective hd
  have hlt : n₁ < n₂ := by
    by_contra hle
    push Not at hle
    have h2 : (n₂ : ℝ) ≤ n₁ := Nat.cast_le.mpr hle
    have : -(↑n₁ * √2) - -(↑n₂ * √2) ≤ 0 := by nlinarith [Real.sqrt_nonneg 2]
    have : 0 < 1 / G.lambda j := one_div_pos.mpr hl
    linarith
  refine ⟨n₂ - n₁, Nat.sub_pos_of_lt hlt, ?_⟩
  rw [Nat.cast_sub hlt.le]
  have hq : (1 / G.lambda j) = ((n₂ : ℝ) - n₁) * √2 := by rw [← hd']; ring
  rw [← hq, one_div_one_div]

theorem degree_eq {a : ArithmeticFunction ℂ} {G : GammaFactor} {m : ℕ} {g : ℂ → ℂ}
    (ha : SelbergClass a) (h : HasFunctionalEquation a G m g) : Selberg.degree a = G.degree :=
  (((hasFunctionalEquation_iff a G m g).mp h).hasDegree ha.1).eq

theorem two_lt_degree_of_factor (F b c : ArithmeticFunction ℂ) (m : ℕ) (g : ℂ → ℂ)
    (hg : Differentiable ℂ g)
    (hgs : ∀ s : ℂ, 1 < s.re → LSeriesHasSum (fun n => F n) s (g s / (s - 1) ^ m))
    (hzF : ∀ s : ℂ, s.re < 0 → g s = 0 → ∃ n : ℕ, s = ((-(n * √2) : ℝ) : ℂ))
    (hb : SelbergClass b) (hc : SelbergClass c) (hbc : F = b * c) (hb1 : b ≠ 1)
    (G : GammaFactor) (m' : ℕ) (h : ℂ → ℂ) (hFE : HasFunctionalEquation b G m' h) :
    2 < G.degree := by
  have hz : ∀ s : ℂ, s.re < 0 → h s = 0 → ∃ n : ℕ, s = ((-(n * √2) : ℝ) : ℂ) := by
    intro s hs hh
    exact hzF s hs (eq_zero_of_factor_eq_zero hg hgs hc hbc hFE
      (ne_one_of_re_ne (hs.trans one_pos).ne) hh)
  choose k hk hlk using exists_nat_inv_of_trivial_zeros hFE hz
  have hB := (hasFunctionalEquation_iff b G m' h).mp hFE
  have hge : 1 ≤ G.degree := degree_eq hb hFE ▸ Selberg.degree_gap b hb.member hb1
  have hsum : G.degree = √2 * ((∑ j, (1 / (k j : ℚ)) : ℚ) : ℝ) := by
    unfold GammaFactor.degree
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hs : √2 ≠ 0 := by positivity
    have hkj : (k j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hk j).ne'
    rw [hlk j]
    calc 2 * (1 / (k j * √2)) = (√2 * √2) * (1 / (k j * √2)) := by
          rw [Real.mul_self_sqrt zero_le_two]
      _ = √2 * (1 / k j) := by field_simp
  have hq : (∑ j, (1 / (k j : ℚ)) : ℚ) ≠ 0 := by
    intro h0
    rw [h0, Rat.cast_zero, mul_zero] at hsum
    linarith
  have hirr : Irrational G.degree := hsum ▸ irrational_sqrt_two.mul_ratCast hq
  have hgap := Selberg.GapTwo.gap_two hB hb.1
  rw [GammaFactor.degree_toArchimedean] at hgap
  rcases lt_trichotomy G.degree 2 with hlt | heq | hgt
  · rcases hge.lt_or_eq with h1 | h1
    · exact absurd ⟨h1, hlt⟩ hgap
    · exact absurd h1.symm (by exact_mod_cast hirr.ne_nat 1)
  · exact absurd heq (by exact_mod_cast hirr.ne_nat 2)
  · exact hgt

end B0072
