module

public import B0072.FactorDegree

@[expose] public section

noncomputable section

namespace B0159

open Complex B0072

theorem exists_nat_of_trivial_zeros {lam : ℝ} (hlam : 0 < lam) {b : ArithmeticFunction ℂ}
    {G : GammaFactor} {m' : ℕ} {h : ℂ → ℂ} (hb : HasFunctionalEquation b G m' h)
    (hz : ∀ s : ℂ, s.re < 0 → h s = 0 → ∃ n : ℕ, s = ((-((n : ℝ) / lam)) : ℝ)) (j : Fin G.r) :
    ∃ k : ℕ, 0 < k ∧ G.lambda j = lam / k := by
  have hB := (hasFunctionalEquation_iff b G m' h).mp hb
  have hl := G.lambda_pos j
  set s : ℕ → ℂ := fun ν => -(G.mu j + ν) / G.lambda j
  have hre (ν : ℕ) (hν : 0 < ν) : (s ν).re < 0 := by
    simp only [s, div_ofReal_re, neg_re, add_re, natCast_re]
    have := G.mu_re_nonneg j
    exact div_neg_of_neg_of_pos (by have : (0 : ℝ) < ν := Nat.cast_pos.mpr hν; linarith) hl
  have hk (ν : ℕ) : G.toArchimedean.weight j * s ν + G.toArchimedean.shift j = -ν := by
    change (G.lambda j : ℂ) * (-(G.mu j + ν) / G.lambda j) + G.mu j = -ν
    have : (G.lambda j : ℂ) ≠ 0 := ofReal_ne_zero.mpr hl.ne'
    field_simp
    ring
  have hzero (ν : ℕ) (hν : 0 < ν) : ∃ n : ℕ, s ν = ((-((n : ℝ) / lam)) : ℝ) :=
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
  have hq : 1 / G.lambda j = ((n₂ : ℝ) - n₁) / lam := by rw [← hd']; ring
  have hpos : 0 < ((n₂ : ℝ) - n₁) / lam := hq ▸ one_div_pos.mpr hl
  have hlt : n₁ < n₂ := by
    have : (0 : ℝ) < (n₂ : ℝ) - n₁ := by
      by_contra hle
      push Not at hle
      have : ((n₂ : ℝ) - n₁) / lam ≤ 0 := div_nonpos_of_nonpos_of_nonneg hle hlam.le
      linarith
    exact_mod_cast (by linarith : (n₁ : ℝ) < n₂)
  refine ⟨n₂ - n₁, Nat.sub_pos_of_lt hlt, ?_⟩
  rw [Nat.cast_sub hlt.le]
  have hne : ((n₂ : ℝ) - n₁) ≠ 0 := by
    have : (n₁ : ℝ) < n₂ := by exact_mod_cast hlt
    linarith
  rw [← one_div_one_div (G.lambda j), hq]
  field_simp

theorem two_lt_degree_of_factor {lam : ℝ} (hlam : 0 < lam) (hirr : Irrational lam)
    (F b c : ArithmeticFunction ℂ) (m : ℕ) (g : ℂ → ℂ) (hg : Differentiable ℂ g)
    (hgs : ∀ s : ℂ, 1 < s.re → LSeriesHasSum (fun n => F n) s (g s / (s - 1) ^ m))
    (hzF : ∀ s : ℂ, s.re < 0 → g s = 0 → ∃ n : ℕ, s = ((-((n : ℝ) / lam)) : ℝ))
    (hb : SelbergClass b) (hc : SelbergClass c) (hbc : F = b * c) (hb1 : b ≠ 1)
    (G : GammaFactor) (m' : ℕ) (h : ℂ → ℂ) (hFE : HasFunctionalEquation b G m' h) :
    2 < G.degree := by
  have hz : ∀ s : ℂ, s.re < 0 → h s = 0 → ∃ n : ℕ, s = ((-((n : ℝ) / lam)) : ℝ) := by
    intro s hs hh
    exact hzF s hs (eq_zero_of_factor_eq_zero hg hgs hc hbc hFE
      (ne_one_of_re_ne (hs.trans one_pos).ne) hh)
  choose k hk hlk using exists_nat_of_trivial_zeros hlam hFE hz
  have hB := (hasFunctionalEquation_iff b G m' h).mp hFE
  have hge : 1 ≤ G.degree := degree_eq hb hFE ▸ Selberg.degree_gap b hb.member hb1
  have hsum : G.degree = lam * ((∑ j, (2 / (k j : ℚ)) : ℚ) : ℝ) := by
    unfold GammaFactor.degree
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hkj : (k j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hk j).ne'
    rw [hlk j]
    field_simp
  have hq : (∑ j, (2 / (k j : ℚ)) : ℚ) ≠ 0 := by
    intro h0
    rw [h0, Rat.cast_zero, mul_zero] at hsum
    linarith
  have hirr' : Irrational G.degree := hsum ▸ hirr.mul_ratCast hq
  have hgap := Selberg.GapTwo.gap_two hB hb.1
  rw [GammaFactor.degree_toArchimedean] at hgap
  rcases lt_trichotomy G.degree 2 with hlt | heq | hgt
  · rcases hge.lt_or_eq with h1 | h1
    · exact absurd ⟨h1, hlt⟩ hgap
    · exact absurd h1.symm (by exact_mod_cast hirr'.ne_nat 1)
  · exact absurd heq (by exact_mod_cast hirr'.ne_nat 2)
  · exact hgt

end B0159
