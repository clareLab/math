module

public import B0161.Gowers.EveryGap
public import B0105.Main
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace B0161

open B0055 B0055.Statements
open B0057 hiding toCircle toCircle_add toCircle_zero toCircleHom toCircleHom_apply
  mixedDiff_comp_add mixedDiff_comp_hom mixedDiff_single cubeDiff_eq_mixedDiff
open Finset Function
open scoped BigOperators ComplexConjugate

noncomputable section

theorem polynomialPhaseInverseUniform : Statements.PolynomialPhaseInverseUniform := by
  intro d
  obtain ⟨C₀, hC₀⟩ := B0105.polynomialPhaseInverse d
  refine ⟨2 ^ (2 * d ^ 2 + d) + C₀ + C₀ * d * 2 ^ ((d + 1) * C₀) + 1, ?_⟩
  intro p _ s n P δ hP hδ hδN
  set C := 2 ^ (2 * d ^ 2 + d) + C₀ + C₀ * d * 2 ^ ((d + 1) * C₀) + 1 with hC
  set N := gowersNorm (s + 1) (fun y => (AddCircle.toCircle (P y) : ℂ)) with hNdef
  set L := Real.log δ⁻¹ with hL
  have hN1 : N ≤ 1 := gowersNorm_toCircle_le_one _ P
  have hδ1 : δ ≤ 1 := hδN.trans hN1
  have hL0 : 0 ≤ L := Real.log_nonneg ((one_le_inv₀ hδ).2 hδ1)
  have h1L : 1 ≤ 1 + L := by linarith
  have hδexp : δ = Real.exp (-L) := by rw [hL, Real.log_inv, neg_neg, Real.exp_log hδ]
  have hL1 : (0 : ℝ) ≤ 1 + L := by linarith
  have hCpos : (0 : ℝ) ≤ C * (1 + L) ^ C := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hL1 _)
  rcases le_or_gt d s with hsd | hsd
  · refine ⟨P, hP.mono hsd, ?_⟩
    simp only [sub_self, AddCircle.toCircle_zero, Circle.coe_one, Fintype.expect_const,
      norm_one]
    calc Real.exp (-((C : ℝ) * (1 + L) ^ C)) ≤ Real.exp 0 := Real.exp_le_exp.2 (by linarith)
      _ = 1 := Real.exp_zero
  rcases lt_or_ge d p with hdp | hpd
  · obtain ⟨⟨Q, hQ, hQN⟩, -⟩ := polynomialPhaseInversePower d p s n P hdp hP
    refine ⟨Q, hQ, le_trans ?_ hQN⟩
    have hEC0 : 2 ^ (2 * d ^ 2 + d) ≤ C := by omega
    have hEC : ((2 ^ (2 * d ^ 2 + d) : ℕ) : ℝ) ≤ C := by exact_mod_cast hEC0
    have hC0 : C ≠ 0 := by
      rw [hC]
      exact Nat.add_one_ne_zero _
    have hLC : L ≤ (1 + L) ^ C := le_trans (by linarith) (le_self_pow₀ h1L hC0)
    calc Real.exp (-((C : ℝ) * (1 + L) ^ C)) ≤
          Real.exp (-(((2 ^ (2 * d ^ 2 + d) : ℕ) : ℝ) * L)) :=
          Real.exp_le_exp.2 (neg_le_neg (mul_le_mul hEC hLC hL0 (by positivity)))
      _ = δ ^ (2 ^ (2 * d ^ 2 + d)) := by rw [hδexp, ← Real.exp_nat_mul, mul_neg]
      _ ≤ N ^ (2 ^ (2 * d ^ 2 + d)) := pow_le_pow_left₀ hδ.le hδN _
  · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
    have hp0 : (0 : ℝ) < p := by linarith
    have hlogp : 1 / 2 < Real.log p := by
      have h1 := Real.log_two_gt_d9
      have h2 := Real.log_le_log (by norm_num) hp2
      linarith
    have hlogp0 : 0 < Real.log p := by linarith
    have hlogpd : Real.log p ≤ d := by
      have h1 := Real.log_le_sub_one_of_pos hp0
      have h2 : (p : ℝ) ≤ d := by exact_mod_cast hpd
      linarith
    set r := ⌈2 ^ (s + 1) * L / Real.log p⌉₊ with hr
    have hrL : 2 ^ (s + 1) * L ≤ r * Real.log p := by
      rw [← div_le_iff₀ hlogp0]
      exact Nat.le_ceil _
    have hr1 : (r : ℝ) < 2 ^ (s + 1) * L / Real.log p + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (mul_nonneg (by positivity) hL0) hlogp0.le)
    have hδpow : δ ^ 2 ^ (s + 1) = Real.exp (-(2 ^ (s + 1) * L)) := by
      rw [hδexp, ← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    have hPr : ((p : ℝ) ^ r)⁻¹ ≤
        ‖gowersAvg (s + 1) (fun x => (AddCircle.toCircle (P x) : ℂ))‖ := by
      rw [← gowersNorm_pow_two_pow, ← hNdef]
      calc ((p : ℝ) ^ r)⁻¹ = Real.exp (-(r * Real.log p)) := by
            rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hp0]
        _ ≤ Real.exp (-(2 ^ (s + 1) * L)) := Real.exp_le_exp.2 (neg_le_neg hrL)
        _ = δ ^ 2 ^ (s + 1) := hδpow.symm
        _ ≤ N ^ 2 ^ (s + 1) := pow_le_pow_left₀ hδ.le hδN _
    obtain ⟨Q, hQ, hQη⟩ := hC₀ p s n r P hP hPr
    refine ⟨Q, hQ, le_trans ?_ hQη⟩
    have ha : 2 ^ (s + 1) * L / Real.log p ≤ 2 ^ (s + 2) * L := by
      rw [div_le_iff₀ hlogp0]
      have h0 : 0 ≤ (2 : ℝ) ^ (s + 1) * L := mul_nonneg (by positivity) hL0
      calc (2 : ℝ) ^ (s + 1) * L ≤ 2 ^ (s + 1) * L * (2 * Real.log p) :=
            le_mul_of_one_le_right h0 (by linarith)
        _ = 2 ^ (s + 2) * L * Real.log p := by ring
    have hb : (2 : ℝ) ^ (s + 2) * L ≤ 2 ^ (d + 1) * L :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) hL0
    have hc : (2 : ℝ) ≤ 2 ^ (d + 1) := by
      calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (d + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hr2 : 1 + (r : ℝ) ≤ 2 ^ (d + 1) * (1 + L) := by
      rw [mul_add, mul_one]
      linarith
    have h3 : (1 + (r : ℝ)) ^ C₀ ≤ 2 ^ ((d + 1) * C₀) * (1 + L) ^ C₀ := by
      calc (1 + (r : ℝ)) ^ C₀ ≤ (2 ^ (d + 1) * (1 + L)) ^ C₀ :=
            pow_le_pow_left₀ (by positivity) hr2 _
        _ = _ := by rw [mul_pow, ← pow_mul]
    have hcoef0 : C₀ * d * 2 ^ ((d + 1) * C₀) ≤ C := by
      rw [hC]
      exact Nat.le_succ_of_le (Nat.le_add_left _ _)
    have hC₀C : C₀ ≤ C := by
      rw [hC]
      exact Nat.le_succ_of_le (le_add_right (Nat.le_add_left _ _))
    have hcoef : ((C₀ * d * 2 ^ ((d + 1) * C₀) : ℕ) : ℝ) ≤ C := by exact_mod_cast hcoef0
    have hbound : (C₀ : ℝ) * (1 + r) ^ C₀ * Real.log p ≤ C * (1 + L) ^ C := by
      calc (C₀ : ℝ) * (1 + r) ^ C₀ * Real.log p ≤
            (C₀ * (2 ^ ((d + 1) * C₀) * (1 + L) ^ C₀)) * d :=
            mul_le_mul (mul_le_mul_of_nonneg_left h3 (by positivity)) hlogpd hlogp0.le
              (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by positivity) (pow_nonneg hL1 _)))
        _ = ((C₀ * d * 2 ^ ((d + 1) * C₀) : ℕ) : ℝ) * (1 + L) ^ C₀ := by push_cast; ring
        _ ≤ (C : ℝ) * (1 + L) ^ C :=
            mul_le_mul hcoef (pow_le_pow_right₀ h1L hC₀C) (pow_nonneg hL1 _) (Nat.cast_nonneg _)
    have hpm : ((p : ℝ) ^ (C₀ * (1 + r) ^ C₀))⁻¹ =
        Real.exp (-(((C₀ * (1 + r) ^ C₀ : ℕ) : ℝ) * Real.log p)) := by
      rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hp0]
    rw [hpm]
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    push_cast
    exact hbound

end

end B0161
