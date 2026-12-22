module

public import B0031.Main
public import B0048.Twirl
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0048

open Matrix B0031.Statements B0048.Statements
open scoped ComplexOrder

variable {n : ℕ}

theorem exp_rate_eq :
    Real.exp (-(n * rate)) = Real.exp (-(n * conditionalRate)) / 2 ^ n := by
  have h : -((n : ℝ) * rate) = -(n * conditionalRate) - n * Real.log 2 := by
    unfold rate conditionalRate
    ring
  rw [h, Real.exp_sub, Real.exp_nat_mul, Real.exp_log two_pos]

theorem marginal_twirl_le {e : Pair → Pair → Word} {σ : Matrix (Fin n → Word) (Fin n → Word) ℂ}
    (he : ∀ s t : Fin n → Fin 2, marginal e (pauliConj flipWord parityWord s t σ) =
      pauliConj flipPair parityPair s t (marginal e σ))
    {τ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ} (hτ : τ.PosSemidef) (htr : τ.trace.re ≤ 1)
    {c : ℝ} (hc : 0 ≤ c) (h : (c • tensorOne τ - marginal e σ).PosSemidef) :
    ((c / 2 ^ n) • (1 : Matrix (Fin n → Pair) (Fin n → Pair) ℂ) -
      marginal e (twirl σ)).PosSemidef := by
  have hT : τ.trace = (τ.trace.re : ℂ) :=
    Complex.eq_re_of_ofReal_le (r := 0) (by simpa using hτ.trace_nonneg)
  have hstep : ∀ s t : Fin n → Fin 2, (c • tensorOne (pauliConj flipBit id s t τ) -
      marginal e (pauliConj flipWord parityWord s t σ)).PosSemidef := by
    intro s t
    have h1 := pauliConj_posSemidef flipPair parityPair s t h
    rwa [pauliConj_sub, pauliConj_smul, pauliConj_tensorOne, ← he s t] at h1
  have hD : (∑ s : Fin n → Fin 2, ∑ t : Fin n → Fin 2, (c • tensorOne (pauliConj flipBit id s t τ) -
      marginal e (pauliConj flipWord parityWord s t σ))).PosSemidef :=
    Matrix.posSemidef_sum Finset.univ fun s _ =>
      Matrix.posSemidef_sum Finset.univ fun t _ => hstep s t
  have h4 : (4 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have hM : marginal e (∑ s : Fin n → Fin 2, ∑ t : Fin n → Fin 2,
      pauliConj flipWord parityWord s t σ) = (4 : ℝ) ^ n • marginal e (twirl σ) := by
    rw [twirl, marginal_smul, smul_smul, mul_inv_cancel₀ h4, one_smul]
  have hsum : ∑ s : Fin n → Fin 2, ∑ t : Fin n → Fin 2,
      (c • tensorOne (pauliConj flipBit id s t τ) -
        marginal e (pauliConj flipWord parityWord s t σ)) =
      (c * ((2 : ℝ) ^ n * τ.trace.re)) • (1 : Matrix (Fin n → Pair) (Fin n → Pair) ℂ) -
        (4 : ℝ) ^ n • marginal e (twirl σ) := by
    simp only [Finset.sum_sub_distrib, ← Finset.smul_sum, ← tensorOne_sum, ← marginal_sum]
    rw [sum_pauliConj τ hT, tensorOne_smul, tensorOne_one, smul_smul, hM]
  rw [hsum] at hD
  have hD' := hD.smul (inv_nonneg.mpr (pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) n))
  have hcoef : ((4 : ℝ) ^ n)⁻¹ * (c * ((2 : ℝ) ^ n * τ.trace.re)) = c / 2 ^ n * τ.trace.re := by
    rw [show (4 : ℝ) ^ n = 2 ^ n * 2 ^ n by rw [← mul_pow]; norm_num]
    field_simp
  rw [smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ h4, one_smul, hcoef] at hD'
  have hrest : ((c / 2 ^ n * (1 - τ.trace.re)) •
      (1 : Matrix (Fin n → Pair) (Fin n → Pair) ℂ)).PosSemidef :=
    Matrix.PosSemidef.smul Matrix.PosSemidef.one
      (mul_nonneg (div_nonneg hc (pow_nonneg zero_le_two n)) (by linarith))
  have hsplit : (c / 2 ^ n) • (1 : Matrix (Fin n → Pair) (Fin n → Pair) ℂ) -
      marginal e (twirl σ) = ((c / 2 ^ n * τ.trace.re) •
        (1 : Matrix (Fin n → Pair) (Fin n → Pair) ℂ) - marginal e (twirl σ)) +
          (c / 2 ^ n * (1 - τ.trace.re)) • (1 : Matrix (Fin n → Pair) (Fin n → Pair) ℂ) := by
    module
  rw [hsplit]
  exact hD'.add hrest

theorem no_conditional_smoothing : NoConditionalSmoothing := by
  intro n σ τ τ' hσ htr hτ htrτ hτ' htrτ' hAB hAC
  have hc : 0 ≤ Real.exp (-(n * conditionalRate)) := (Real.exp_pos _).le
  have hB := marginal_twirl_le (marginal_cutAB_pauliConj · · σ) hτ htrτ hc hAB
  have hC := marginal_twirl_le (marginal_cutAC_pauliConj · · σ) hτ' htrτ' hc hAC
  rw [← exp_rate_eq] at hB hC
  have hov : star (statePow n) ⬝ᵥ (σ *ᵥ statePow n) =
      star (statePow n) ⬝ᵥ (twirl σ *ᵥ statePow n) := (overlap_twirl σ).symm
  rw [hov]
  exact B0031.no_simultaneous_smoothing n (twirl σ) (twirl_posSemidef hσ)
    (by rw [trace_twirl]; exact htr) (Or.inr ⟨hB, hC⟩)

end B0048
