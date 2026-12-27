module

public import B0031.Analytic.PhragmenLindelof
public import B0031.Bounds
import Mathlib.Analysis.Calculus.FDeriv.Mul

@[expose] public section

namespace B0031

open Statements Complex Matrix
open scoped ComplexOrder

noncomputable section

private theorem scaled_norm_le {c b : ℝ} (hc : 0 < c) {w : ℂ} (h : ‖w‖ ≤ c * b) :
    ‖(c : ℂ)⁻¹ * w‖ ≤ b := by
  rw [_root_.norm_mul, _root_.norm_inv, Complex.norm_of_nonneg hc.le]
  calc c⁻¹ * ‖w‖ ≤ c⁻¹ * (c * b) := mul_le_mul_of_nonneg_left h (inv_nonneg.2 hc.le)
    _ = b := inv_mul_cancel_left₀ hc.ne' b

private theorem scaled_norm_at_zero {O : ℝ} (hO : 0 < O) {w : ℂ} (hw : w = (O : ℂ)) :
    ‖(Real.sqrt O : ℂ)⁻¹ * w‖ = Real.sqrt O := by
  rw [hw, _root_.norm_mul, _root_.norm_inv, Complex.norm_of_nonneg (Real.sqrt_nonneg O),
    Complex.norm_of_nonneg hO.le]
  calc (Real.sqrt O)⁻¹ * O = (Real.sqrt O)⁻¹ * (Real.sqrt O * Real.sqrt O) := by
        rw [Real.mul_self_sqrt hO.le]
    _ = Real.sqrt O := inv_mul_cancel_left₀ (Real.sqrt_pos.2 hO).ne' _

private theorem purity_le_bound {T : Type*} [Fintype T] [DecidableEq T] {N : Matrix T T ℂ}
    (hN : N.PosSemidef) (htr : N.trace.re ≤ 1) {l : ℝ} (hl : 0 ≤ l)
    (h : (l • (1 : Matrix T T ℂ) - N).PosSemidef) : (N * N).trace.re ≤ l := by
  calc (N * N).trace.re ≤ l * N.trace.re := purity_le hN l h
    _ ≤ l * 1 := mul_le_mul_of_nonneg_left htr hl
    _ = l := mul_one l

theorem overlap_bound {n : ℕ} {σ : Matrix (Fin n → Word) (Fin n → Word) ℂ}
    (hσ : σ.PosSemidef) (htr : σ.trace.re ≤ 1)
    (hAB : (marginal cutAB σ * marginal cutAB σ).trace.re ≤ Real.exp (-(n * rate)))
    (hAC : (marginal cutAC σ * marginal cutAC σ).trace.re ≤ Real.exp (-(n * rate))) :
    (overlap n σ 0).re ≤ Real.exp (-(n : ℝ) / 2000000) := by
  obtain ⟨him, hre⟩ : (overlap n σ 0).im = 0 ∧ 0 ≤ (overlap n σ 0).re := by
    rw [overlap_zero n σ]
    exact quad_real hσ (statePow n)
  rcases hre.eq_or_lt with h0 | hpos
  · rw [← h0]
    exact (Real.exp_pos _).le
  · have hs : 0 < Real.sqrt (overlap n σ 0).re := Real.sqrt_pos.2 hpos
    have hov : overlap n σ 0 = ((overlap n σ 0).re : ℂ) :=
      Complex.ext (Complex.ofReal_re _).symm (by rw [Complex.ofReal_im, him])
    have hcore : ‖(Real.sqrt (overlap n σ 0).re : ℂ)⁻¹ * overlap n σ 0‖ ≤
        Real.exp (-(n : ℝ) / 4000000) :=
      phragmen_lindelof_bound n (fun z => (Real.sqrt (overlap n σ 0).re : ℂ)⁻¹ * overlap n σ z)
        ((overlap_differentiable n σ).const_mul (Real.sqrt (overlap n σ 0).re : ℂ)⁻¹)
        (fun z => scaled_norm_le hs (norm_overlap_le_growth hσ htr z))
        (fun y => scaled_norm_le hs (norm_overlap_quarter_le hσ hAB y))
        (fun t h₁ h₂ => scaled_norm_le hs (norm_overlap_axis_le hσ hAC t h₁ h₂))
    have hsE : Real.sqrt (overlap n σ 0).re ≤ Real.exp (-(n : ℝ) / 4000000) :=
      (scaled_norm_at_zero hpos hov).symm.le.trans hcore
    calc (overlap n σ 0).re = Real.sqrt (overlap n σ 0).re * Real.sqrt (overlap n σ 0).re :=
          (Real.mul_self_sqrt hre).symm
      _ ≤ Real.exp (-(n : ℝ) / 4000000) * Real.exp (-(n : ℝ) / 4000000) :=
          mul_self_le_mul_self (Real.sqrt_nonneg _) hsE
      _ = Real.exp (-(n : ℝ) / 2000000) := by
          rw [← Real.exp_add]
          congr 1
          ring

theorem no_simultaneous_smoothing : Statements.NoSimultaneousSmoothing := by
  intro n σ hσ htr hyp
  have hpur : (marginal cutAB σ * marginal cutAB σ).trace.re ≤ Real.exp (-(n * rate)) ∧
      (marginal cutAC σ * marginal cutAC σ).trace.re ≤ Real.exp (-(n * rate)) := by
    rcases hyp with hP | ⟨hL1, hL2⟩
    · exact hP
    · have hP1 : (marginal cutAB σ).PosSemidef := by
        rw [marginal_cutAB n σ]
        exact margOf_posSemidef (cutEquiv eAB n) hσ
      have hP2 : (marginal cutAC σ).PosSemidef := by
        rw [marginal_cutAC n σ]
        exact margOf_posSemidef (cutEquiv eAC n) hσ
      have hT1 : (marginal cutAB σ).trace.re ≤ 1 := by
        rw [marginal_cutAB n σ, trace_margOf (cutEquiv eAB n) σ]
        exact htr
      have hT2 : (marginal cutAC σ).trace.re ≤ 1 := by
        rw [marginal_cutAC n σ, trace_margOf (cutEquiv eAC n) σ]
        exact htr
      exact ⟨purity_le_bound hP1 hT1 (Real.exp_pos _).le hL1,
        purity_le_bound hP2 hT2 (Real.exp_pos _).le hL2⟩
  have hb := overlap_bound hσ htr hpur.1 hpur.2
  rw [overlap_zero n σ] at hb
  obtain ⟨him, hre⟩ := quad_real hσ (statePow n)
  exact ⟨him, hre, hb⟩

end

end B0031
