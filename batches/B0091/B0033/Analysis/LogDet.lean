module

public import B0033.Analysis.Order

@[expose] public section

namespace B0033

open Matrix
open scoped MatrixOrder ComplexOrder

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem det_eq_prod_eig {W : Matrix ι ι ℂ} (hW : W.IsHermitian) :
    det W = ((∏ i, hW.eigenvalues i : ℝ) : ℂ) :=
  hW.det_eq_prod_eigenvalues.trans (Complex.ofReal_prod _ _).symm

theorem det_eq_ofReal {W : Matrix ι ι ℂ} (hW : W.IsHermitian) : det W = ((det W).re : ℂ) := by
  rw [det_eq_prod_eig hW, Complex.ofReal_re]

theorem det_re_pos {W : Matrix ι ι ℂ} (hW : W.PosDef) : 0 < (det W).re := by
  rw [det_eq_prod_eig hW.isHermitian, Complex.ofReal_re]
  exact Finset.prod_pos fun i _ => hW.eigenvalues_pos i

theorem log_det_le {W : Matrix ι ι ℂ} (hW : W.PosDef) :
    Real.log (det W).re ≤ (trace W).re - Fintype.card ι := by
  have hH := hW.isHermitian
  have hpos : ∀ i, 0 < hH.eigenvalues i := hW.eigenvalues_pos
  rw [det_eq_prod_eig hH, Complex.ofReal_re, Real.log_prod (fun i _ => (hpos i).ne'),
    re_trace_eq_sum hH]
  have h : ∑ i, Real.log (hH.eigenvalues i) ≤ ∑ i, (hH.eigenvalues i - 1) :=
    Finset.sum_le_sum fun i _ => Real.log_le_sub_one_of_pos (hpos i)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
  exact h

theorem scalar_log_bound {μ : ℝ} (h0 : 0 < μ) (h2 : μ ≤ 2) :
    (μ - 1) ^ 2 / 6 ≤ μ - 1 - Real.log μ := by
  have hs0 : 0 < Real.sqrt μ := Real.sqrt_pos.mpr h0
  have hss : Real.sqrt μ * Real.sqrt μ = μ := Real.mul_self_sqrt h0.le
  have hlog : Real.log μ = 2 * Real.log (Real.sqrt μ) := by
    conv_lhs => rw [← hss]
    rw [Real.log_mul hs0.ne' hs0.ne']
    ring
  have hl : Real.log (Real.sqrt μ) ≤ Real.sqrt μ - 1 := Real.log_le_sub_one_of_pos hs0
  have hs1 : Real.sqrt μ ≤ 71 / 50 := by nlinarith
  have e : (μ - 1) ^ 2 = (Real.sqrt μ * Real.sqrt μ - 1) ^ 2 := by rw [hss]
  have key : (μ - 1) ^ 2 / 6 ≤ (Real.sqrt μ - 1) ^ 2 := by
    rw [e]
    nlinarith [mul_nonneg (sq_nonneg (Real.sqrt μ - 1))
      (show (0 : ℝ) ≤ 6 - (Real.sqrt μ + 1) ^ 2 by nlinarith)]
  rw [hlog]
  nlinarith

theorem sum_neg_log_ge {α : Type*} [Fintype α] (μ : α → ℝ) (h₀ : ∀ a, 0 < μ a)
    (h₂ : ∀ a, μ a ≤ 2) (hs : ∑ a, μ a = Fintype.card α) :
    (1 / 6) * ∑ a, (μ a - 1) ^ 2 ≤ -∑ a, Real.log (μ a) := by
  have h1 : ∑ a, (μ a - 1) = 0 := by
    rw [Finset.sum_sub_distrib, hs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      sub_self]
  have h2 : -∑ a, Real.log (μ a) = ∑ a, (μ a - 1 - Real.log (μ a)) := by
    rw [Finset.sum_sub_distrib, h1, zero_sub]
  rw [h2, Finset.mul_sum]
  exact Finset.sum_le_sum fun a _ => by
    have := scalar_log_bound (h₀ a) (h₂ a)
    linarith

theorem det_inv_mul {S : Matrix ι ι ℂ} (hS : S.PosDef) : det S⁻¹ = (det S)⁻¹ := by
  have hu : IsUnit (det S) := (isUnit_iff_isUnit_det _).mp hS.isUnit
  have h : det S⁻¹ * det S = 1 := by
    rw [← det_mul, nonsing_inv_mul _ hu, det_one]
  exact eq_inv_of_mul_eq_one_left h

theorem log_det_ratio_le {S Z : Matrix ι ι ℂ} (hS : S.PosDef) (hZ : Z.PosDef) :
    Real.log (det Z).re - Real.log (det S).re ≤ (trace (S⁻¹ * Z)).re - Fintype.card ι := by
  have hSi : S⁻¹.PosDef := hS.inv
  have hR0 : 0 ≤ CFC.sqrt S⁻¹ := CFC.sqrt_nonneg _
  have hRR : CFC.sqrt S⁻¹ * CFC.sqrt S⁻¹ = S⁻¹ :=
    CFC.sqrt_mul_sqrt_self _ hSi.posSemidef.nonneg
  have hRh : (CFC.sqrt S⁻¹).IsHermitian := isHermitian_of_nonneg hR0
  have hRu : IsUnit (CFC.sqrt S⁻¹) :=
    (CFC.isUnit_sqrt_iff S⁻¹ hSi.posSemidef.nonneg).mpr hSi.isUnit
  have hW : (CFC.sqrt S⁻¹ * Z * CFC.sqrt S⁻¹).PosDef := by
    have h := (Matrix.IsUnit.posDef_star_left_conjugate_iff hRu).mpr hZ
    rwa [star_eq_conjTranspose, hRh.eq] at h
  have h1 := log_det_le hW
  have hdet : det (CFC.sqrt S⁻¹ * Z * CFC.sqrt S⁻¹) = det Z * (det S)⁻¹ := by
    rw [det_mul, det_mul, mul_comm (det (CFC.sqrt S⁻¹)) (det Z), mul_assoc, ← det_mul, hRR,
      det_inv_mul hS]
  have hre : (det (CFC.sqrt S⁻¹ * Z * CFC.sqrt S⁻¹)).re = (det Z).re / (det S).re := by
    rw [hdet]
    conv_lhs => rw [det_eq_ofReal hZ.isHermitian, det_eq_ofReal hS.isHermitian]
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re, div_eq_mul_inv]
  have htr : trace (CFC.sqrt S⁻¹ * Z * CFC.sqrt S⁻¹) = trace (S⁻¹ * Z) := by
    rw [trace_mul_cycle, hRR]
  rw [hre, Real.log_div (det_re_pos hZ).ne' (det_re_pos hS).ne', htr] at h1
  exact h1

end

end B0033
