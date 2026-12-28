module

public import B0173.Matrix.BandBounds

@[expose] public section

namespace B0173

open Finset Matrix
open scoped ComplexOrder

noncomputable section

variable {m : Type} [Fintype m] [DecidableEq m]

theorem posSemidef_sub_of_re_le {X Y : Matrix m m ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian)
    (h : ∀ v, (star v ⬝ᵥ (X *ᵥ v)).re ≤ (star v ⬝ᵥ (Y *ᵥ v)).re) : (Y - X).PosSemidef := by
  have hYX : (Y - X).IsHermitian := hY.sub hX
  refine PosSemidef.of_dotProduct_mulVec_nonneg hYX fun v => ?_
  rw [re_dotProduct_eq_of_hermitian hYX v, Complex.zero_le_real, sub_mulVec, dotProduct_sub,
    Complex.sub_re]
  linarith [h v]

variable {H : Matrix m m ℂ} (hH : H.IsHermitian)

theorem upperProjection_mul_inverseSquareRoot (band : ℝ → ℕ) (j : ℕ) :
    upperProjection hH band j * inverseSquareRoot hH =
      inverseSquareRoot hH * upperProjection hH band j := by
  rw [upperProjection, inverseSquareRoot, spectralFunction_mul, spectralFunction_mul]
  congr 1
  funext t
  ring

theorem posSemidef_band_inverse_le {r₀ : ℝ} (hr : 0 < r₀) {j : ℕ} (hj : 1 ≤ j) :
    ((((2 ^ j * r₀)⁻¹ : ℝ) : ℂ) • (1 : Matrix m m ℂ) -
      upperProjection hH (dyadicBand r₀) j * inverseSquareRoot hH * inverseSquareRoot hH *
        upperProjection hH (dyadicBand r₀) j).PosSemidef := by
  rw [upperProjection, inverseSquareRoot, spectralFunction_mul, spectralFunction_mul,
    spectralFunction_mul, ← spectralFunction_one hH, spectralFunction_smul, spectralFunction_sub]
  refine posSemidef_spectralFunction hH fun k => ?_
  set t := hH.eigenvalues k
  split_ifs with h
  · have ht := le_of_le_dyadicBand hr hj h.2
    have hpos : 0 < 2 ^ j * r₀ := by positivity
    have hsq : (Real.sqrt t)⁻¹ * (Real.sqrt t)⁻¹ = t⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt h.1.le]
    simp only [mul_one, one_mul]
    rw [hsq, sub_nonneg]
    exact inv_anti₀ hpos ht
  · simp only [mul_one, zero_mul, mul_zero, sub_zero]
    positivity

theorem posSemidef_band_relative_le {r₀ : ℝ} (hr : 0 < r₀) {j : ℕ} (hj : 1 ≤ j) {X : Matrix m m ℂ}
    {c : ℝ} (hc : 0 ≤ c) (hX : ((c : ℂ) • (1 : Matrix m m ℂ) - X).PosSemidef) :
    ((((c * (2 ^ j * r₀)⁻¹) : ℝ) : ℂ) • (1 : Matrix m m ℂ) -
      upperProjection hH (dyadicBand r₀) j * (inverseSquareRoot hH * X * inverseSquareRoot hH) *
        upperProjection hH (dyadicBand r₀) j).PosSemidef := by
  set U := upperProjection hH (dyadicBand r₀) j
  set R := inverseSquareRoot hH
  have hU : Uᴴ = U := conjTranspose_upperProjection hH _ j
  have hR : Rᴴ = R := conjTranspose_inverseSquareRoot hH
  have hUR : U * R = R * U := upperProjection_mul_inverseSquareRoot hH _ j
  set M := U * R
  have hM : Mᴴ = R * U := by rw [conjTranspose_mul, hU, hR]
  have h1 := hX.mul_mul_conjTranspose_same M
  rw [hM, Matrix.mul_sub, Matrix.sub_mul, mul_smul_comm, Matrix.mul_one, smul_mul_assoc] at h1
  have e1 : M * (R * U) = U * R * R * U := by simp only [M, Matrix.mul_assoc]
  have e2 : M * X * (R * U) = U * (R * X * R) * U := by simp only [M, Matrix.mul_assoc]
  rw [e1, e2] at h1
  have h2 := (posSemidef_band_inverse_le hH hr hj).smul (Complex.zero_le_real.2 hc)
  have := h2.add h1
  rwa [smul_sub, smul_smul, ← Complex.ofReal_mul, sub_add_sub_cancel] at this

theorem posSemidef_relative_le_of_le {X : Matrix m m ℂ} {c : ℝ} (hc : 0 ≤ c)
    (hX : ((c : ℂ) • H - X).PosSemidef) (band : ℝ → ℕ) :
    ((c : ℂ) • (1 : Matrix m m ℂ) - upperProjection hH band 0 *
      (inverseSquareRoot hH * X * inverseSquareRoot hH) *
        upperProjection hH band 0).PosSemidef := by
  rw [upperProjection_zero]
  have e : rangeProjection hH * (inverseSquareRoot hH * X * inverseSquareRoot hH) *
      rangeProjection hH = inverseSquareRoot hH * X * inverseSquareRoot hH := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, rangeProjection_mul_inverseSquareRoot,
      Matrix.mul_assoc, inverseSquareRoot_mul_rangeProjection]
  rw [e]
  have h1 := posSemidef_conj hX (conjTranspose_inverseSquareRoot hH)
  rw [Matrix.mul_sub, Matrix.sub_mul, mul_smul_comm, smul_mul_assoc,
    inverseSquareRoot_mul_mul_self'] at h1
  have h2 := (posSemidef_one_sub_rangeProjection hH).smul (Complex.zero_le_real.2 hc)
  have := h2.add h1
  rwa [smul_sub, sub_add_sub_cancel] at this

end

end B0173
