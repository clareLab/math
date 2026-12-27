module

public import B0142.CorrelationInequality.Determinant
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory Real Matrix Finset WithLp
open scoped RealInnerProductSpace

theorem integral_exp_neg_mul_sq_gaussianReal {μ : ℝ} (hμ : 0 ≤ μ) :
    ∫ z, exp (-(μ * z ^ 2) / 2) ∂gaussianReal 0 1 = (√(1 + μ))⁻¹ := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have h : (fun z : ℝ ↦ gaussianPDFReal 0 1 z • exp (-(μ * z ^ 2) / 2)) =
      fun z ↦ (√(2 * π))⁻¹ * exp (-((1 + μ) / 2) * z ^ 2) := by
    funext z
    simp only [gaussianPDFReal, smul_eq_mul, NNReal.coe_one, mul_one, sub_zero]
    rw [mul_assoc, ← exp_add]
    congr 2
    ring
  have h1 : 0 < 1 + μ := by linarith
  rw [h, integral_const_mul, integral_gaussian,
    show π / ((1 + μ) / 2) = 2 * π / (1 + μ) by field_simp, sqrt_div (by positivity)]
  have h2 : 0 < √(2 * π) := sqrt_pos.mpr (by positivity)
  have h3 : 0 < √(1 + μ) := sqrt_pos.mpr h1
  field_simp

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [DecidableEq κ] in
theorem sum_mul_mulVec_sq (A : Matrix ι κ ℝ) (l : ι → ℝ) (x : κ → ℝ) :
    ∑ i, l i * (A *ᵥ x) i ^ 2 = x ⬝ᵥ ((Aᵀ * diagonal l * A) *ᵥ x) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  simp only [dotProduct, mulVec_diagonal]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

theorem det_one_add_eq_prod_eigenvalues {M : Matrix κ κ ℝ} (hM : M.IsHermitian) :
    det (1 + M) = ∏ k, (1 + hM.eigenvalues k) := by
  have hspec := hM.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  set U : Matrix κ κ ℝ := (hM.eigenvectorUnitary : Matrix κ κ ℝ)
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self _
  have h1 : 1 + M = U * (1 + diagonal hM.eigenvalues) * star U := by
    rw [Matrix.mul_add, Matrix.add_mul, mul_one, hUU]
    conv_lhs => rw [hspec]
    simp [U]
  rw [h1, det_mul, det_mul, mul_comm (det U), mul_assoc, ← det_mul, hUU,
    det_one, mul_one, ← diagonal_one, diagonal_add, det_diagonal]

theorem dotProduct_mulVec_sum_eigenvectorBasis {M : Matrix κ κ ℝ} (hM : M.IsHermitian)
    (z : κ → ℝ) :
    (ofLp (∑ k, z k • hM.eigenvectorBasis k)) ⬝ᵥ
        (M *ᵥ ofLp (∑ k, z k • hM.eigenvectorBasis k)) =
      ∑ k, hM.eigenvalues k * z k ^ 2 := by
  have horth := hM.eigenvectorBasis.orthonormal
  have hdot : ∀ j k, ofLp (hM.eigenvectorBasis j) ⬝ᵥ ofLp (hM.eigenvectorBasis k) =
      if j = k then 1 else 0 := by
    intro j k
    have := (orthonormal_iff_ite.mp horth) k j
    rw [EuclideanSpace.inner_eq_star_dotProduct] at this
    simpa [eq_comm] using this
  simp only [ofLp_sum, ofLp_smul, mulVec_sum, mulVec_smul, hM.mulVec_eigenvectorBasis,
    sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul, hdot, smul_eq_mul]
  simp [sq, mul_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem integral_exp_neg_quadratic_pi (A : Matrix ι κ ℝ) {l : ι → ℝ} (hl : ∀ i, 0 ≤ l i) :
    ∫ x, exp (-(∑ i, l i * (A *ᵥ x) i ^ 2) / 2) ∂(Measure.pi fun _ : κ ↦ gaussianReal 0 1) =
      (√(det (1 + diagonal l * (A * Aᵀ))))⁻¹ := by
  set M : Matrix κ κ ℝ := Aᵀ * diagonal l * A with hMdef
  have hMp : M.PosSemidef := by
    simpa [hMdef] using (PosSemidef.diagonal (fun i ↦ hl i)).conjTranspose_mul_mul_same A
  have hH : M.IsHermitian := hMp.isHermitian
  have hcont : Continuous fun x : κ → ℝ ↦ exp (-(x ⬝ᵥ (M *ᵥ x)) / 2) := by
    unfold dotProduct
    fun_prop
  simp_rw [sum_mul_mulVec_sq A l]
  have hcE : Continuous fun y : EuclideanSpace ℝ κ ↦ exp (-(ofLp y ⬝ᵥ (M *ᵥ ofLp y)) / 2) :=
    hcont.comp (PiLp.continuous_ofLp 2 _)
  have hpi := map_pi_eq_stdGaussian (ι := κ)
  have hstd := stdGaussian_eq_map_pi_orthonormalBasis hH.eigenvectorBasis
  have e1 : ∫ x, exp (-(x ⬝ᵥ (M *ᵥ x)) / 2) ∂(Measure.pi fun _ : κ ↦ gaussianReal 0 1) =
      ∫ y, exp (-(ofLp y ⬝ᵥ (M *ᵥ ofLp y)) / 2) ∂stdGaussian (EuclideanSpace ℝ κ) := by
    rw [← hpi, integral_map (PiLp.continuous_toLp 2 _).measurable.aemeasurable
      hcE.aestronglyMeasurable]
  have e2 : ∫ y, exp (-(ofLp y ⬝ᵥ (M *ᵥ ofLp y)) / 2) ∂stdGaussian (EuclideanSpace ℝ κ) =
      ∫ z, ∏ k, exp (-(hH.eigenvalues k * z k ^ 2) / 2)
        ∂(Measure.pi fun _ : κ ↦ gaussianReal 0 1) := by
    have hmb : Measurable fun x : κ → ℝ ↦ ∑ i, x i • hH.eigenvectorBasis i :=
      (continuous_finsetSum _ fun i _ ↦ (continuous_apply i).smul continuous_const).measurable
    rw [hstd, integral_map hmb.aemeasurable hcE.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    beta_reduce
    rw [dotProduct_mulVec_sum_eigenvectorBasis hH z, ← exp_sum]
    congr 1
    rw [← Finset.sum_div, ← Finset.sum_neg_distrib]
  rw [e1, e2, integral_fintype_prod_eq_prod (f := fun k z ↦ exp (-(hH.eigenvalues k * z ^ 2) / 2))]
  simp_rw [integral_exp_neg_mul_sq_gaussianReal (hMp.eigenvalues_nonneg _)]
  rw [Finset.prod_inv_distrib, ← Real.sqrt_prod _ (fun k _ ↦ by
    linarith [hMp.eigenvalues_nonneg k]), ← det_one_add_eq_prod_eigenvalues hH, hMdef,
    Matrix.mul_assoc, det_one_add_mul_comm Aᵀ (diagonal l * A), Matrix.mul_assoc]

end B0142
