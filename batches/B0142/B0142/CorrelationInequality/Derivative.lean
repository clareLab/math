module

public import B0142.CorrelationInequality.Coupling
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

namespace B0142

open MeasureTheory Real Matrix Finset Set Filter Topology

theorem contDiff_det_add_smul {n : Type*} [Fintype n] [DecidableEq n] (X Y : Matrix n n ℝ) :
    ContDiff ℝ 1 fun τ : ℝ ↦ det (X + τ • Y) := by
  have h : (fun τ : ℝ ↦ det (X + τ • Y)) = fun τ ↦ ∑ σ : Equiv.Perm n,
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, (X (σ i) i + τ * Y (σ i) i) := by
    funext τ
    rw [det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul]
    simp
  rw [h]
  fun_prop

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [Fintype ι] [DecidableEq ι] in
theorem scaleOffDiagonalBlocks_eq_add_smul (p : ι → Prop) [DecidablePred p] (τ : ℝ)
    (M : Matrix ι ι ℝ) :
    scaleOffDiagonalBlocks p τ M = Matrix.of (fun i j ↦ if (p i ↔ p j) then M i j else 0) +
      τ • Matrix.of (fun i j ↦ if (p i ↔ p j) then 0 else M i j) := by
  ext i j
  by_cases h : (p i ↔ p j) <;> simp [scaleOffDiagonalBlocks, h]

noncomputable def principalMinor (p : ι → Prop) [DecidablePred p] (M : Matrix ι ι ℝ)
    (s : Finset ι) (τ : ℝ) : ℝ :=
  det ((scaleOffDiagonalBlocks p τ M).submatrix (Subtype.val : s → ι) Subtype.val)

omit [Fintype ι] in
theorem contDiff_principalMinor (p : ι → Prop) [DecidablePred p] (M : Matrix ι ι ℝ)
    (s : Finset ι) : ContDiff ℝ 1 (principalMinor p M s) := by
  have h : principalMinor p M s = fun τ ↦
      det ((Matrix.of (fun i j ↦ if (p i ↔ p j) then M i j else 0)).submatrix
          (Subtype.val : s → ι) Subtype.val +
        τ • (Matrix.of (fun i j ↦ if (p i ↔ p j) then 0 else M i j)).submatrix
          (Subtype.val : s → ι) Subtype.val) := by
    funext τ
    rw [principalMinor, scaleOffDiagonalBlocks_eq_add_smul]
    rfl
  rw [h]
  exact contDiff_det_add_smul _ _

omit [Fintype ι] [DecidableEq ι] in
theorem submatrix_scaleOffDiagonalBlocks (p : ι → Prop) [DecidablePred p] (M : Matrix ι ι ℝ)
    (s : Finset ι) (τ : ℝ) :
    (scaleOffDiagonalBlocks p τ M).submatrix (Subtype.val : s → ι) Subtype.val =
      scaleOffDiagonalBlocks (fun i : s ↦ p i) τ (M.submatrix Subtype.val Subtype.val) := by
  ext i j
  simp [scaleOffDiagonalBlocks]

omit [Fintype ι] in
theorem antitoneOn_principalMinor (p : ι → Prop) [DecidablePred p] {M : Matrix ι ι ℝ}
    (hM : M.PosSemidef) (s : Finset ι) : AntitoneOn (principalMinor p M s) (Icc 0 1) := by
  have h := antitoneOn_det_scaleOffDiagonalBlocks (fun i : s ↦ p i)
    (hM.submatrix (Subtype.val : s → ι))
  intro σ hσ τ hτ hστ
  simp only [principalMinor, submatrix_scaleOffDiagonalBlocks]
  exact h hσ hτ hστ

omit [Fintype ι] in
theorem deriv_principalMinor_nonpos(p : ι → Prop) [DecidablePred p] {M : Matrix ι ι ℝ}
    (hM : M.PosSemidef) (s : Finset ι) {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    deriv (principalMinor p M s) τ ≤ 0 := by
  rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hτ.1 hτ.2)]
  exact (antitoneOn_principalMinor p hM s).derivWithin_nonpos

theorem det_eq_sum_principalMinor (p : ι → Prop) [DecidablePred p] (M : Matrix ι ι ℝ)
    (l : ι → ℝ) (τ : ℝ) :
    det (1 + diagonal l * scaleOffDiagonalBlocks p τ M) =
      ∑ s : Finset ι, (∏ i ∈ s, l i) * principalMinor p M s τ := by
  rw [det_one_add_diagonal_mul]
  rfl

theorem hasDerivAt_det_coupling (p : ι → Prop) [DecidablePred p] (M : Matrix ι ι ℝ)
    (l : ι → ℝ) (τ : ℝ) :
    HasDerivAt (fun τ ↦ det (1 + diagonal l * scaleOffDiagonalBlocks p τ M))
      (∑ s : Finset ι, (∏ i ∈ s, l i) * deriv (principalMinor p M s) τ) τ := by
  have h : (fun τ ↦ det (1 + diagonal l * scaleOffDiagonalBlocks p τ M)) =
      fun τ ↦ ∑ s : Finset ι, (∏ i ∈ s, l i) * principalMinor p M s τ := by
    funext τ
    exact det_eq_sum_principalMinor p M l τ
  rw [h]
  exact HasDerivAt.fun_sum fun s _ ↦
    (((contDiff_principalMinor p M s).differentiable one_ne_zero).differentiableAt.hasDerivAt
      ).const_mul _

theorem continuous_det_coupling (p : ι → Prop) [DecidablePred p] (M : Matrix ι ι ℝ)
    (l : ι → ℝ) : Continuous fun τ ↦ det (1 + diagonal l * scaleOffDiagonalBlocks p τ M) := by
  have h : (fun τ ↦ det (1 + diagonal l * scaleOffDiagonalBlocks p τ M)) =
      fun τ ↦ ∑ s : Finset ι, (∏ i ∈ s, l i) * principalMinor p M s τ := by
    funext τ
    exact det_eq_sum_principalMinor p M l τ
  rw [h]
  exact continuous_finsetSum _ fun s _ ↦
    continuous_const.mul (contDiff_principalMinor p M s).continuous

omit [DecidableEq κ] in
theorem inv_sqrt_det_coupling_sub(p : ι → Prop) [DecidablePred p] (A : Matrix ι κ ℝ)
    {l : ι → ℝ} (hl : ∀ i, 0 ≤ l i) :
    (√(det (1 + diagonal l * scaleOffDiagonalBlocks p 1 (A * Aᵀ))))⁻¹ -
        (√(det (1 + diagonal l * scaleOffDiagonalBlocks p 0 (A * Aᵀ))))⁻¹ =
      ∫ τ in Ioo (0 : ℝ) 1,
        (∑ s : Finset ι, (∏ i ∈ s, l i) * -deriv (principalMinor p (A * Aᵀ) s) τ) *
          (√(det (1 + diagonal l * scaleOffDiagonalBlocks p τ (A * Aᵀ))))⁻¹ ^ 3 / 2 := by
  have hderiv : ∀ τ ∈ uIcc (0 : ℝ) 1, HasDerivAt
      (fun τ ↦ (√(det (1 + diagonal l * scaleOffDiagonalBlocks p τ (A * Aᵀ))))⁻¹)
      ((∑ s : Finset ι, (∏ i ∈ s, l i) * -deriv (principalMinor p (A * Aᵀ) s) τ) *
        (√(det (1 + diagonal l * scaleOffDiagonalBlocks p τ (A * Aᵀ))))⁻¹ ^ 3 / 2) τ := by
    intro τ hτ
    rw [Set.uIcc_of_le zero_le_one] at hτ
    have h1 := one_le_det_coupling p A hτ hl
    have h2 := ((hasDerivAt_det_coupling p (A * Aᵀ) l τ).sqrt (by linarith)).inv
      (sqrt_pos.mpr (by linarith)).ne'
    convert h2 using 1
    rw [show ∑ s : Finset ι, (∏ i ∈ s, l i) * -deriv (principalMinor p (A * Aᵀ) s) τ =
      -∑ s : Finset ι, (∏ i ∈ s, l i) * deriv (principalMinor p (A * Aᵀ) s) τ by
        simp [Finset.sum_neg_distrib]]
    generalize ∑ s : Finset ι, (∏ i ∈ s, l i) * deriv (principalMinor p (A * Aᵀ) s) τ = X
    generalize det (1 + diagonal l * scaleOffDiagonalBlocks p τ (A * Aᵀ)) = Y at h1 ⊢
    have hs : 0 < √Y := sqrt_pos.mpr (by linarith)
    field_simp
  have hcont : ContinuousOn (fun τ ↦
      (∑ s : Finset ι, (∏ i ∈ s, l i) * -deriv (principalMinor p (A * Aᵀ) s) τ) *
        (√(det (1 + diagonal l * scaleOffDiagonalBlocks p τ (A * Aᵀ))))⁻¹ ^ 3 / 2)
      (uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    have hc1 : Continuous fun τ ↦
        ∑ s : Finset ι, (∏ i ∈ s, l i) * -deriv (principalMinor p (A * Aᵀ) s) τ :=
      continuous_finsetSum _ fun s _ ↦ continuous_const.mul
        ((contDiff_principalMinor p (A * Aᵀ) s).continuous_deriv le_rfl).neg
    have hc2 : ContinuousOn
        (fun τ ↦ (√(det (1 + diagonal l * scaleOffDiagonalBlocks p τ (A * Aᵀ))))⁻¹)
        (Icc 0 1) :=
      ((continuous_det_coupling p (A * Aᵀ) l).sqrt.continuousOn).inv₀ fun τ hτ ↦
        (sqrt_pos.mpr (by linarith [one_le_det_coupling p A hτ hl])).ne'
    exact (hc1.continuousOn.mul (hc2.pow 3)).div_const 2
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]

end B0142
