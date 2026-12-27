module

public import B0142.CorrelationInequality.Laplace
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory Real Matrix Finset Set
open scoped ENNReal

section Matrices

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

noncomputable def couplingMatrix (p : ι → Prop) [DecidablePred p] (A : Matrix ι κ ℝ) (τ : ℝ) :
    Matrix ι (κ ⊕ κ) ℝ :=
  Matrix.of fun i ↦ Sum.elim (fun k ↦ (if p i then 1 else τ) * A i k)
    (fun k ↦ (if p i then 0 else √(1 - τ ^ 2)) * A i k)

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
theorem couplingMatrix_mul_transpose (p : ι → Prop) [DecidablePred p] (A : Matrix ι κ ℝ)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    couplingMatrix p A τ * (couplingMatrix p A τ)ᵀ = scaleOffDiagonalBlocks p τ (A * Aᵀ) := by
  have key : ∀ i j, (couplingMatrix p A τ * (couplingMatrix p A τ)ᵀ) i j =
      ((if p i then 1 else τ) * (if p j then 1 else τ) +
        (if p i then 0 else √(1 - τ ^ 2)) * (if p j then 0 else √(1 - τ ^ 2))) *
        (A * Aᵀ) i j := by
    intro i j
    rw [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.mul_apply]
    simp only [transpose_apply, couplingMatrix, of_apply, Sum.elim_inl, Sum.elim_inr]
    rw [add_mul, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hs : √(1 - τ ^ 2) * √(1 - τ ^ 2) = 1 - τ ^ 2 :=
    mul_self_sqrt (by nlinarith [hτ.1, hτ.2])
  ext i j
  rw [key]
  simp only [scaleOffDiagonalBlocks, of_apply]
  by_cases hi : p i <;> by_cases hj : p j <;> simp [hi, hj, hs]
  ring

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
theorem posSemidef_scaleOffDiagonalBlocks (p : ι → Prop) [DecidablePred p] (A : Matrix ι κ ℝ)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) : (scaleOffDiagonalBlocks p τ (A * Aᵀ)).PosSemidef := by
  rw [← couplingMatrix_mul_transpose p A hτ]
  simpa using posSemidef_self_mul_conjTranspose (couplingMatrix p A τ)

omit [DecidableEq κ] in
theorem one_le_det_coupling (p : ι → Prop) [DecidablePred p] (A : Matrix ι κ ℝ)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) {l : ι → ℝ} (hl : ∀ i, 0 ≤ l i) :
    1 ≤ det (1 + diagonal l * scaleOffDiagonalBlocks p τ (A * Aᵀ)) :=
  one_le_det_one_add_diagonal_mul hl (posSemidef_scaleOffDiagonalBlocks p A hτ)

theorem integral_exp_neg_coupling (p : ι → Prop) [DecidablePred p] (A : Matrix ι κ ℝ)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) {l : ι → ℝ} (hl : ∀ i, 0 ≤ l i) :
    ∫ x, exp (-∑ i, l i * ((couplingMatrix p A τ *ᵥ x) i ^ 2 / 2))
        ∂(Measure.pi fun _ : κ ⊕ κ ↦ gaussianReal 0 1) =
      (√(det (1 + diagonal l * scaleOffDiagonalBlocks p τ (A * Aᵀ))))⁻¹ := by
  rw [← couplingMatrix_mul_transpose p A hτ, ← integral_exp_neg_quadratic_pi _ hl]
  congr 1
  funext x
  congr 1
  rw [neg_div, Finset.sum_div]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by ring

end Matrices

section Face

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def orthantFaceMeasure (s : Finset ι) : Measure (ι → ℝ) :=
  Measure.pi fun i ↦ if i ∈ s then Measure.dirac (0 : ℝ) else volume.restrict (Ici (0 : ℝ))

instance sigmaFinite_face (s : Finset ι) (i : ι) :
    SigmaFinite (if i ∈ s then Measure.dirac (0 : ℝ) else volume.restrict (Ici (0 : ℝ))) := by
  split_ifs <;> infer_instance

instance sigmaFinite_orthantFaceMeasure (s : Finset ι) : SigmaFinite (orthantFaceMeasure s) := by
  unfold orthantFaceMeasure
  infer_instance

theorem integral_exp_neg_mul_Ici {a : ℝ} (ha : 0 < a) :
    ∫ r in Ici (0 : ℝ), exp (-(a * r)) = a⁻¹ := by
  rw [integral_Ici_eq_integral_Ioi]
  have := integral_exp_mul_Ioi (a := -a) (by linarith) 0
  simp only [mul_zero, exp_zero, neg_mul] at this
  rw [this]
  field_simp

theorem integrableOn_exp_neg_mul_Ici {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun r ↦ exp (-(a * r))) (Ici (0 : ℝ)) := by
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  simpa [neg_mul] using integrableOn_exp_mul_Ioi (a := -a) (by linarith) 0

omit [Fintype ι] in
theorem integral_exp_neg_face (s : Finset ι) (i : ι) {a : ℝ} (ha : 0 < a) :
    ∫ r, exp (-(a * r))
        ∂(if i ∈ s then Measure.dirac (0 : ℝ) else volume.restrict (Ici (0 : ℝ))) =
      if i ∈ s then 1 else a⁻¹ := by
  split_ifs
  · simp
  · exact integral_exp_neg_mul_Ici ha

omit [Fintype ι] in
theorem integrable_exp_neg_face (s : Finset ι) (i : ι) {a : ℝ} (ha : 0 < a) :
    Integrable (fun r ↦ exp (-(a * r)))
      (if i ∈ s then Measure.dirac (0 : ℝ) else volume.restrict (Ici (0 : ℝ))) := by
  split_ifs
  · exact integrable_dirac (by simp)
  · exact integrableOn_exp_neg_mul_Ici ha

theorem lintegral_exp_neg_orthantFaceMeasure (s : Finset ι) {a : ι → ℝ} (ha : ∀ i, 0 < a i) :
    ∫⁻ r, ENNReal.ofReal (exp (-∑ i, a i * r i)) ∂orthantFaceMeasure s =
      ENNReal.ofReal (∏ i, if i ∈ s then 1 else (a i)⁻¹) := by
  have hprod : ∀ r : ι → ℝ, exp (-∑ i, a i * r i) = ∏ i, exp (-(a i * r i)) := by
    intro r
    rw [← exp_sum, Finset.sum_neg_distrib]
  simp_rw [hprod]
  have hint : Integrable (fun r : ι → ℝ ↦ ∏ i, exp (-(a i * r i))) (orthantFaceMeasure s) :=
    Integrable.fintype_prod (f := fun i r ↦ exp (-(a i * r)))
      fun i ↦ integrable_exp_neg_face s i (ha i)
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun r ↦ Finset.prod_nonneg fun i _ ↦ (exp_pos _).le)]
  congr 1
  rw [orthantFaceMeasure, integral_fintype_prod_eq_prod (f := fun i r ↦ exp (-(a i * r)))]
  exact Finset.prod_congr rfl fun i _ ↦ integral_exp_neg_face s i (ha i)

theorem ae_nonneg_orthantFaceMeasure (s : Finset ι) :
    ∀ᵐ r ∂orthantFaceMeasure s, ∀ i, 0 ≤ r i := by
  rw [ae_all_iff]
  intro i
  have h : ∀ᵐ x ∂(if i ∈ s then Measure.dirac (0 : ℝ) else volume.restrict (Ici (0 : ℝ))),
      0 ≤ x := by
    split_ifs
    · simp
    · exact (ae_restrict_mem measurableSet_Ici).mono fun x hx ↦ hx
  exact Measure.tendsto_eval_ae_ae.eventually h

end Face

end B0142
