module

public import B0142.CorrelationInequality.Derivative
public import B0142.CorrelationInequality.Uniqueness

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory Real Matrix Finset Set Filter Topology
open scoped ENNReal

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

noncomputable def halfSquares (p : ι → Prop) [DecidablePred p] (A : Matrix ι κ ℝ) (τ : ℝ)
    (x : κ ⊕ κ → ℝ) : ι → ℝ :=
  fun i ↦ (couplingMatrix p A τ *ᵥ x) i ^ 2 / 2

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
theorem couplingMatrix_mulVec (p : ι → Prop) [DecidablePred p] (A : Matrix ι κ ℝ) (τ : ℝ)
    (x : κ ⊕ κ → ℝ) (i : ι) :
    (couplingMatrix p A τ *ᵥ x) i = (if p i then 1 else τ) * (A *ᵥ fun k ↦ x (Sum.inl k)) i +
      (if p i then 0 else √(1 - τ ^ 2)) * (A *ᵥ fun k ↦ x (Sum.inr k)) i := by
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, couplingMatrix, of_apply, Sum.elim_inl,
    Sum.elim_inr, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun k _ ↦ by ring

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
theorem continuous_halfSquares (p : ι → Prop) [DecidablePred p] (A : Matrix ι κ ℝ) :
    Continuous fun q : ℝ × (κ ⊕ κ → ℝ) ↦ halfSquares p A q.1 q.2 := by
  refine continuous_pi fun i ↦ ?_
  simp only [halfSquares, couplingMatrix_mulVec]
  by_cases h : p i
  · simp only [h, ↓reduceIte]
    unfold mulVec dotProduct
    fun_prop
  · simp only [h, ↓reduceIte]
    unfold mulVec dotProduct
    fun_prop

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
theorem continuous_halfSquares_comp (p : ι → Prop) [DecidablePred p] (A : Matrix ι κ ℝ)
    {α : Type*} [TopologicalSpace α] {f : α → ℝ} {g : α → κ ⊕ κ → ℝ} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun a ↦ halfSquares p A (f a) (g a) := by
  refine continuous_pi fun i ↦ ?_
  simp only [halfSquares, couplingMatrix_mulVec]
  by_cases h : p i
  · simp only [h, ↓reduceIte]
    unfold mulVec dotProduct
    fun_prop
  · simp only [h, ↓reduceIte]
    unfold mulVec dotProduct
    fun_prop

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
theorem halfSquares_nonneg (p : ι → Prop) [DecidablePred p] (A : Matrix ι κ ℝ) (τ : ℝ)
    (x : κ ⊕ κ → ℝ) (i : ι) : 0 ≤ halfSquares p A τ x i := by
  unfold halfSquares
  positivity

noncomputable def cumulativeMeasure (p : ι → Prop) [DecidablePred p] (A : Matrix ι κ ℝ)
    (τ : ℝ) : Measure (ι → ℝ) :=
  ((Measure.pi fun _ : κ ⊕ κ ↦ gaussianReal 0 1).prod (orthantFaceMeasure ∅)).map
    fun q ↦ halfSquares p A τ q.1 + q.2

noncomputable def correctionMeasure (p : ι → Prop) [DecidablePred p] (A : Matrix ι κ ℝ)
    (s : Finset ι) : Measure (ι → ℝ) :=
  (((volume.restrict (Ioo (0 : ℝ) 1)).withDensity fun τ ↦
      ENNReal.ofReal (-deriv (principalMinor p (A * Aᵀ) s) τ / 2)).prod
    ((Measure.pi fun _ : Fin 3 ↦ Measure.pi fun _ : κ ⊕ κ ↦ gaussianReal 0 1).prod
      (orthantFaceMeasure s))).map
    fun q ↦ (∑ m, halfSquares p A q.1 (q.2.1 m)) + q.2.2

omit [DecidableEq ι] [DecidableEq κ] in
theorem measurable_cumulative_map(p : ι → Prop) [DecidablePred p] (A : Matrix ι κ ℝ)
    (τ : ℝ) : Measurable fun q : (κ ⊕ κ → ℝ) × (ι → ℝ) ↦ halfSquares p A τ q.1 + q.2 := by
  have h : Continuous fun q : (κ ⊕ κ → ℝ) × (ι → ℝ) ↦ halfSquares p A τ q.1 + q.2 :=
    (continuous_halfSquares_comp p A (f := fun _ ↦ τ) (g := Prod.fst) continuous_const
      continuous_fst).add
      continuous_snd
  exact h.measurable

omit [DecidableEq ι] [DecidableEq κ] in
theorem measurable_correction_map(p : ι → Prop) [DecidablePred p] (A : Matrix ι κ ℝ) :
    Measurable fun q : ℝ × ((Fin 3 → κ ⊕ κ → ℝ) × (ι → ℝ)) ↦
      (∑ m, halfSquares p A q.1 (q.2.1 m)) + q.2.2 := by
  have h : Continuous fun q : ℝ × ((Fin 3 → κ ⊕ κ → ℝ) × (ι → ℝ)) ↦
      (∑ m, halfSquares p A q.1 (q.2.1 m)) + q.2.2 := by
    refine Continuous.add (f := fun q : ℝ × ((Fin 3 → κ ⊕ κ → ℝ) × (ι → ℝ)) ↦
      ∑ m, halfSquares p A q.1 (q.2.1 m)) (g := fun q ↦ q.2.2)
      (continuous_finsetSum (f := fun m (q : ℝ × ((Fin 3 → κ ⊕ κ → ℝ) × (ι → ℝ))) ↦
        halfSquares p A q.1 (q.2.1 m)) _ fun m _ ↦ ?_) (continuous_snd.comp continuous_snd)
    exact continuous_halfSquares_comp p A
      (f := fun q : ℝ × ((Fin 3 → κ ⊕ κ → ℝ) × (ι → ℝ)) ↦ q.1)
      (g := fun q : ℝ × ((Fin 3 → κ ⊕ κ → ℝ) × (ι → ℝ)) ↦ q.2.1 m)
      continuous_fst ((continuous_apply m).comp (continuous_fst.comp continuous_snd))
  exact h.measurable

omit [DecidableEq ι] in
theorem exp_neg_sum_add (a t r : ι → ℝ) :
    ENNReal.ofReal (exp (-∑ i, a i * (t + r) i)) =
      ENNReal.ofReal (exp (-∑ i, a i * t i)) * ENNReal.ofReal (exp (-∑ i, a i * r i)) := by
  rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
  congr 2
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  ring

omit [DecidableEq ι] in
theorem measurable_exp_neg_sum (a : ι → ℝ) :
    Measurable fun t : ι → ℝ ↦ ENNReal.ofReal (exp (-∑ i, a i * t i)) := by
  fun_prop

theorem lintegral_exp_neg_halfSquares (p : ι → Prop) [DecidablePred p] (A : Matrix ι κ ℝ)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) :
    ∫⁻ x, ENNReal.ofReal (exp (-∑ i, a i * halfSquares p A τ x i))
        ∂(Measure.pi fun _ : κ ⊕ κ ↦ gaussianReal 0 1) =
      ENNReal.ofReal (√(det (1 + diagonal a * scaleOffDiagonalBlocks p τ (A * Aᵀ))))⁻¹ := by
  have hm : Measurable fun x : κ ⊕ κ → ℝ ↦ exp (-∑ i, a i * halfSquares p A τ x i) := by
    have : Continuous fun x : κ ⊕ κ → ℝ ↦ halfSquares p A τ x :=
      continuous_halfSquares_comp p A (f := fun _ ↦ τ) (g := fun x ↦ x) continuous_const
        continuous_id
    exact (continuous_exp.comp (continuous_finsetSum _ fun i _ ↦
      continuous_const.mul ((continuous_apply i).comp this)).neg).measurable
  have hb : ∀ x : κ ⊕ κ → ℝ, ‖exp (-∑ i, a i * halfSquares p A τ x i)‖ ≤ 1 := by
    intro x
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_le_one_iff, neg_nonpos]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (ha i) (halfSquares_nonneg p A τ x i)
  have hint : Integrable (fun x : κ ⊕ κ → ℝ ↦ exp (-∑ i, a i * halfSquares p A τ x i))
      (Measure.pi fun _ : κ ⊕ κ ↦ gaussianReal 0 1) :=
    (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable (ae_of_all _ hb)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x ↦ (exp_pos _).le)]
  congr 1
  simpa [halfSquares] using integral_exp_neg_coupling p A hτ ha

theorem lintegral_exp_neg_cumulativeMeasure (p : ι → Prop) [DecidablePred p]
    (A : Matrix ι κ ℝ) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) {a : ι → ℝ} (ha : ∀ i, 0 < a i) :
    ∫⁻ t, ENNReal.ofReal (exp (-∑ i, a i * t i)) ∂cumulativeMeasure p A τ =
      ENNReal.ofReal ((√(det (1 + diagonal a * scaleOffDiagonalBlocks p τ (A * Aᵀ))))⁻¹ *
        ∏ i, (a i)⁻¹) := by
  rw [cumulativeMeasure, lintegral_map (measurable_exp_neg_sum a)
    (measurable_cumulative_map p A τ)]
  simp_rw [exp_neg_sum_add]
  rw [lintegral_prod_mul
    (f := fun x : κ ⊕ κ → ℝ ↦ ENNReal.ofReal (exp (-∑ i, a i * halfSquares p A τ x i)))
    (g := fun r : ι → ℝ ↦ ENNReal.ofReal (exp (-∑ i, a i * r i)))
    ((measurable_exp_neg_sum a).comp (continuous_halfSquares_comp p A (f := fun _ ↦ τ)
      (g := fun x ↦ x) continuous_const continuous_id).measurable).aemeasurable
    (measurable_exp_neg_sum a).aemeasurable,
    lintegral_exp_neg_halfSquares p A hτ (fun i ↦ (ha i).le),
    lintegral_exp_neg_orthantFaceMeasure ∅ ha,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (sqrt_nonneg _))]
  simp

omit [DecidableEq ι] [DecidableEq κ] in
theorem integrable_exp_neg_halfSquares(p : ι → Prop) [DecidablePred p] (A : Matrix ι κ ℝ)
    (τ : ℝ) {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) :
    Integrable (fun x : κ ⊕ κ → ℝ ↦ exp (-∑ i, a i * halfSquares p A τ x i))
      (Measure.pi fun _ : κ ⊕ κ ↦ gaussianReal 0 1) := by
  have hm : Measurable fun x : κ ⊕ κ → ℝ ↦ exp (-∑ i, a i * halfSquares p A τ x i) := by
    have : Continuous fun x : κ ⊕ κ → ℝ ↦ halfSquares p A τ x :=
      continuous_halfSquares_comp p A (f := fun _ ↦ τ) (g := fun x ↦ x) continuous_const
        continuous_id
    exact (continuous_exp.comp (continuous_finsetSum _ fun i _ ↦
      continuous_const.mul ((continuous_apply i).comp this)).neg).measurable
  have hb : ∀ x : κ ⊕ κ → ℝ, ‖exp (-∑ i, a i * halfSquares p A τ x i)‖ ≤ 1 := by
    intro x
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_le_one_iff, neg_nonpos]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (ha i) (halfSquares_nonneg p A τ x i)
  exact (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable (ae_of_all _ hb)

theorem lintegral_exp_neg_sum_halfSquares (p : ι → Prop) [DecidablePred p] (A : Matrix ι κ ℝ)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) :
    ∫⁻ y, ENNReal.ofReal (exp (-∑ i, a i * (∑ m, halfSquares p A τ (y m)) i))
        ∂(Measure.pi fun _ : Fin 3 ↦ Measure.pi fun _ : κ ⊕ κ ↦ gaussianReal 0 1) =
      ENNReal.ofReal
        ((√(det (1 + diagonal a * scaleOffDiagonalBlocks p τ (A * Aᵀ))))⁻¹ ^ 3) := by
  have hprod : ∀ y : Fin 3 → κ ⊕ κ → ℝ,
      exp (-∑ i, a i * (∑ m, halfSquares p A τ (y m)) i) =
        ∏ m, exp (-∑ i, a i * halfSquares p A τ (y m) i) := by
    intro y
    rw [← exp_sum]
    congr 1
    simp only [Finset.sum_apply, Finset.mul_sum, Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
  simp_rw [hprod]
  have hint : Integrable (fun y : Fin 3 → κ ⊕ κ → ℝ ↦
      ∏ m, exp (-∑ i, a i * halfSquares p A τ (y m) i))
      (Measure.pi fun _ : Fin 3 ↦ Measure.pi fun _ : κ ⊕ κ ↦ gaussianReal 0 1) :=
    Integrable.fintype_prod (f := fun _ x ↦ exp (-∑ i, a i * halfSquares p A τ x i))
      fun _ ↦ integrable_exp_neg_halfSquares p A τ ha
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun y ↦ Finset.prod_nonneg fun m _ ↦ (exp_pos _).le),
    integral_fintype_prod_eq_prod (f := fun _ x ↦ exp (-∑ i, a i * halfSquares p A τ x i))]
  congr 1
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  simpa [halfSquares] using integral_exp_neg_coupling p A hτ ha

omit [DecidableEq κ] in
theorem integrableOn_correction_density(p : ι → Prop) [DecidablePred p] (A : Matrix ι κ ℝ)
    (s : Finset ι) {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) :
    IntegrableOn (fun τ ↦ -deriv (principalMinor p (A * Aᵀ) s) τ / 2 *
      (√(det (1 + diagonal a * scaleOffDiagonalBlocks p τ (A * Aᵀ))))⁻¹ ^ 3) (Ioo 0 1) := by
  have hc2 : ContinuousOn
      (fun τ ↦ (√(det (1 + diagonal a * scaleOffDiagonalBlocks p τ (A * Aᵀ))))⁻¹)
      (Icc 0 1) :=
    ((continuous_det_coupling p (A * Aᵀ) a).sqrt.continuousOn).inv₀ fun τ hτ ↦
      (sqrt_pos.mpr (by linarith [one_le_det_coupling p A hτ ha])).ne'
  have hc1 : Continuous fun τ ↦ -deriv (principalMinor p (A * Aᵀ) s) τ / 2 :=
    ((contDiff_principalMinor p (A * Aᵀ) s).continuous_deriv le_rfl).neg.div_const 2
  exact ((hc1.continuousOn.mul (hc2.pow 3)).integrableOn_Icc).mono_set Ioo_subset_Icc_self

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
theorem posSemidef_mul_transpose (A : Matrix ι κ ℝ) : (A * Aᵀ).PosSemidef := by
  simpa using posSemidef_self_mul_conjTranspose A

omit [DecidableEq κ] in
theorem correction_density_nonneg(p : ι → Prop) [DecidablePred p] (A : Matrix ι κ ℝ)
    (s : Finset ι) (a : ι → ℝ) {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    0 ≤ -deriv (principalMinor p (A * Aᵀ) s) τ / 2 *
      (√(det (1 + diagonal a * scaleOffDiagonalBlocks p τ (A * Aᵀ))))⁻¹ ^ 3 := by
  have h := deriv_principalMinor_nonpos p (posSemidef_mul_transpose A) s hτ
  exact mul_nonneg (by linarith) (pow_nonneg (inv_nonneg.mpr (sqrt_nonneg _)) 3)

theorem lintegral_exp_neg_correctionMeasure (p : ι → Prop) [DecidablePred p]
    (A : Matrix ι κ ℝ) (s : Finset ι) {a : ι → ℝ} (ha : ∀ i, 0 < a i) :
    ∫⁻ t, ENNReal.ofReal (exp (-∑ i, a i * t i)) ∂correctionMeasure p A s =
      ENNReal.ofReal (∫ τ in Ioo (0 : ℝ) 1, -deriv (principalMinor p (A * Aᵀ) s) τ / 2 *
        (√(det (1 + diagonal a * scaleOffDiagonalBlocks p τ (A * Aᵀ))))⁻¹ ^ 3) *
      ENNReal.ofReal (∏ i, if i ∈ s then 1 else (a i)⁻¹) := by
  have hinner : ∀ τ ∈ Icc (0 : ℝ) 1,
      ∫⁻ yr, ENNReal.ofReal (exp (-∑ i, a i * ((∑ m, halfSquares p A τ (yr.1 m)) + yr.2) i))
          ∂((Measure.pi fun _ : Fin 3 ↦ Measure.pi fun _ : κ ⊕ κ ↦ gaussianReal 0 1).prod
            (orthantFaceMeasure s)) =
        ENNReal.ofReal
          ((√(det (1 + diagonal a * scaleOffDiagonalBlocks p τ (A * Aᵀ))))⁻¹ ^ 3) *
          ENNReal.ofReal (∏ i, if i ∈ s then 1 else (a i)⁻¹) := by
    intro τ hτ
    have hmeas : Measurable fun y : Fin 3 → κ ⊕ κ → ℝ ↦ ∑ m, halfSquares p A τ (y m) := by
      have hc : Continuous fun y : Fin 3 → κ ⊕ κ → ℝ ↦ ∑ m, halfSquares p A τ (y m) :=
        continuous_finsetSum _ fun m _ ↦ continuous_halfSquares_comp p A (f := fun _ ↦ τ)
          (g := fun y : Fin 3 → κ ⊕ κ → ℝ ↦ y m) continuous_const (continuous_apply m)
      exact hc.measurable
    simp_rw [exp_neg_sum_add]
    rw [lintegral_prod_mul
      (f := fun y : Fin 3 → κ ⊕ κ → ℝ ↦
        ENNReal.ofReal (exp (-∑ i, a i * (∑ m, halfSquares p A τ (y m)) i)))
      (g := fun r : ι → ℝ ↦ ENNReal.ofReal (exp (-∑ i, a i * r i)))
      ((measurable_exp_neg_sum a).comp hmeas).aemeasurable
      (measurable_exp_neg_sum a).aemeasurable,
      lintegral_exp_neg_sum_halfSquares p A hτ (fun i ↦ (ha i).le),
      lintegral_exp_neg_orthantFaceMeasure s ha]
  have hF : Measurable fun q : ℝ × ((Fin 3 → κ ⊕ κ → ℝ) × (ι → ℝ)) ↦
      ENNReal.ofReal (exp (-∑ i, a i * ((∑ m, halfSquares p A q.1 (q.2.1 m)) + q.2.2) i)) :=
    (measurable_exp_neg_sum a).comp (measurable_correction_map p A)
  have hdens : Measurable fun τ : ℝ ↦
      ENNReal.ofReal (-deriv (principalMinor p (A * Aᵀ) s) τ / 2) :=
    ENNReal.measurable_ofReal.comp ((measurable_deriv _).neg.div_const 2)
  rw [correctionMeasure, lintegral_map (measurable_exp_neg_sum a)
    (measurable_correction_map p A), lintegral_prod _ hF.aemeasurable]
  dsimp only
  rw [lintegral_withDensity_eq_lintegral_mul _ hdens hF.lintegral_prod_right']
  have hcongr : ∫⁻ τ in Ioo (0 : ℝ) 1,
      ((fun τ ↦ ENNReal.ofReal (-deriv (principalMinor p (A * Aᵀ) s) τ / 2)) *
        fun τ ↦ ∫⁻ yr, ENNReal.ofReal
          (exp (-∑ i, a i * ((∑ m, halfSquares p A τ (yr.1 m)) + yr.2) i))
          ∂((Measure.pi fun _ : Fin 3 ↦ Measure.pi fun _ : κ ⊕ κ ↦ gaussianReal 0 1).prod
            (orthantFaceMeasure s))) τ =
      ∫⁻ τ in Ioo (0 : ℝ) 1,
        ENNReal.ofReal (-deriv (principalMinor p (A * Aᵀ) s) τ / 2 *
          (√(det (1 + diagonal a * scaleOffDiagonalBlocks p τ (A * Aᵀ))))⁻¹ ^ 3) *
        ENNReal.ofReal (∏ i, if i ∈ s then 1 else (a i)⁻¹) := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
    have h := deriv_principalMinor_nonpos p (posSemidef_mul_transpose A) s hτ
    simp only [Pi.mul_apply]
    rw [hinner τ (Ioo_subset_Icc_self hτ), ← mul_assoc, ENNReal.ofReal_mul (by linarith)]
  rw [hcongr, lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
    ofReal_integral_eq_lintegral_ofReal (integrableOn_correction_density p A s
      (fun i ↦ (ha i).le)) ((ae_restrict_mem measurableSet_Ioo).mono fun τ hτ ↦
        correction_density_nonneg p A s a hτ)]

end B0142
