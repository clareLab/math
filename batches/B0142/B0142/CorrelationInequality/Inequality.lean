module

public import B0142.CorrelationInequality.Boxes

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory Real Matrix Set Filter Topology
open scoped ENNReal

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem prod_mem_mul_prod_inv (s : Finset ι) {a : ι → ℝ} (ha : ∀ i, a i ≠ 0) :
    (∏ i ∈ s, a i) * ∏ i, (a i)⁻¹ = ∏ i, if i ∈ s then 1 else (a i)⁻¹ := by
  rw [← Fintype.prod_ite_mem s a, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  split_ifs
  · exact mul_inv_cancel₀ (ha i)
  · exact one_mul _

omit [DecidableEq κ] in
theorem setIntegral_correction_nonneg (p : ι → Prop) [DecidablePred p] (A : Matrix ι κ ℝ)
    (s : Finset ι) (a : ι → ℝ) :
    0 ≤ ∫ τ in Ioo (0 : ℝ) 1, -deriv (principalMinor p (A * Aᵀ) s) τ / 2 *
      (√(det (1 + diagonal a * scaleOffDiagonalBlocks p τ (A * Aᵀ))))⁻¹ ^ 3 :=
  setIntegral_nonneg measurableSet_Ioo fun _ hτ ↦ correction_density_nonneg p A s a hτ

omit [DecidableEq κ] in
theorem inv_sqrt_det_identity (p : ι → Prop) [DecidablePred p] (A : Matrix ι κ ℝ)
    {a : ι → ℝ} (ha : ∀ i, 0 < a i) :
    (√(det (1 + diagonal a * scaleOffDiagonalBlocks p 1 (A * Aᵀ))))⁻¹ * ∏ i, (a i)⁻¹ =
      (√(det (1 + diagonal a * scaleOffDiagonalBlocks p 0 (A * Aᵀ))))⁻¹ * ∏ i, (a i)⁻¹ +
        ∑ s : Finset ι, (∫ τ in Ioo (0 : ℝ) 1, -deriv (principalMinor p (A * Aᵀ) s) τ / 2 *
          (√(det (1 + diagonal a * scaleOffDiagonalBlocks p τ (A * Aᵀ))))⁻¹ ^ 3) *
          ∏ i, if i ∈ s then 1 else (a i)⁻¹ := by
  have h := inv_sqrt_det_coupling_sub p A (fun i ↦ (ha i).le)
  have hsum : ∫ τ in Ioo (0 : ℝ) 1,
      (∑ s : Finset ι, (∏ i ∈ s, a i) * -deriv (principalMinor p (A * Aᵀ) s) τ) *
        (√(det (1 + diagonal a * scaleOffDiagonalBlocks p τ (A * Aᵀ))))⁻¹ ^ 3 / 2 =
      ∑ s : Finset ι, (∏ i ∈ s, a i) * ∫ τ in Ioo (0 : ℝ) 1,
        -deriv (principalMinor p (A * Aᵀ) s) τ / 2 *
          (√(det (1 + diagonal a * scaleOffDiagonalBlocks p τ (A * Aᵀ))))⁻¹ ^ 3 := by
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum _ fun s _ ↦
      (integrableOn_correction_density p A s (fun i ↦ (ha i).le)).const_mul _]
    refine setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ ?_
    rw [Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    ring
  simp_rw [← integral_const_mul] at hsum
  rw [hsum] at h
  have e : ∀ s : Finset ι, (∫ τ in Ioo (0 : ℝ) 1, -deriv (principalMinor p (A * Aᵀ) s) τ / 2 *
      (√(det (1 + diagonal a * scaleOffDiagonalBlocks p τ (A * Aᵀ))))⁻¹ ^ 3) *
      ∏ i, (if i ∈ s then 1 else (a i)⁻¹) =
      (∫ τ in Ioo (0 : ℝ) 1, (∏ i ∈ s, a i) * (-deriv (principalMinor p (A * Aᵀ) s) τ / 2 *
        (√(det (1 + diagonal a * scaleOffDiagonalBlocks p τ (A * Aᵀ))))⁻¹ ^ 3)) *
        ∏ i, (a i)⁻¹ := by
    intro s
    rw [integral_const_mul, ← prod_mem_mul_prod_inv s (fun i ↦ (ha i).ne')]
    ring
  simp_rw [e, ← Finset.sum_mul, ← h]
  ring

omit [DecidableEq ι] in
theorem measurableSet_orthant : MeasurableSet {t : ι → ℝ | ∀ i, 0 ≤ t i} := by
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i ↦ measurableSet_le measurable_const (measurable_pi_apply i)

omit [DecidableEq κ] in
theorem ae_nonneg_cumulativeMeasure (p : ι → Prop) [DecidablePred p] (A : Matrix ι κ ℝ)
    (τ : ℝ) : ∀ᵐ t ∂cumulativeMeasure p A τ, ∀ i, 0 ≤ t i := by
  rw [cumulativeMeasure, ae_map_iff (measurable_cumulative_map p A τ).aemeasurable
    measurableSet_orthant]
  refine (Measure.quasiMeasurePreserving_snd.ae (ae_nonneg_orthantFaceMeasure ∅)).mono ?_
  intro q hq i
  exact add_nonneg (halfSquares_nonneg p A τ q.1 i) (hq i)

omit [DecidableEq κ] in
theorem ae_nonneg_correctionMeasure (p : ι → Prop) [DecidablePred p] (A : Matrix ι κ ℝ)
    (s : Finset ι) : ∀ᵐ t ∂correctionMeasure p A s, ∀ i, 0 ≤ t i := by
  rw [correctionMeasure, ae_map_iff (measurable_correction_map p A).aemeasurable
    measurableSet_orthant]
  refine (Measure.quasiMeasurePreserving_snd.ae
    (Measure.quasiMeasurePreserving_snd.ae (ae_nonneg_orthantFaceMeasure s))).mono ?_
  intro q hq i
  rw [Pi.add_apply, Finset.sum_apply]
  exact add_nonneg (Finset.sum_nonneg fun m _ ↦ halfSquares_nonneg p A q.1 (q.2.1 m) i) (hq i)

theorem cumulativeMeasure_one_eq (p : ι → Prop) [DecidablePred p] (A : Matrix ι κ ℝ) :
    cumulativeMeasure p A 1 =
      cumulativeMeasure p A 0 + Measure.sum fun s : Finset ι ↦ correctionMeasure p A s := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  refine ext_of_lintegral_exp_eq (ae_nonneg_cumulativeMeasure p A 1) ?_ ?_ ?_
  · rw [ae_add_measure_iff, Measure.ae_sum_iff]
    exact ⟨ae_nonneg_cumulativeMeasure p A 0, fun s ↦ ae_nonneg_correctionMeasure p A s⟩
  · have h := lintegral_exp_neg_cumulativeMeasure p A h1 (a := fun _ ↦ 1) (fun _ ↦ one_pos)
    simp only [one_mul] at h
    rw [h]
    exact ENNReal.ofReal_lt_top
  · intro a ha
    have ha' : ∀ i, 0 < a i := fun i ↦ lt_of_lt_of_le one_pos (ha i)
    rw [lintegral_add_measure, lintegral_sum_measure, tsum_fintype,
      lintegral_exp_neg_cumulativeMeasure p A h1 ha',
      lintegral_exp_neg_cumulativeMeasure p A h0 ha']
    simp_rw [lintegral_exp_neg_correctionMeasure p A _ ha']
    have hP : 0 ≤ ∏ i, (a i)⁻¹ := Finset.prod_nonneg fun i _ ↦ (inv_pos.mpr (ha' i)).le
    have hQ : ∀ s : Finset ι, 0 ≤ ∏ i, (if i ∈ s then (1 : ℝ) else (a i)⁻¹) := fun s ↦
      Finset.prod_nonneg fun i _ ↦ by
        split_ifs
        · exact zero_le_one
        · exact (inv_pos.mpr (ha' i)).le
    rw [inv_sqrt_det_identity p A ha', ENNReal.ofReal_add
      (mul_nonneg (inv_nonneg.mpr (sqrt_nonneg _)) hP)
      (Finset.sum_nonneg fun s _ ↦ mul_nonneg (setIntegral_correction_nonneg p A s a) (hQ s)),
      ENNReal.ofReal_sum_of_nonneg fun s _ ↦
        mul_nonneg (setIntegral_correction_nonneg p A s a) (hQ s)]
    congr 1
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [ENNReal.ofReal_mul (setIntegral_correction_nonneg p A s a)]

noncomputable def boxProbability (p : ι → Prop) [DecidablePred p] (A : Matrix ι κ ℝ) (τ : ℝ)
    (t : ι → ℝ) : ℝ≥0∞ :=
  (Measure.pi fun _ : κ ⊕ κ ↦ gaussianReal 0 1) {x | ∀ i, halfSquares p A τ x i ≤ t i}

omit [DecidableEq ι] [DecidableEq κ] in
theorem measurableSet_halfSquares_le(p : ι → Prop) [DecidablePred p] (A : Matrix ι κ ℝ)
    (τ : ℝ) (t : ι → ℝ) : MeasurableSet {x : κ ⊕ κ → ℝ | ∀ i, halfSquares p A τ x i ≤ t i} := by
  have hc : Continuous fun x : κ ⊕ κ → ℝ ↦ halfSquares p A τ x :=
    continuous_halfSquares_comp p A (f := fun _ ↦ τ) (g := fun x ↦ x) continuous_const
      continuous_id
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i ↦
    measurableSet_le ((measurable_pi_apply i).comp hc.measurable) measurable_const

theorem volume_Ici_Ioc_le (a ε : ℝ) :
    volume.restrict (Ici (0 : ℝ)) (Ioc a (a + ε)) ≤ ENNReal.ofReal ε := by
  rw [Measure.restrict_apply measurableSet_Ioc]
  calc volume (Ioc a (a + ε) ∩ Ici 0) ≤ volume (Ioc a (a + ε)) :=
        measure_mono inter_subset_left
    _ = ENNReal.ofReal ε := by rw [Real.volume_Ioc]; ring_nf

theorem volume_Ici_Ioc_of_nonneg {a : ℝ} (ha : 0 ≤ a) (ε : ℝ) :
    volume.restrict (Ici (0 : ℝ)) (Ioc a (a + ε)) = ENNReal.ofReal ε := by
  have hsub : Ioc a (a + ε) ∩ Ici 0 = Ioc a (a + ε) :=
    inter_eq_left.mpr fun x (hx : x ∈ Ioc a (a + ε)) ↦
      (show (0 : ℝ) ≤ x from le_of_lt (lt_of_le_of_lt ha (Set.mem_Ioc.mp hx).1))
  rw [Measure.restrict_apply measurableSet_Ioc, hsub, Real.volume_Ioc]
  ring_nf

theorem volume_Ici_Ioc_of_neg {a ε : ℝ} (h : a + ε < 0) :
    volume.restrict (Ici (0 : ℝ)) (Ioc a (a + ε)) = 0 := by
  have hempty : Ioc a (a + ε) ∩ Ici 0 = ∅ := by
    ext x
    constructor
    · rintro ⟨⟨_, h2⟩, h3⟩
      have h3' : (0 : ℝ) ≤ x := h3
      exfalso
      linarith
    · intro hx
      exact absurd hx (Set.notMem_empty x)
  rw [Measure.restrict_apply measurableSet_Ioc, hempty, measure_empty]

omit [DecidableEq κ] in
theorem cumulativeMeasure_box (p : ι → Prop) [DecidablePred p] (A : Matrix ι κ ℝ) (τ : ℝ)
    (t : ι → ℝ) (ε : ℝ) :
    ENNReal.ofReal ε ^ Fintype.card ι * boxProbability p A τ t ≤
        cumulativeMeasure p A τ (Set.univ.pi fun i ↦ Ioc (t i) (t i + ε)) ∧
      cumulativeMeasure p A τ (Set.univ.pi fun i ↦ Ioc (t i) (t i + ε)) ≤
        ENNReal.ofReal ε ^ Fintype.card ι * boxProbability p A τ (fun i ↦ t i + ε) := by
  have hQ : MeasurableSet (Set.univ.pi fun i ↦ Ioc (t i) (t i + ε)) :=
    MeasurableSet.univ_pi fun i ↦ measurableSet_Ioc
  have hmap := measurable_cumulative_map p A τ
  have hfiber : ∀ x : κ ⊕ κ → ℝ, Prod.mk x ⁻¹'
      ((fun q : (κ ⊕ κ → ℝ) × (ι → ℝ) ↦ halfSquares p A τ q.1 + q.2) ⁻¹'
        Set.univ.pi fun i ↦ Ioc (t i) (t i + ε)) =
      Set.univ.pi fun i ↦
        Ioc (t i - halfSquares p A τ x i) (t i - halfSquares p A τ x i + ε) := by
    intro x
    ext r
    simp only [Set.mem_preimage, Set.mem_univ_pi, Pi.add_apply, Set.mem_Ioc]
    refine forall_congr' fun i ↦ ?_
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  have hface : ∀ x : κ ⊕ κ → ℝ, orthantFaceMeasure ∅ (Set.univ.pi fun i ↦
      Ioc (t i - halfSquares p A τ x i) (t i - halfSquares p A τ x i + ε)) =
      ∏ i, volume.restrict (Ici (0 : ℝ))
        (Ioc (t i - halfSquares p A τ x i) (t i - halfSquares p A τ x i + ε)) := by
    intro x
    rw [orthantFaceMeasure, Measure.pi_pi]
    simp
  have heq : cumulativeMeasure p A τ (Set.univ.pi fun i ↦ Ioc (t i) (t i + ε)) =
      ∫⁻ x, ∏ i, volume.restrict (Ici (0 : ℝ))
        (Ioc (t i - halfSquares p A τ x i) (t i - halfSquares p A τ x i + ε))
        ∂(Measure.pi fun _ : κ ⊕ κ ↦ gaussianReal 0 1) := by
    rw [cumulativeMeasure, Measure.map_apply hmap hQ, Measure.prod_apply (hmap hQ)]
    simp_rw [hfiber, hface]
  rw [heq]
  constructor
  · rw [boxProbability, ← lintegral_indicator_const (measurableSet_halfSquares_le p A τ t)]
    refine lintegral_mono fun x ↦ ?_
    by_cases hx : x ∈ {x : κ ⊕ κ → ℝ | ∀ i, halfSquares p A τ x i ≤ t i}
    · rw [indicator_of_mem hx]
      rw [Finset.prod_congr rfl fun i _ ↦ volume_Ici_Ioc_of_nonneg (sub_nonneg.mpr (hx i)) ε,
        Finset.prod_const, Finset.card_univ]
    · rw [indicator_of_notMem hx]
      exact zero_le
  · rw [boxProbability, ← lintegral_indicator_const
      (measurableSet_halfSquares_le p A τ (fun i ↦ t i + ε))]
    refine lintegral_mono fun x ↦ ?_
    by_cases hx : x ∈ {x : κ ⊕ κ → ℝ | ∀ i, halfSquares p A τ x i ≤ t i + ε}
    · rw [indicator_of_mem hx]
      calc ∏ i, volume.restrict (Ici (0 : ℝ))
            (Ioc (t i - halfSquares p A τ x i) (t i - halfSquares p A τ x i + ε)) ≤
          ∏ _i : ι, ENNReal.ofReal ε :=
            Finset.prod_le_prod fun i _ ↦ volume_Ici_Ioc_le _ ε
        _ = ENNReal.ofReal ε ^ Fintype.card ι := by rw [Finset.prod_const, Finset.card_univ]
    · rw [indicator_of_notMem hx]
      simp only [Set.mem_ofPred_eq, not_forall, not_le] at hx
      obtain ⟨i, hi⟩ := hx
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (volume_Ici_Ioc_of_neg (by linarith))]

theorem boxProbability_zero_le_one (p : ι → Prop) [DecidablePred p] (A : Matrix ι κ ℝ)
    (t : ι → ℝ) : boxProbability p A 0 t ≤ boxProbability p A 1 t := by
  have hstep : ∀ n : ℕ, boxProbability p A 0 t ≤
      boxProbability p A 1 (fun i ↦ t i + 1 / ((n : ℝ) + 1)) := by
    intro n
    have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have h0 := (cumulativeMeasure_box p A 0 t (1 / ((n : ℝ) + 1))).1
    have h1 := (cumulativeMeasure_box p A 1 t (1 / ((n : ℝ) + 1))).2
    have hle : cumulativeMeasure p A 0
          (Set.univ.pi fun i ↦ Ioc (t i) (t i + 1 / ((n : ℝ) + 1))) ≤
        cumulativeMeasure p A 1 (Set.univ.pi fun i ↦ Ioc (t i) (t i + 1 / ((n : ℝ) + 1))) := by
      rw [cumulativeMeasure_one_eq]
      exact Measure.le_add_right le_rfl _
    have hc0 : ENNReal.ofReal (1 / ((n : ℝ) + 1)) ^ Fintype.card ι ≠ 0 :=
      pow_ne_zero _ (ENNReal.ofReal_pos.mpr hε).ne'
    have hct : ENNReal.ofReal (1 / ((n : ℝ) + 1)) ^ Fintype.card ι ≠ ∞ :=
      ENNReal.pow_ne_top ENNReal.ofReal_ne_top
    exact (ENNReal.mul_le_mul_iff_right hc0 hct).mp (h0.trans (hle.trans h1))
  have hlim : Tendsto (fun n : ℕ ↦ boxProbability p A 1 (fun i ↦ t i + 1 / ((n : ℝ) + 1)))
      atTop (𝓝 (boxProbability p A 1 t)) := by
    have hanti : Antitone fun n : ℕ ↦
        {x : κ ⊕ κ → ℝ | ∀ i, halfSquares p A 1 x i ≤ t i + 1 / ((n : ℝ) + 1)} := by
      intro m n hmn x hx i
      have h := hx i
      have : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := by
        gcongr
      exact le_trans h (by linarith)
    have hinter : (⋂ n : ℕ,
        {x : κ ⊕ κ → ℝ | ∀ i, halfSquares p A 1 x i ≤ t i + 1 / ((n : ℝ) + 1)}) =
        {x | ∀ i, halfSquares p A 1 x i ≤ t i} := by
      ext x
      simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      constructor
      · intro h i
        have ht := (tendsto_one_div_add_atTop_nhds_zero_nat).const_add (t i)
        rw [add_zero] at ht
        exact ge_of_tendsto' ht fun n ↦ h n i
      · intro h n i
        have : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
        linarith [h i]
    have := tendsto_measure_iInter_atTop
      (μ := Measure.pi fun _ : κ ⊕ κ ↦ gaussianReal 0 1)
      (fun n ↦ (measurableSet_halfSquares_le p A 1 _).nullMeasurableSet) hanti
      ⟨0, measure_ne_top _ _⟩
    rw [hinter] at this
    exact this
  exact ge_of_tendsto' hlim hstep

omit [Fintype ι] in
omit [DecidableEq ι] [DecidableEq κ] in
theorem halfSquares_one(p : ι → Prop) [DecidablePred p] (A : Matrix ι κ ℝ)
    (x : κ ⊕ κ → ℝ) (i : ι) :
    halfSquares p A 1 x i = (A *ᵥ fun k ↦ x (Sum.inl k)) i ^ 2 / 2 := by
  simp [halfSquares, couplingMatrix_mulVec]

omit [Fintype ι] in
omit [DecidableEq ι] [DecidableEq κ] in
theorem halfSquares_zero(p : ι → Prop) [DecidablePred p] (A : Matrix ι κ ℝ)
    (x : κ ⊕ κ → ℝ) (i : ι) :
    halfSquares p A 0 x i = (if p i then (A *ᵥ fun k ↦ x (Sum.inl k)) i
      else (A *ᵥ fun k ↦ x (Sum.inr k)) i) ^ 2 / 2 := by
  by_cases h : p i <;> simp [halfSquares, couplingMatrix_mulVec, h]

theorem half_sq_le_half_sq_iff {u c : ℝ} (hc : 0 ≤ c) : u ^ 2 / 2 ≤ c ^ 2 / 2 ↔ |u| ≤ c := by
  rw [div_le_div_iff_of_pos_right two_pos, sq_le_sq, abs_of_nonneg hc]

omit [Fintype ι] in
omit [DecidableEq ι] [DecidableEq κ] in
theorem measurableSet_abs_mulVec_le(A : Matrix ι κ ℝ) (q : ι → Prop) (c : ι → ℝ) :
    MeasurableSet {y : κ → ℝ | ∀ i, q i → |(A *ᵥ y) i| ≤ c i} := by
  have hc : Continuous fun y : κ → ℝ ↦ A *ᵥ y := by
    unfold mulVec dotProduct
    fun_prop
  refine IsClosed.measurableSet ?_
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
    isClosed_le ((continuous_apply i).comp hc).abs continuous_const

theorem gaussian_correlation_boxes (A : Matrix ι κ ℝ) (p : ι → Prop) [DecidablePred p]
    {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i) :
    (Measure.pi fun _ : κ ↦ gaussianReal 0 1) {y | ∀ i, p i → |(A *ᵥ y) i| ≤ c i} *
        (Measure.pi fun _ : κ ↦ gaussianReal 0 1) {y | ∀ i, ¬ p i → |(A *ᵥ y) i| ≤ c i} ≤
      (Measure.pi fun _ : κ ↦ gaussianReal 0 1) {y | ∀ i, |(A *ᵥ y) i| ≤ c i} := by
  set γ := Measure.pi fun _ : κ ↦ gaussianReal 0 1
  have hmp := measurePreserving_sumPiEquivProdPi (fun _ : κ ⊕ κ ↦ gaussianReal 0 1)
  set e := MeasurableEquiv.sumPiEquivProdPi (fun _ : κ ⊕ κ ↦ ℝ)
  set t : ι → ℝ := fun i ↦ c i ^ 2 / 2
  have h0 : boxProbability p A 0 t =
      γ {y | ∀ i, p i → |(A *ᵥ y) i| ≤ c i} * γ {y | ∀ i, ¬ p i → |(A *ᵥ y) i| ≤ c i} := by
    have hset : {x : κ ⊕ κ → ℝ | ∀ i, halfSquares p A 0 x i ≤ t i} =
        e ⁻¹' ({y | ∀ i, p i → |(A *ᵥ y) i| ≤ c i} ×ˢ
          {y | ∀ i, ¬ p i → |(A *ᵥ y) i| ≤ c i}) := by
      ext x
      simp only [mem_ofPred_eq, mem_preimage, mem_prod, halfSquares_zero, t]
      change (∀ i, _) ↔ (∀ i, p i → |(A *ᵥ fun k ↦ x (Sum.inl k)) i| ≤ c i) ∧
        (∀ i, ¬ p i → |(A *ᵥ fun k ↦ x (Sum.inr k)) i| ≤ c i)
      constructor
      · intro h
        refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
        · have := h i
          simp only [hi, ↓reduceIte, half_sq_le_half_sq_iff (hc i)] at this
          exact this
        · have := h i
          simp only [hi, ↓reduceIte, half_sq_le_half_sq_iff (hc i)] at this
          exact this
      · intro h i
        by_cases hi : p i
        · simp only [hi, ↓reduceIte, half_sq_le_half_sq_iff (hc i)]
          exact h.1 i hi
        · simp only [hi, ↓reduceIte, half_sq_le_half_sq_iff (hc i)]
          exact h.2 i hi
    rw [boxProbability, hset, hmp.measure_preimage
      ((measurableSet_abs_mulVec_le A _ c).prod
        (measurableSet_abs_mulVec_le A _ c)).nullMeasurableSet, Measure.prod_prod]
  have h1 : boxProbability p A 1 t = γ {y | ∀ i, |(A *ᵥ y) i| ≤ c i} := by
    have hset : {x : κ ⊕ κ → ℝ | ∀ i, halfSquares p A 1 x i ≤ t i} =
        e ⁻¹' ({y | ∀ i, True → |(A *ᵥ y) i| ≤ c i} ×ˢ univ) := by
      ext x
      simp only [mem_ofPred_eq, mem_preimage, mem_prod, mem_univ, and_true, halfSquares_one, t,
        forall_const]
      change (∀ i, _) ↔ ∀ i, |(A *ᵥ fun k ↦ x (Sum.inl k)) i| ≤ c i
      exact forall_congr' fun i ↦ half_sq_le_half_sq_iff (hc i)
    rw [boxProbability, hset, hmp.measure_preimage
      ((measurableSet_abs_mulVec_le A _ c).prod MeasurableSet.univ).nullMeasurableSet,
      Measure.prod_prod, measure_univ, mul_one]
    simp [γ]
  rw [← h0, ← h1]
  exact boxProbability_zero_le_one p A t

end B0142
