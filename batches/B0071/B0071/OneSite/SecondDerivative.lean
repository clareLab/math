module

public import B0071.OneSite.Hessian

@[expose] public section

namespace B0071

open MeasureTheory ProbabilityTheory Real Set Filter Topology

noncomputable def hessianMin (k : ℕ) : ℝ := min (hessianRadial k) (hessianTangent k)

theorem hessianMin_pos (k : ℕ) : 0 < hessianMin k :=
  lt_min (hessianRadial_pos k) (hessianTangent_pos k)

theorem segmentValueDeriv2_zero_le (k : ℕ) (δ : ℝ) (η : Fin (k + 1) → ℝ) :
    segmentValueDeriv2 (expectedMaxAbs (k + 2)) δ η 0 ≤
      -(hessianMin k * (δ ^ 2 + ∑ j, η j ^ 2)) := by
  rw [segmentValueDeriv2_zero]
  have h1 : hessianMin k ≤ hessianRadial k := min_le_left _ _
  have h2 : hessianMin k ≤ hessianTangent k := min_le_right _ _
  have hB : 0 ≤ ∑ j, η j ^ 2 := sum_sq_nonneg _
  nlinarith [sq_nonneg δ]

theorem segmentValueDeriv2_smul (m δ c t : ℝ) {k : ℕ} (η : Fin (k + 1) → ℝ) :
    segmentValueDeriv2 m (c * δ) (fun j ↦ c * η j) t =
      c ^ 2 * segmentValueDeriv2 m δ η (t * c) := by
  unfold segmentValueDeriv2
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun U ↦ ?_)
  have e1 : ∑ j, (c * η j) ^ 2 = c ^ 2 * ∑ j, η j ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have e2 : ∑ j, c * η j * U j = c * ∑ j, η j * U j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp only
  rw [e1, e2, segmentTermDeriv2_smul]

theorem isCompact_sphere_sq (k : ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    IsCompact {e : ℝ × (Fin (k + 1) → ℝ) | e.1 ^ 2 + ∑ j, e.2 j ^ 2 = ρ ^ 2} := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_eq (by fun_prop) continuous_const) ?_
  refine isBounded_iff_forall_norm_le.2 ⟨ρ, fun e he ↦ ?_⟩
  have he : e.1 ^ 2 + ∑ j, e.2 j ^ 2 = ρ ^ 2 := he
  have hB : 0 ≤ ∑ j, e.2 j ^ 2 := sum_sq_nonneg _
  rw [norm_prod_le_iff]
  have habs : ∀ a : ℝ, a ^ 2 ≤ ρ ^ 2 → |a| ≤ ρ := fun a ha ↦ by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hρ]
    exact Real.sqrt_le_sqrt ha
  constructor
  · rw [Real.norm_eq_abs]
    exact habs _ (by nlinarith)
  · refine (pi_norm_le_iff_of_nonneg hρ).2 fun j ↦ ?_
    rw [Real.norm_eq_abs]
    have hj := Finset.single_le_sum (fun i _ ↦ sq_nonneg (e.2 i)) (Finset.mem_univ j)
    exact habs _ (by nlinarith [sq_nonneg e.1])

theorem continuousAt_segmentTermDeriv2 {m : ℝ} (hm : 0 < m) {k : ℕ} (R : ℝ) (U : Fin (k + 1) → ℝ)
    (e₀ : ℝ × (Fin (k + 1) → ℝ)) :
    ContinuousAt (fun q : ℝ × (ℝ × (Fin (k + 1) → ℝ)) ↦
      segmentTermDeriv2 m q.2.1 (∑ j, q.2.2 j ^ 2) q.1 R (∑ j, q.2.2 j * U j)) (0, e₀) := by
  have hden : ContinuousAt (fun q : ℝ × (ℝ × (Fin (k + 1) → ℝ)) ↦ m + q.1 * q.2.1) (0, e₀) := by
    fun_prop
  have hne : m + ((0 : ℝ), e₀).1 * ((0 : ℝ), e₀).2.1 ≠ 0 := by simp [hm.ne']
  have hnum : ContinuousAt (fun q : ℝ × (ℝ × (Fin (k + 1) → ℝ)) ↦
      segmentNumerator m q.2.1 (∑ j, q.2.2 j ^ 2) q.1 R (∑ j, q.2.2 j * U j)) (0, e₀) := by
    unfold segmentNumerator
    fun_prop
  have hw : ContinuousAt (fun q : ℝ × (ℝ × (Fin (k + 1) → ℝ)) ↦
      segmentRatio m q.2.1 (∑ j, q.2.2 j ^ 2) q.1 R (∑ j, q.2.2 j * U j)) (0, e₀) :=
    hnum.div hden hne
  have hB : ContinuousAt (fun q : ℝ × (ℝ × (Fin (k + 1) → ℝ)) ↦ ∑ j, q.2.2 j ^ 2) (0, e₀) := by
    fun_prop
  have hA : ContinuousAt (fun q : ℝ × (ℝ × (Fin (k + 1) → ℝ)) ↦ ∑ j, q.2.2 j * U j) (0, e₀) := by
    fun_prop
  have hδ : ContinuousAt (fun q : ℝ × (ℝ × (Fin (k + 1) → ℝ)) ↦ q.2.1) (0, e₀) := by fun_prop
  have hs : ContinuousAt (fun q : ℝ × (ℝ × (Fin (k + 1) → ℝ)) ↦ q.1) (0, e₀) := by fun_prop
  unfold segmentTermDeriv2
  exact (((continuous_normalCdf.continuousAt.comp hw).neg).mul ((hδ.pow 2).add hB)).add
    (((continuous_phi.continuousAt.comp hw).div hden hne).mul
      ((((hw.add hden).mul hδ).sub (hA.sub (hs.mul hB))).pow 2))

theorem integrable_segmentValueDeriv2_bound {m : ℝ} (hm : 0 < m) (k : ℕ) :
    Integrable (fun U : Fin (k + 1) → ℝ ↦ (m ^ 2 / 8 + 2 * segmentSlopeBound m ^ 2 / m) *
      (1 + maxAbs U + (m ^ 2 / 16 + ∑ i, U i ^ 2) / 2) ^ 2) (gaussianPi (k + 1)) := by
  have hmeas : Measurable fun U : Fin (k + 1) → ℝ ↦
      (m ^ 2 / 8 + 2 * segmentSlopeBound m ^ 2 / m) *
        (1 + maxAbs U + (m ^ 2 / 16 + ∑ i, U i ^ 2) / 2) ^ 2 := by fun_prop
  refine integrable_of_abs_le hmeas.aestronglyMeasurable
    ((m ^ 2 / 8 + 2 * segmentSlopeBound m ^ 2 / m) * (2 + m ^ 2) ^ 2) 2 fun U ↦ ?_
  have h1 := maxAbs_le_one_add_sum U
  have h0 := maxAbs_nonneg U
  have hS : 0 ≤ ∑ i, U i ^ 2 := sum_sq_nonneg _
  have hK : 0 ≤ m ^ 2 / 8 + 2 * segmentSlopeBound m ^ 2 / m := by positivity
  have h2 : 0 ≤ 1 + maxAbs U + (m ^ 2 / 16 + ∑ i, U i ^ 2) / 2 := by positivity
  have h3 : 1 + maxAbs U + (m ^ 2 / 16 + ∑ i, U i ^ 2) / 2 ≤
      (2 + m ^ 2) * (1 + ∑ i, U i ^ 2) := by nlinarith [sq_nonneg m]
  rw [abs_of_nonneg (by positivity), mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h2 h3 2) hK

theorem norm_segmentTermDeriv2_le_bound {m : ℝ} (hm : 0 < m) {k : ℕ}
    {q : ℝ × (ℝ × (Fin (k + 1) → ℝ))} (hq1 : |q.1| < 2)
    (hq2 : q.2.1 ^ 2 + ∑ j, q.2.2 j ^ 2 < m ^ 2 / 16) (U : Fin (k + 1) → ℝ) :
    ‖segmentTermDeriv2 m q.2.1 (∑ j, q.2.2 j ^ 2) q.1 (maxAbs U) (∑ j, q.2.2 j * U j)‖ ≤
      (m ^ 2 / 8 + 2 * segmentSlopeBound m ^ 2 / m) *
        (1 + maxAbs U + (m ^ 2 / 16 + ∑ i, U i ^ 2) / 2) ^ 2 := by
  have hB0 : 0 ≤ ∑ j, q.2.2 j ^ 2 := sum_sq_nonneg _
  have hδ : |q.2.1| ≤ m / 4 := by
    rw [← abs_of_pos (by positivity : 0 < m / 4)]
    exact sq_le_sq.1 (by nlinarith)
  have h := abs_segmentTermDeriv2_le (A := ∑ j, q.2.2 j * U j) hm hδ hB0
    (by nlinarith [sq_nonneg q.2.1])
    hq1.le (maxAbs_nonneg U)
  have hA := abs_sum_mul_le q.2.2 U
  have hA2 : 1 + maxAbs U + |∑ j, q.2.2 j * U j| ≤
      1 + maxAbs U + (m ^ 2 / 16 + ∑ i, U i ^ 2) / 2 := by nlinarith [sq_nonneg q.2.1]
  have hG : 0 ≤ 1 + maxAbs U + |∑ j, q.2.2 j * U j| := by
    have := maxAbs_nonneg U
    positivity
  rw [Real.norm_eq_abs]
  exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hG hA2 2) (by positivity))

theorem mem_nhds_of_sq_lt {m : ℝ} {k : ℕ} {e₀ : ℝ × (Fin (k + 1) → ℝ)}
    (he : e₀.1 ^ 2 + ∑ j, e₀.2 j ^ 2 < m ^ 2 / 16) :
    {q : ℝ × (ℝ × (Fin (k + 1) → ℝ)) | |q.1| < 2 ∧
      q.2.1 ^ 2 + ∑ j, q.2.2 j ^ 2 < m ^ 2 / 16} ∈ 𝓝 ((0 : ℝ), e₀) := by
  refine IsOpen.mem_nhds ?_ ⟨by simp, he⟩
  exact (isOpen_lt (f := fun q : ℝ × (ℝ × (Fin (k + 1) → ℝ)) ↦ |q.1|) (g := fun _ ↦ (2 : ℝ))
    (by fun_prop) continuous_const).inter (isOpen_lt
    (f := fun q : ℝ × (ℝ × (Fin (k + 1) → ℝ)) ↦ q.2.1 ^ 2 + ∑ j, q.2.2 j ^ 2)
    (g := fun _ ↦ m ^ 2 / 16) (by fun_prop) continuous_const)

theorem continuousAt_segmentValueDeriv2 {m : ℝ} (hm : 0 < m) {k : ℕ}
    {e₀ : ℝ × (Fin (k + 1) → ℝ)} (he : e₀.1 ^ 2 + ∑ j, e₀.2 j ^ 2 < m ^ 2 / 16) :
    ContinuousAt (fun q : ℝ × (ℝ × (Fin (k + 1) → ℝ)) ↦ segmentValueDeriv2 m q.2.1 q.2.2 q.1)
      (0, e₀) := by
  unfold segmentValueDeriv2
  have hb : ∀ᶠ q in 𝓝 ((0 : ℝ), e₀), ∀ᵐ U ∂gaussianPi (k + 1),
      ‖segmentTermDeriv2 m q.2.1 (∑ j, q.2.2 j ^ 2) q.1 (maxAbs U) (∑ j, q.2.2 j * U j)‖ ≤
        (m ^ 2 / 8 + 2 * segmentSlopeBound m ^ 2 / m) *
          (1 + maxAbs U + (m ^ 2 / 16 + ∑ i, U i ^ 2) / 2) ^ 2 := by
    filter_upwards [mem_nhds_of_sq_lt he] with q hq
    exact ae_of_all _ fun U ↦ norm_segmentTermDeriv2_le_bound hm hq.1 hq.2 U
  exact continuousAt_of_dominated
    (F := fun (q : ℝ × (ℝ × (Fin (k + 1) → ℝ))) (U : Fin (k + 1) → ℝ) ↦
      segmentTermDeriv2 m q.2.1 (∑ j, q.2.2 j ^ 2) q.1 (maxAbs U) (∑ j, q.2.2 j * U j))
    (Eventually.of_forall fun q ↦ (measurable_segmentTermDeriv2 _ _ _ _ _).aestronglyMeasurable)
    hb (integrable_segmentValueDeriv2_bound hm k)
    (ae_of_all _ fun U ↦ continuousAt_segmentTermDeriv2 hm _ U e₀)

end B0071
