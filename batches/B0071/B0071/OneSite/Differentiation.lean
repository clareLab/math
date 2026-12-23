module

public import B0071.OneSite.Smoothness
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section

namespace B0071

open MeasureTheory ProbabilityTheory Real Set Filter Topology

theorem integrable_segment_majorant {k : ℕ} (η : Fin (k + 1) → ℝ) (j : ℕ) :
    Integrable (fun U : Fin (k + 1) → ℝ ↦ (1 + maxAbs U + |∑ i, η i * U i|) ^ j)
      (gaussianPi (k + 1)) := by
  have hA : Continuous fun U : Fin (k + 1) → ℝ ↦ ∑ i, η i * U i :=
    by fun_prop
  refine integrable_of_abs_le (((measurable_const.add (measurable_maxAbs _)).add
    (continuous_abs.comp hA).measurable).pow_const j).aestronglyMeasurable
    ((3 + ∑ i, η i ^ 2) ^ j) j fun U ↦ ?_
  have h1 := maxAbs_le_one_add_sum U
  have h2 := abs_sum_mul_le η U
  have hB : 0 ≤ ∑ i, η i ^ 2 := sum_sq_nonneg _
  have hS : 0 ≤ ∑ i, U i ^ 2 := sum_sq_nonneg _
  have h3 : 1 + maxAbs U + |∑ i, η i * U i| ≤ (3 + ∑ i, η i ^ 2) * (1 + ∑ i, U i ^ 2) := by
    nlinarith
  have h0 : 0 ≤ 1 + maxAbs U + |∑ i, η i * U i| := by
    have := maxAbs_nonneg U
    positivity
  rw [abs_of_nonneg (pow_nonneg h0 j), ← mul_pow]
  exact pow_le_pow_left₀ h0 h3 j

noncomputable def segmentValue {k : ℕ} (m δ : ℝ) (η : Fin (k + 1) → ℝ) (t : ℝ) : ℝ :=
  ∫ U, segmentTerm m δ (∑ j, η j ^ 2) t (maxAbs U) (∑ j, η j * U j) ∂gaussianPi (k + 1)

noncomputable def segmentValueDeriv {k : ℕ} (m δ : ℝ) (η : Fin (k + 1) → ℝ) (t : ℝ) : ℝ :=
  ∫ U, segmentTermDeriv m δ (∑ j, η j ^ 2) t (maxAbs U) (∑ j, η j * U j) ∂gaussianPi (k + 1)

noncomputable def segmentValueDeriv2 {k : ℕ} (m δ : ℝ) (η : Fin (k + 1) → ℝ) (t : ℝ) : ℝ :=
  ∫ U, segmentTermDeriv2 m δ (∑ j, η j ^ 2) t (maxAbs U) (∑ j, η j * U j) ∂gaussianPi (k + 1)

theorem measurable_segmentTerm (m δ B t : ℝ) {k : ℕ} (η : Fin (k + 1) → ℝ) :
    Measurable fun U : Fin (k + 1) → ℝ ↦ segmentTerm m δ B t (maxAbs U) (∑ j, η j * U j) := by
  unfold segmentTerm segmentRatio segmentNumerator
  fun_prop

theorem measurable_segmentTermDeriv (m δ B t : ℝ) {k : ℕ} (η : Fin (k + 1) → ℝ) :
    Measurable fun U : Fin (k + 1) → ℝ ↦ segmentTermDeriv m δ B t (maxAbs U) (∑ j, η j * U j) := by
  unfold segmentTermDeriv segmentRatio segmentNumerator
  fun_prop

theorem measurable_segmentTermDeriv2 (m δ B t : ℝ) {k : ℕ} (η : Fin (k + 1) → ℝ) :
    Measurable fun U : Fin (k + 1) → ℝ ↦ segmentTermDeriv2 m δ B t (maxAbs U) (∑ j, η j * U j) := by
  unfold segmentTermDeriv2 segmentRatio segmentNumerator
  fun_prop

theorem segment_bounds_of_sq_le {m δ : ℝ} {k : ℕ} {η : Fin (k + 1) → ℝ} (hm : 0 < m)
    (hN : δ ^ 2 + ∑ j, η j ^ 2 ≤ m ^ 2 / 16) :
    |δ| ≤ m / 4 ∧ 0 ≤ ∑ j, η j ^ 2 ∧ ∑ j, η j ^ 2 ≤ m ^ 2 / 16 := by
  have hB : 0 ≤ ∑ j, η j ^ 2 := sum_sq_nonneg _
  refine ⟨?_, hB, by nlinarith [sq_nonneg δ]⟩
  rw [← abs_of_pos (by positivity : 0 < m / 4)]
  exact sq_le_sq.1 (by nlinarith)

theorem abs_le_two_of_mem {s : ℝ} (hs : s ∈ Ioo (-1 / 2 : ℝ) (3 / 2)) : |s| ≤ 2 := by
  rw [abs_le]
  constructor <;> linarith [hs.1, hs.2]

theorem Icc_zero_one_subset_Ioo : Icc (0 : ℝ) 1 ⊆ Ioo (-1 / 2) (3 / 2) := fun _ ht ↦
  ⟨by linarith [ht.1], by linarith [ht.2]⟩

theorem hasDerivAt_segmentValue {m δ : ℝ} {k : ℕ} {η : Fin (k + 1) → ℝ} (hm : 0 < m)
    (hN : δ ^ 2 + ∑ j, η j ^ 2 ≤ m ^ 2 / 16) {t : ℝ} (ht : t ∈ Ioo (-1 / 2 : ℝ) (3 / 2)) :
    HasDerivAt (segmentValue m δ η) (segmentValueDeriv m δ η t) t := by
  obtain ⟨hδ, hB0, hB⟩ := segment_bounds_of_sq_le hm hN
  set B := ∑ j, η j ^ 2
  have hnhds : Ioo (-1 / 2 : ℝ) (3 / 2) ∈ 𝓝 t := isOpen_Ioo.mem_nhds ht
  have hi0 : Integrable (fun U : Fin (k + 1) → ℝ ↦ segmentTerm m δ B t (maxAbs U) (∑ j, η j * U j))
      (gaussianPi (k + 1)) :=
    ((integrable_segment_majorant η 1).const_mul (3 * m / 2 * (1 + segmentRatioBound m))).mono'
      (measurable_segmentTerm m δ _ t η).aestronglyMeasurable (ae_of_all _ fun U ↦ by
        rw [Real.norm_eq_abs, pow_one]
        exact abs_segmentTerm_le hm hδ hB0 hB (abs_le_two_of_mem ht) (maxAbs_nonneg U))
  have hb : ∀ᵐ U ∂gaussianPi (k + 1), ∀ s ∈ Ioo (-1 / 2 : ℝ) (3 / 2),
      ‖segmentTermDeriv m δ B s (maxAbs U) (∑ j, η j * U j)‖ ≤
        (m * (1 + 3 * m / 2) / 4 + 1 + m ^ 2 / 8) * (1 + maxAbs U + |∑ j, η j * U j|) ^ 1 :=
    ae_of_all _ fun U s hs ↦ by
      rw [Real.norm_eq_abs, pow_one]
      exact abs_segmentTermDeriv_le hm hδ hB0 hB (abs_le_two_of_mem hs) (maxAbs_nonneg U)
  have hd : ∀ᵐ U ∂gaussianPi (k + 1), ∀ s ∈ Ioo (-1 / 2 : ℝ) (3 / 2),
      HasDerivAt (fun s ↦ segmentTerm m δ B s (maxAbs U) (∑ j, η j * U j))
        (segmentTermDeriv m δ B s (maxAbs U) (∑ j, η j * U j)) s :=
    ae_of_all _ fun U s hs ↦ by
      obtain ⟨hu1, _⟩ := segment_scale_bounds hm hδ (abs_le_two_of_mem hs)
      exact hasDerivAt_segmentTerm (by linarith)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le hnhds
    (Eventually.of_forall fun s ↦ (measurable_segmentTerm m δ B s η).aestronglyMeasurable) hi0
    (measurable_segmentTermDeriv m δ B t η).aestronglyMeasurable hb
    ((integrable_segment_majorant η 1).const_mul _) hd
  exact h.2

theorem hasDerivAt_segmentValueDeriv {m δ : ℝ} {k : ℕ} {η : Fin (k + 1) → ℝ} (hm : 0 < m)
    (hN : δ ^ 2 + ∑ j, η j ^ 2 ≤ m ^ 2 / 16) {t : ℝ} (ht : t ∈ Ioo (-1 / 2 : ℝ) (3 / 2)) :
    HasDerivAt (segmentValueDeriv m δ η) (segmentValueDeriv2 m δ η t) t := by
  obtain ⟨hδ, hB0, hB⟩ := segment_bounds_of_sq_le hm hN
  set B := ∑ j, η j ^ 2
  have hnhds : Ioo (-1 / 2 : ℝ) (3 / 2) ∈ 𝓝 t := isOpen_Ioo.mem_nhds ht
  have hi0 : Integrable
      (fun U : Fin (k + 1) → ℝ ↦ segmentTermDeriv m δ B t (maxAbs U) (∑ j, η j * U j))
      (gaussianPi (k + 1)) :=
    ((integrable_segment_majorant η 1).const_mul (m * (1 + 3 * m / 2) / 4 + 1 + m ^ 2 / 8)).mono'
      (measurable_segmentTermDeriv m δ _ t η).aestronglyMeasurable (ae_of_all _ fun U ↦ by
        rw [Real.norm_eq_abs, pow_one]
        exact abs_segmentTermDeriv_le hm hδ hB0 hB (abs_le_two_of_mem ht) (maxAbs_nonneg U))
  have hb : ∀ᵐ U ∂gaussianPi (k + 1), ∀ s ∈ Ioo (-1 / 2 : ℝ) (3 / 2),
      ‖segmentTermDeriv2 m δ B s (maxAbs U) (∑ j, η j * U j)‖ ≤
        (m ^ 2 / 8 + 2 * segmentSlopeBound m ^ 2 / m) * (1 + maxAbs U + |∑ j, η j * U j|) ^ 2 :=
    ae_of_all _ fun U s hs ↦ by
      rw [Real.norm_eq_abs]
      exact abs_segmentTermDeriv2_le hm hδ hB0 hB (abs_le_two_of_mem hs) (maxAbs_nonneg U)
  have hd : ∀ᵐ U ∂gaussianPi (k + 1), ∀ s ∈ Ioo (-1 / 2 : ℝ) (3 / 2),
      HasDerivAt (fun s ↦ segmentTermDeriv m δ B s (maxAbs U) (∑ j, η j * U j))
        (segmentTermDeriv2 m δ B s (maxAbs U) (∑ j, η j * U j)) s :=
    ae_of_all _ fun U s hs ↦ by
      obtain ⟨hu1, _⟩ := segment_scale_bounds hm hδ (abs_le_two_of_mem hs)
      exact hasDerivAt_segmentTermDeriv (by linarith)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le hnhds
    (Eventually.of_forall fun s ↦ (measurable_segmentTermDeriv m δ B s η).aestronglyMeasurable) hi0
    (measurable_segmentTermDeriv2 m δ B t η).aestronglyMeasurable hb
    ((integrable_segment_majorant η 2).const_mul _) hd
  exact h.2

theorem hasDerivAt_sub_mul {f : ℝ → ℝ} {f' t : ℝ} (h : HasDerivAt f f' t) (c : ℝ) :
    HasDerivAt (fun s ↦ f s - c * s) (f' - c) t := by
  have := h.sub ((hasDerivAt_id' t).const_mul c)
  rw [mul_one] at this
  exact this

theorem hasDerivAt_sub_sq {f : ℝ → ℝ} {f' t : ℝ} (h : HasDerivAt f f' t) (c : ℝ) :
    HasDerivAt (fun s ↦ f s - c * s ^ 2 / 2) (f' - c * t) t := by
  have h2 : HasDerivAt (fun s : ℝ ↦ c * s ^ 2 / 2) (c * t) t := by
    have := ((hasDerivAt_pow 2 t).const_mul c).div_const 2
    convert this using 1
    push_cast
    ring
  exact h.sub h2

theorem sub_le_of_deriv2_le {g g1 g2 : ℝ → ℝ} (hg : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (g1 t) t)
    (hg1 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g1 (g2 t) t) (h0 : g1 0 = 0) {c : ℝ}
    (hc : ∀ t ∈ Icc (0 : ℝ) 1, g2 t ≤ c) : g 1 - g 0 ≤ c / 2 := by
  have hq1 : AntitoneOn (fun t ↦ g1 t - c * t) (Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) ?_ ?_ ?_
    · exact fun t ht ↦ (hasDerivAt_sub_mul (hg1 t ht) c).continuousAt.continuousWithinAt
    · intro t ht
      exact (hasDerivAt_sub_mul (hg1 t (interior_subset ht)) c).differentiableAt
        |>.differentiableWithinAt
    · intro t ht
      have ht' := interior_subset ht
      rw [(hasDerivAt_sub_mul (hg1 t ht') c).deriv]
      linarith [hc t ht']
  have hq : AntitoneOn (fun t ↦ g t - c * t ^ 2 / 2) (Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) ?_ ?_ ?_
    · exact fun t ht ↦ (hasDerivAt_sub_sq (hg t ht) c).continuousAt.continuousWithinAt
    · intro t ht
      exact (hasDerivAt_sub_sq (hg t (interior_subset ht)) c).differentiableAt
        |>.differentiableWithinAt
    · intro t ht
      have ht' := interior_subset ht
      rw [(hasDerivAt_sub_sq (hg t ht') c).deriv]
      have := hq1 ⟨le_rfl, zero_le_one⟩ ht' ht'.1
      simp only [h0, mul_zero, sub_zero] at this
      linarith
  have := hq ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  simp at this
  linarith

theorem le_sub_of_le_deriv2 {g g1 g2 : ℝ → ℝ} (hg : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (g1 t) t)
    (hg1 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g1 (g2 t) t) (h0 : g1 0 = 0) {c : ℝ}
    (hc : ∀ t ∈ Icc (0 : ℝ) 1, c ≤ g2 t) : c / 2 ≤ g 1 - g 0 := by
  have h := sub_le_of_deriv2_le (g := fun t ↦ -g t) (g1 := fun t ↦ -g1 t) (g2 := fun t ↦ -g2 t)
    (fun t ht ↦ (hg t ht).neg) (fun t ht ↦ (hg1 t ht).neg) (by simp [h0]) (c := -c)
    (fun t ht ↦ by linarith [hc t ht])
  linarith

end B0071
