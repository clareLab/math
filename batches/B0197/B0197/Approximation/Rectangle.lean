module

public import B0197.Approximation.Smooth
public import B0197.Product.Representation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

namespace B0197

open Statements MeasureTheory Filter Topology Set

noncomputable section

variable {l : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

def stepPoint (p : ℕ → (Fin l → ℝ) × (Fin l → ℝ)) : ℕ → Heis l
  | 0 => 1
  | j + 1 => stepPoint p j * horiz (p j)

theorem continuous_horiz_smul (p : (Fin l → ℝ) × (Fin l → ℝ)) :
    Continuous fun r : ℝ => horiz (r • p) := by
  refine continuous_of_coord ?_
  show Continuous fun r : ℝ => (((r • p.1, r • p.2), (0 : ℝ)) :
    ((Fin l → ℝ) × (Fin l → ℝ)) × ℝ)
  fun_prop

def rightAffine (g₀ w : Heis l) {t : ℝ} (ht : t ≠ 0) : Heis l ≃ₜ Heis l where
  toFun u := g₀ * dilation t (u * w)
  invFun g := dilation t⁻¹ (g₀⁻¹ * g) * w⁻¹
  left_inv u := by
    simp only [inv_mul_cancel_left, dilation_dilation, inv_mul_cancel₀ ht, dilation_one_left,
      mul_inv_cancel_right]
  right_inv g := by
    simp only [inv_mul_cancel_right, dilation_dilation, mul_inv_cancel₀ ht, dilation_one_left,
      mul_inv_cancel_left]
  continuous_toFun := (continuous_mul_left_heis g₀).comp ((continuous_dilation t).comp
    (continuous_mul_heis.comp (continuous_id.prodMk continuous_const)))
  continuous_invFun := continuous_mul_heis.comp (((continuous_dilation t⁻¹).comp
    (continuous_mul_left_heis g₀⁻¹)).prodMk continuous_const)

theorem map_rightAffine (g₀ w : Heis l) {t : ℝ} (ht : 0 < t) :
    Measure.map (rightAffine g₀ w ht.ne') volume =
      ENNReal.ofReal ((t ^ (2 * l + 2))⁻¹) • volume := by
  have h1 : (rightAffine g₀ w ht.ne' : Heis l → Heis l) =
      (fun g => g₀ * g) ∘ dilation t ∘ (fun u => u * w) := rfl
  have m1 : Measurable fun g : Heis l => g₀ * g := (continuous_mul_left_heis g₀).measurable
  have m2 : Measurable (dilation t : Heis l → Heis l) := (continuous_dilation t).measurable
  have m3 : Measurable fun u : Heis l => u * w :=
    (continuous_mul_heis.comp (continuous_id.prodMk continuous_const)).measurable
  rw [h1, ← Measure.map_map m1 (m2.comp m3), ← Measure.map_map m2 m3,
    map_mul_right_eq_self, map_dilation ht, Measure.map_smul, map_mul_left_eq_self]
  exact m1.aemeasurable

omit [CompleteSpace X] in
theorem integral_comp_rightAffine (g₀ w : Heis l) {t : ℝ} (ht : 0 < t) (F : Heis l → X) :
    ∫ u, F (g₀ * dilation t (u * w)) = (t ^ (2 * l + 2))⁻¹ • ∫ g, F g := by
  have h := (rightAffine g₀ w ht.ne').measurableEmbedding.integral_map (μ := volume) F
  rw [map_rightAffine g₀ w ht, integral_smul_measure, ENNReal.toReal_ofReal (by positivity)] at h
  exact h.symm

theorem sub_eq_integral_of_hasDerivAt {F D : ℝ → X} {M : ℝ}
    (hF : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt F (D s) s) (hD : StronglyMeasurable D)
    (hM : ∀ s ∈ Icc (0 : ℝ) 1, ‖D s‖ ≤ M) : F 1 - F 0 = ∫ s in (0 : ℝ)..1, D s := by
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs => hF s ?_) ?_).symm
  · simpa [uIcc_of_le zero_le_one] using hs
  · refine (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).2 ?_
    exact IntegrableOn.of_bound measure_Icc_lt_top hD.aestronglyMeasurable M
      ((ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall hM))

theorem continuous_stepPath (g₀ c : Heis l) (t : ℝ) (p : (Fin l → ℝ) × (Fin l → ℝ)) :
    Continuous fun q : Heis l × ℝ => g₀ * dilation t (q.1 * c * horiz (q.2 • p)) :=
  (continuous_mul_left_heis g₀).comp ((continuous_dilation t).comp (continuous_mul_heis.comp
    ((continuous_mul_heis.comp (continuous_fst.prodMk continuous_const)).prodMk
      ((continuous_horiz_smul p).comp continuous_snd))))

def sideWeight (ζ : Heis l → ℝ) (g₀ : Heis l) (t : ℝ) (c : Heis l)
    (p : (Fin l → ℝ) × (Fin l → ℝ)) (g : Heis l) : ℝ :=
  (t ^ (2 * l + 2))⁻¹ * ∫ s in (0 : ℝ)..1, ζ (dilation t⁻¹ (g₀⁻¹ * g) * (c * horiz (s • p))⁻¹)

theorem dilation_inv_rightAffine (g₀ w u : Heis l) {t : ℝ} (ht : t ≠ 0) :
    dilation t⁻¹ (g₀⁻¹ * (g₀ * dilation t (u * w))) * w⁻¹ = u :=
  (rightAffine g₀ w ht).left_inv u

variable [Fact (0 < l)]

omit [CompleteSpace X] [NormedSpace ℝ X] in
theorem integrable_prod_of_bound {f : Heis l × ℝ → X} (hf : StronglyMeasurable f)
    {A : Set (Heis l)} (hA : IsCompact A) {C : ℝ}
    (hC : ∀ q : Heis l × ℝ, q.2 ∈ Icc (0 : ℝ) 1 →
      ‖f q‖ ≤ (A ×ˢ univ).indicator (fun _ => C) q) :
    Integrable f ((volume : Measure (Heis l)).prod ((volume : Measure ℝ).restrict (Ioc 0 1))) := by
  rw [← Measure.restrict_univ (μ := (volume : Measure (Heis l))), Measure.prod_restrict]
  have hAm : MeasurableSet (A ×ˢ (univ : Set ℝ)) :=
    hA.isClosed.measurableSet.prod MeasurableSet.univ
  refine Integrable.mono' (g := (A ×ˢ univ).indicator fun _ => C) ?_ hf.aestronglyMeasurable ?_
  · refine (integrable_indicator_iff hAm).2 (integrableOn_const ?_)
    rw [Measure.restrict_apply hAm, prod_inter_prod, Measure.prod_prod]
    refine ENNReal.mul_ne_top ?_ ?_
    · rw [inter_univ]
      exact hA.measure_lt_top.ne
    · rw [univ_inter]
      exact measure_Ioc_lt_top.ne
  · filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioc)] with q hq
    exact hC q (Ioc_subset_Icc_self hq.2)

theorem integral_swap_side (ζ : Heis l → ℝ) (hζ : Continuous ζ) (hζs : HasCompactSupport ζ)
    (D : Heis l → X) (hD : StronglyMeasurable D) (g₀ c : Heis l) {t M : ℝ} (ht : 0 < t)
    (hM0 : 0 ≤ M) (p : (Fin l → ℝ) × (Fin l → ℝ))
    (hM : ∀ u ∈ tsupport ζ, ∀ s ∈ Icc (0 : ℝ) 1,
      ‖D (g₀ * dilation t (u * c * horiz (s • p)))‖ ≤ M) :
    ∫ u, ∫ s in (0 : ℝ)..1, ζ u • D (g₀ * dilation t (u * c * horiz (s • p))) =
      ∫ g, sideWeight ζ g₀ t c p g • D g := by
  obtain ⟨Cζ, hCζ⟩ := hζ.bounded_above_of_compact_support hζs
  have hcont := continuous_stepPath g₀ c t p
  have hi1 : Integrable (Function.uncurry fun u s =>
      ζ u • D (g₀ * dilation t (u * c * horiz (s • p))))
      ((volume : Measure (Heis l)).prod ((volume : Measure ℝ).restrict (Ioc 0 1))) := by
    refine integrable_prod_of_bound ((hζ.comp continuous_fst).stronglyMeasurable.smul
      (hD.comp_measurable hcont.measurable)) hζs (C := Cζ * M) fun q hq => ?_
    by_cases hu : q.1 ∈ tsupport ζ
    · rw [indicator_of_mem (mk_mem_prod hu (mem_univ _))]
      simp only [Function.uncurry, norm_smul]
      exact mul_le_mul (hCζ _) (hM _ hu _ hq) (norm_nonneg _) ((norm_nonneg _).trans (hCζ q.1))
    · simp only [Function.uncurry]
      rw [image_eq_zero_of_notMem_tsupport hu, zero_smul, norm_zero]
      exact indicator_nonneg (fun _ _ => mul_nonneg ((norm_nonneg _).trans (hCζ q.1)) hM0) _
  have hK₂ : IsCompact ((fun q : Heis l × ℝ => g₀ * dilation t (q.1 * c * horiz (q.2 • p))) ''
      (tsupport ζ ×ˢ Icc 0 1)) := (hζs.prod isCompact_Icc).image hcont
  have hcont2 : Continuous fun q : Heis l × ℝ =>
      dilation t⁻¹ (g₀⁻¹ * q.1) * (c * horiz (q.2 • p))⁻¹ :=
    continuous_mul_heis.comp (((continuous_dilation t⁻¹).comp ((continuous_mul_left_heis g₀⁻¹).comp
      continuous_fst)).prodMk (continuous_inv_heis.comp (continuous_mul_heis.comp
        (continuous_const.prodMk ((continuous_horiz_smul p).comp continuous_snd)))))
  have hi2 : Integrable (Function.uncurry fun g s =>
      ζ (dilation t⁻¹ (g₀⁻¹ * g) * (c * horiz (s • p))⁻¹) • D g)
      ((volume : Measure (Heis l)).prod ((volume : Measure ℝ).restrict (Ioc 0 1))) := by
    refine integrable_prod_of_bound ((hζ.comp hcont2).stronglyMeasurable.smul
      (hD.comp_measurable measurable_fst)) hK₂ (C := Cζ * M) fun q hq => ?_
    have hq1 : g₀ * dilation t (dilation t⁻¹ (g₀⁻¹ * q.1) * (c * horiz (q.2 • p))⁻¹ * c *
        horiz (q.2 • p)) = q.1 := by
      rw [mul_assoc _ c]
      exact (rightAffine g₀ (c * horiz (q.2 • p)) ht.ne').right_inv q.1
    simp only [Function.uncurry]
    by_cases hu : dilation t⁻¹ (g₀⁻¹ * q.1) * (c * horiz (q.2 • p))⁻¹ ∈ tsupport ζ
    · have hmem : q.1 ∈ (fun q : Heis l × ℝ => g₀ * dilation t (q.1 * c * horiz (q.2 • p))) ''
          (tsupport ζ ×ˢ Icc 0 1) := ⟨(_, q.2), mk_mem_prod hu hq, hq1⟩
      rw [indicator_of_mem (mk_mem_prod hmem (mem_univ q.2)), norm_smul]
      refine mul_le_mul (hCζ _) ?_ (norm_nonneg _) ((norm_nonneg _).trans (hCζ q.1))
      have h := hM _ hu q.2 hq
      rwa [hq1] at h
    · rw [image_eq_zero_of_notMem_tsupport hu, zero_smul, norm_zero]
      exact indicator_nonneg (fun _ _ => mul_nonneg ((norm_nonneg _).trans (hCζ q.1)) hM0) _
  have hsub : ∀ s : ℝ, ∫ u, ζ u • D (g₀ * dilation t (u * c * horiz (s • p))) =
      (t ^ (2 * l + 2))⁻¹ • ∫ g, ζ (dilation t⁻¹ (g₀⁻¹ * g) * (c * horiz (s • p))⁻¹) • D g := by
    intro s
    have h := integral_comp_rightAffine g₀ (c * horiz (s • p)) ht
      (fun g => ζ (dilation t⁻¹ (g₀⁻¹ * g) * (c * horiz (s • p))⁻¹) • D g)
    simp only [dilation_inv_rightAffine _ _ _ ht.ne'] at h
    simp only [mul_assoc]
    exact h
  calc ∫ u, ∫ s in (0 : ℝ)..1, ζ u • D (g₀ * dilation t (u * c * horiz (s • p)))
      = ∫ u, ∫ s in Ioc (0 : ℝ) 1, ζ u • D (g₀ * dilation t (u * c * horiz (s • p))) := by
        simp_rw [intervalIntegral.integral_of_le zero_le_one]
    _ = ∫ s in Ioc (0 : ℝ) 1, ∫ u, ζ u • D (g₀ * dilation t (u * c * horiz (s • p))) :=
        integral_integral_swap hi1
    _ = ∫ s in Ioc (0 : ℝ) 1, (t ^ (2 * l + 2))⁻¹ •
          ∫ g, ζ (dilation t⁻¹ (g₀⁻¹ * g) * (c * horiz (s • p))⁻¹) • D g := by
        simp_rw [hsub]
    _ = (t ^ (2 * l + 2))⁻¹ • ∫ g, ∫ s in Ioc (0 : ℝ) 1,
          ζ (dilation t⁻¹ (g₀⁻¹ * g) * (c * horiz (s • p))⁻¹) • D g := by
        rw [integral_smul, integral_integral_swap hi2]
    _ = ∫ g, sideWeight ζ g₀ t c p g • D g := by
        rw [← integral_smul]
        refine integral_congr_ae (Eventually.of_forall fun g => ?_)
        simp only [sideWeight, intervalIntegral.integral_of_le zero_le_one]
        rw [integral_smul_const, smul_smul]

omit [Fact (0 < l)] in
theorem smul_sub_eq_sum_integral (ζ : Heis l → ℝ) (F : Heis l → X) (D : ℕ → Heis l → X)
    (hD : ∀ j, StronglyMeasurable (D j)) (p : ℕ → (Fin l → ℝ) × (Fin l → ℝ)) (N : ℕ)
    (g₀ : Heis l) {t M : ℝ}
    (hF : ∀ u ∈ tsupport ζ, ∀ j < N, ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun r : ℝ => F (g₀ * dilation t (u * stepPoint p j * horiz (r • p j))))
        (t • D j (g₀ * dilation t (u * stepPoint p j * horiz (s • p j)))) s)
    (hM : ∀ u ∈ tsupport ζ, ∀ j < N, ∀ s ∈ Icc (0 : ℝ) 1,
      ‖D j (g₀ * dilation t (u * stepPoint p j * horiz (s • p j)))‖ ≤ M) (u : Heis l) :
    ζ u • (F (g₀ * dilation t (u * stepPoint p N)) - F (g₀ * dilation t u)) =
      ∑ j ∈ Finset.range N, t • ∫ s in (0 : ℝ)..1,
        ζ u • D j (g₀ * dilation t (u * stepPoint p j * horiz (s • p j))) := by
  by_cases hu : u ∈ tsupport ζ
  · have key : F (g₀ * dilation t (u * stepPoint p N)) - F (g₀ * dilation t u) =
        ∑ j ∈ Finset.range N, (F (g₀ * dilation t (u * stepPoint p (j + 1))) -
          F (g₀ * dilation t (u * stepPoint p j))) := by
      rw [Finset.sum_range_sub (fun j => F (g₀ * dilation t (u * stepPoint p j)))]
      simp only [stepPoint, mul_one]
    rw [key, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjN := Finset.mem_range.1 hj
    have hseg := sub_eq_integral_of_hasDerivAt (hF u hu j hjN)
      (((hD j).comp_measurable ((continuous_stepPath g₀ (stepPoint p j) t (p j)).comp
        (continuous_const.prodMk continuous_id)).measurable).const_smul t)
      (M := ‖t‖ * M) fun s hs => by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (hM u hu j hjN s hs) (norm_nonneg t)
    simp only [one_smul, zero_smul, horiz_zero, mul_one] at hseg
    rw [show stepPoint p (j + 1) = stepPoint p j * horiz (p j) from rfl, ← mul_assoc, hseg,
      ← intervalIntegral.integral_smul, ← intervalIntegral.integral_smul]
    simp_rw [smul_comm (ζ u) t]
  · simp [image_eq_zero_of_notMem_tsupport hu]

theorem integral_smul_sub_eq_sum (ζ : Heis l → ℝ) (hζ : Continuous ζ) (hζs : HasCompactSupport ζ)
    (F : Heis l → X) (D : ℕ → Heis l → X) (hD : ∀ j, StronglyMeasurable (D j))
    (p : ℕ → (Fin l → ℝ) × (Fin l → ℝ)) (N : ℕ) (g₀ : Heis l) {t M : ℝ} (ht : 0 < t)
    (hM0 : 0 ≤ M)
    (hF : ∀ u ∈ tsupport ζ, ∀ j < N, ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun r : ℝ => F (g₀ * dilation t (u * stepPoint p j * horiz (r • p j))))
        (t • D j (g₀ * dilation t (u * stepPoint p j * horiz (s • p j)))) s)
    (hM : ∀ u ∈ tsupport ζ, ∀ j < N, ∀ s ∈ Icc (0 : ℝ) 1,
      ‖D j (g₀ * dilation t (u * stepPoint p j * horiz (s • p j)))‖ ≤ M) :
    ∫ u, ζ u • (F (g₀ * dilation t (u * stepPoint p N)) - F (g₀ * dilation t u)) =
      t • ∑ j ∈ Finset.range N, ∫ g, sideWeight ζ g₀ t (stepPoint p j) (p j) g • D j g := by
  obtain ⟨Cζ, hCζ⟩ := hζ.bounded_above_of_compact_support hζs
  have hint : ∀ j < N, Integrable (fun u => ∫ s in (0 : ℝ)..1,
      ζ u • D j (g₀ * dilation t (u * stepPoint p j * horiz (s • p j)))) := by
    intro j hj
    have hcont := continuous_stepPath g₀ (stepPoint p j) t (p j)
    have hi : Integrable (fun q : Heis l × ℝ =>
        ζ q.1 • D j (g₀ * dilation t (q.1 * stepPoint p j * horiz (q.2 • p j))))
        ((volume : Measure (Heis l)).prod ((volume : Measure ℝ).restrict (Ioc 0 1))) := by
      refine integrable_prod_of_bound ((hζ.comp continuous_fst).stronglyMeasurable.smul
        ((hD j).comp_measurable hcont.measurable)) hζs (C := Cζ * M) fun q hq => ?_
      by_cases hu : q.1 ∈ tsupport ζ
      · rw [indicator_of_mem (mk_mem_prod hu (mem_univ _)), norm_smul]
        exact mul_le_mul (hCζ _) (hM _ hu j hj _ hq) (norm_nonneg _)
          ((norm_nonneg _).trans (hCζ q.1))
      · rw [image_eq_zero_of_notMem_tsupport hu, zero_smul, norm_zero]
        exact indicator_nonneg (fun _ _ => mul_nonneg ((norm_nonneg _).trans (hCζ q.1)) hM0) _
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    exact hi.integral_prod_left
  simp_rw [smul_sub_eq_sum_integral ζ F D hD p N g₀ hF hM]
  rw [integral_finsetSum (f := fun j u => t • ∫ s in (0 : ℝ)..1,
    ζ u • D j (g₀ * dilation t (u * stepPoint p j * horiz (s • p j)))) (Finset.range N)
    (fun j hj => (hint j (Finset.mem_range.1 hj)).smul t), Finset.smul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [integral_smul, integral_swap_side ζ hζ hζs (D j) (hD j) g₀ (stepPoint p j) ht hM0 (p j)
    fun u hu s hs => hM u hu j (Finset.mem_range.1 hj) s hs]

end

end B0197
