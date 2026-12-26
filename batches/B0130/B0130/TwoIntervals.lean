module

public import B0130.Monotonicity

@[expose] public section

namespace B0130

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped RealInnerProductSpace symmDiff
open B0070

local notation "e₀" => EuclideanSpace.single (0 : Fin 1) (1 : ℝ)

theorem mem_halfSpace_single (p : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    x ∈ halfSpace e₀ p ↔ p ≤ x 0 := by
  simp only [halfSpace, mem_ofPred_eq, inner_single_zero]

theorem mem_halfSpace_neg_single (p : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    x ∈ halfSpace (-e₀) p ↔ x 0 ≤ -p := by
  simp only [halfSpace, mem_ofPred_eq, inner_neg_left, inner_single_zero]
  constructor <;> intro h <;> linarith

theorem norm_neg_single_zero : ‖-e₀‖ = 1 := by
  rw [norm_neg, norm_single_zero]

theorem Iio_union_Ioo_ae_eq (v : ℝ) :
    {x : EuclideanSpace ℝ (Fin 1) | x 0 < -v ∨ (0 < x 0 ∧ x 0 < v)} =ᵐ[γ[1]]
      {x | x 0 ≤ -v ∨ (0 ≤ x 0 ∧ x 0 < v)} := by
  have h1 := stdGaussian_inner_eq (E := EuclideanSpace ℝ (Fin 1)) norm_single_zero (-v)
  have h2 := stdGaussian_inner_eq (E := EuclideanSpace ℝ (Fin 1)) norm_single_zero 0
  rw [ae_eq_set]
  constructor
  · refine measure_mono_null (fun x hx ↦ ?_) measure_empty
    simp only [Set.mem_sdiff, mem_ofPred_eq] at hx
    exact (hx.2 (hx.1.imp le_of_lt fun h ↦ ⟨h.1.le, h.2⟩)).elim
  · refine measure_mono_null (fun x hx ↦ ?_) (measure_union_null h1 h2)
    simp only [Set.mem_sdiff, mem_ofPred_eq, not_or, not_and, not_lt] at hx
    simp only [mem_union, mem_ofPred_eq, inner_single_zero]
    obtain ⟨h3 | h3, h4, h5⟩ := hx
    · left
      linarith
    · right
      rcases eq_or_lt_of_le h3.1 with h | h
      · exact h.symm
      · exact absurd (h5 h) (not_le.2 h3.2)

theorem measurableSet_Iic_union_Ico (v : ℝ) :
    MeasurableSet {x : EuclideanSpace ℝ (Fin 1) | x 0 ≤ -v ∨ (0 ≤ x 0 ∧ x 0 < v)} := by
  have h := measurableSet_coord (s := Iic (-v) ∪ Ico 0 v)
    (measurableSet_Iic.union measurableSet_Ico)
  simpa only [mem_union, mem_Iic, mem_Ico] using h

theorem indicator_halfSpace_sub_indicator_Iic_union_Ico {v : ℝ} (hv : 0 < v)
    (x : EuclideanSpace ℝ (Fin 1)) :
    (halfSpace e₀ 0).indicator (1 : EuclideanSpace ℝ (Fin 1) → ℝ) x -
        {x : EuclideanSpace ℝ (Fin 1) | x 0 ≤ -v ∨ (0 ≤ x 0 ∧ x 0 < v)}.indicator 1 x =
      (halfSpace e₀ v).indicator 1 x - (halfSpace (-e₀) v).indicator 1 x := by
  have hG := mem_halfSpace_single 0 x
  have hb := mem_halfSpace_single v x
  have ha := mem_halfSpace_neg_single v x
  have hA : x ∈ {x : EuclideanSpace ℝ (Fin 1) | x 0 ≤ -v ∨ (0 ≤ x 0 ∧ x 0 < v)} ↔
      x 0 ≤ -v ∨ (0 ≤ x 0 ∧ x 0 < v) := Iff.rfl
  rcases le_or_gt (x 0) (-v) with h1 | h1
  · have n1 : x ∉ halfSpace e₀ 0 := fun h ↦ by linarith [hG.1 h]
    have n2 : x ∉ halfSpace e₀ v := fun h ↦ by linarith [hb.1 h]
    simp [Set.indicator_of_notMem n1, Set.indicator_of_mem (hA.2 (Or.inl h1)),
      Set.indicator_of_notMem n2, Set.indicator_of_mem (ha.2 h1)]
  · have n4 : x ∉ halfSpace (-e₀) v := fun h ↦ by linarith [ha.1 h]
    rcases lt_or_ge (x 0) 0 with h2 | h2
    · have n1 : x ∉ halfSpace e₀ 0 := fun h ↦ by linarith [hG.1 h]
      have n2 : x ∉ halfSpace e₀ v := fun h ↦ by linarith [hb.1 h]
      have n3 : x ∉ {x : EuclideanSpace ℝ (Fin 1) | x 0 ≤ -v ∨ (0 ≤ x 0 ∧ x 0 < v)} :=
        fun h ↦ by rcases hA.1 h with h | ⟨h, h'⟩ <;> linarith
      simp [Set.indicator_of_notMem n1, Set.indicator_of_notMem n2,
        Set.indicator_of_notMem n3, Set.indicator_of_notMem n4]
    · rcases lt_or_ge (x 0) v with h3 | h3
      · have n2 : x ∉ halfSpace e₀ v := fun h ↦ by linarith [hb.1 h]
        simp [Set.indicator_of_mem (hG.2 h2), Set.indicator_of_mem (hA.2 (Or.inr ⟨h2, h3⟩)),
          Set.indicator_of_notMem n2, Set.indicator_of_notMem n4]
      · have n3 : x ∉ {x : EuclideanSpace ℝ (Fin 1) | x 0 ≤ -v ∨ (0 ≤ x 0 ∧ x 0 < v)} :=
          fun h ↦ by rcases hA.1 h with h | ⟨h, h'⟩ <;> linarith
        simp [Set.indicator_of_mem (hG.2 h2), Set.indicator_of_notMem n3,
          Set.indicator_of_mem (hb.2 h3), Set.indicator_of_notMem n4]

theorem noiseStability_halfSpace_neg_single (v : ℝ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    noiseStability ρ (halfSpace (-e₀) v) = noiseStability ρ (halfSpace e₀ v) := by
  rw [noiseStability_halfSpace norm_neg_single_zero v ⟨hρ0, hρ1⟩,
    noiseStability_halfSpace norm_single_zero v ⟨hρ0, hρ1⟩]

theorem deficit_Iio_union_Ioo_eq {v : ℝ} (hv : 0 < v) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    noiseStability ρ (halfSpace e₀ 0) -
        noiseStability ρ {x : EuclideanSpace ℝ (Fin 1) | x 0 < -v ∨ (0 < x 0 ∧ x 0 < v)} =
      2 * ∫ x, (halfSpace e₀ v).indicator 1 x *
          ornsteinUhlenbeck ρ ((halfSpace e₀ 0).indicator 1) x ∂γ[1] -
        2 * ∫ x, (halfSpace (-e₀) v).indicator 1 x *
          ornsteinUhlenbeck ρ ((halfSpace e₀ 0).indicator 1) x ∂γ[1] -
        2 * noiseStability ρ (halfSpace e₀ v) +
        2 * ∫ x, (halfSpace (-e₀) v).indicator 1 x *
          ornsteinUhlenbeck ρ ((halfSpace e₀ v).indicator 1) x ∂γ[1] := by
  have hρI : ρ ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, hρ1.le⟩
  have hρO : ρ ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, hρ1⟩
  have hρa : |ρ| ≤ 1 := abs_le.2 ⟨by linarith, hρ1.le⟩
  rw [noiseStability_congr_ae (Iio_union_Ioo_ae_eq v) hρO,
    noiseStability_sub_noiseStability (measurableSet_Iic_union_Ico v)
      (measurableSet_halfSpace e₀ 0) hρI]
  simp_rw [indicator_halfSpace_sub_indicator_Iic_union_Ico hv]
  have hGl := linearGrowth_indicator (measurableSet_halfSpace e₀ 0)
  have hal := linearGrowth_indicator (measurableSet_halfSpace (-e₀) v)
  have hbl := linearGrowth_indicator (measurableSet_halfSpace e₀ v)
  simp_rw [ornsteinUhlenbeck_sub hbl hal ρ]
  have ibG := hbl.integrable_mul (linearGrowth_ornsteinUhlenbeck hGl hρa)
  have iaG := hal.integrable_mul (linearGrowth_ornsteinUhlenbeck hGl hρa)
  have ibb := hbl.integrable_mul (linearGrowth_ornsteinUhlenbeck hbl hρa)
  have iba := hbl.integrable_mul (linearGrowth_ornsteinUhlenbeck hal hρa)
  have iab := hal.integrable_mul (linearGrowth_ornsteinUhlenbeck hbl hρa)
  have iaa := hal.integrable_mul (linearGrowth_ornsteinUhlenbeck hal hρa)
  have e1 : ∫ x, ((halfSpace e₀ v).indicator 1 x - (halfSpace (-e₀) v).indicator 1 x) *
      ornsteinUhlenbeck ρ ((halfSpace e₀ 0).indicator 1) x ∂γ[1] =
      ∫ x, (halfSpace e₀ v).indicator 1 x *
          ornsteinUhlenbeck ρ ((halfSpace e₀ 0).indicator 1) x ∂γ[1] -
        ∫ x, (halfSpace (-e₀) v).indicator 1 x *
          ornsteinUhlenbeck ρ ((halfSpace e₀ 0).indicator 1) x ∂γ[1] := by
    rw [← integral_sub ibG iaG]
    congr 1
    funext x
    ring
  have e2 : ∫ x, ((halfSpace e₀ v).indicator 1 x - (halfSpace (-e₀) v).indicator 1 x) *
      (ornsteinUhlenbeck ρ ((halfSpace e₀ v).indicator 1) x -
        ornsteinUhlenbeck ρ ((halfSpace (-e₀) v).indicator 1) x) ∂γ[1] =
      (∫ x, (halfSpace e₀ v).indicator 1 x *
          ornsteinUhlenbeck ρ ((halfSpace e₀ v).indicator 1) x ∂γ[1] -
        ∫ x, (halfSpace e₀ v).indicator 1 x *
          ornsteinUhlenbeck ρ ((halfSpace (-e₀) v).indicator 1) x ∂γ[1]) -
      (∫ x, (halfSpace (-e₀) v).indicator 1 x *
          ornsteinUhlenbeck ρ ((halfSpace e₀ v).indicator 1) x ∂γ[1] -
        ∫ x, (halfSpace (-e₀) v).indicator 1 x *
          ornsteinUhlenbeck ρ ((halfSpace (-e₀) v).indicator 1) x ∂γ[1]) := by
    have i1 : Integrable (fun x ↦ (halfSpace e₀ v).indicator (1 : EuclideanSpace ℝ (Fin 1) → ℝ) x *
        ornsteinUhlenbeck ρ ((halfSpace e₀ v).indicator 1) x -
        (halfSpace e₀ v).indicator (1 : EuclideanSpace ℝ (Fin 1) → ℝ) x *
        ornsteinUhlenbeck ρ ((halfSpace (-e₀) v).indicator 1) x) (γ[1]) := ibb.sub iba
    have i2 : Integrable (fun x ↦
        (halfSpace (-e₀) v).indicator (1 : EuclideanSpace ℝ (Fin 1) → ℝ) x *
        ornsteinUhlenbeck ρ ((halfSpace e₀ v).indicator 1) x -
        (halfSpace (-e₀) v).indicator (1 : EuclideanSpace ℝ (Fin 1) → ℝ) x *
        ornsteinUhlenbeck ρ ((halfSpace (-e₀) v).indicator 1) x) (γ[1]) := iab.sub iaa
    rw [← integral_sub ibb iba, ← integral_sub iab iaa, ← integral_sub i1 i2]
    congr 1
    funext x
    ring
  have e3 := integral_mul_ornsteinUhlenbeck_comm hbl hal hρI
  have e4 : ∫ x, (halfSpace (-e₀) v).indicator 1 x *
      ornsteinUhlenbeck ρ ((halfSpace (-e₀) v).indicator 1) x ∂γ[1] =
      noiseStability ρ (halfSpace (-e₀) v) := rfl
  have e5 : ∫ x, (halfSpace e₀ v).indicator 1 x *
      ornsteinUhlenbeck ρ ((halfSpace e₀ v).indicator 1) x ∂γ[1] =
      noiseStability ρ (halfSpace e₀ v) := rfl
  have e6 := noiseStability_halfSpace_neg_single v hρ0 hρ1
  rw [e1, e2]
  linarith

theorem indicator_mul_le_indicator {B : Set (EuclideanSpace ℝ (Fin 1))}
    {f : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hf : ∀ x, f x ≤ 1) (x : EuclideanSpace ℝ (Fin 1)) :
    B.indicator 1 x * f x ≤ B.indicator 1 x := by
  by_cases hx : x ∈ B
  · simp only [Set.indicator_of_mem hx, Pi.one_apply, one_mul]
    exact hf x
  · simp [Set.indicator_of_notMem hx]

theorem integral_indicator_mul_ornsteinUhlenbeck_le {B C : Set (EuclideanSpace ℝ (Fin 1))}
    (hB : MeasurableSet B) (hC : MeasurableSet C) {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) :
    ∫ x, B.indicator 1 x * ornsteinUhlenbeck ρ (C.indicator 1) x ∂γ[1] ≤ (γ[1]).real B := by
  have hρa : |ρ| ≤ 1 := abs_le.2 ⟨hρ.1, hρ.2⟩
  rw [← integral_indicator_one hB]
  exact integral_mono ((linearGrowth_indicator hB).integrable_mul
      (linearGrowth_ornsteinUhlenbeck (linearGrowth_indicator hC) hρa))
    (linearGrowth_indicator hB).integrable
    (indicator_mul_le_indicator fun x ↦ (ornsteinUhlenbeck_indicator_mem_Icc hC ρ x).2)

theorem integral_indicator_mul_ornsteinUhlenbeck_nonneg (B C : Set (EuclideanSpace ℝ (Fin 1)))
    (ρ : ℝ) (hC : MeasurableSet C) :
    0 ≤ ∫ x, B.indicator 1 x * ornsteinUhlenbeck ρ (C.indicator 1) x ∂γ[1] :=
  integral_nonneg fun x ↦ mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)
    (ornsteinUhlenbeck_indicator_mem_Icc hC ρ x).1

theorem deficit_Iio_union_Ioo_le {v : ℝ} (hv : 0 < v) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    noiseStability ρ (halfSpace e₀ 0) -
        noiseStability ρ {x : EuclideanSpace ℝ (Fin 1) | x 0 < -v ∨ (0 < x 0 ∧ x 0 < v)} ≤
      2 * ((1 - normalCdf v) - noiseStability ρ (halfSpace e₀ v)) := by
  have hρI : ρ ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, hρ1.le⟩
  have hρa : |ρ| ≤ 1 := abs_le.2 ⟨by linarith, hρ1.le⟩
  have hGl := linearGrowth_indicator (measurableSet_halfSpace e₀ 0)
  have hal := linearGrowth_indicator (measurableSet_halfSpace (-e₀) v)
  have hbl := linearGrowth_indicator (measurableSet_halfSpace e₀ v)
  have h1 := integral_indicator_mul_ornsteinUhlenbeck_le (measurableSet_halfSpace e₀ v)
    (measurableSet_halfSpace e₀ 0) hρI
  rw [stdGaussian_real_halfSpace norm_single_zero] at h1
  have hsub : halfSpace e₀ v ⊆ halfSpace e₀ 0 := fun x hx ↦ by
    rw [mem_halfSpace_single] at hx ⊢
    linarith
  have h2 : ∫ x, (halfSpace (-e₀) v).indicator 1 x *
      ornsteinUhlenbeck ρ ((halfSpace e₀ v).indicator 1) x ∂γ[1] ≤
      ∫ x, (halfSpace (-e₀) v).indicator 1 x *
        ornsteinUhlenbeck ρ ((halfSpace e₀ 0).indicator 1) x ∂γ[1] := by
    refine integral_mono (hal.integrable_mul (linearGrowth_ornsteinUhlenbeck hbl hρa))
      (hal.integrable_mul (linearGrowth_ornsteinUhlenbeck hGl hρa)) fun x ↦ ?_
    exact mul_le_mul_of_nonneg_left (ornsteinUhlenbeck_mono hbl hGl
      (Set.indicator_le_indicator_of_subset hsub fun _ ↦ zero_le_one) ρ x)
      (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)
  rw [deficit_Iio_union_Ioo_eq hv hρ0 hρ1]
  linarith

theorem normalCdf_mul_div_le {ρ y z : ℝ} (hρ : 0 ≤ ρ) (hs : 0 < √(1 - ρ ^ 2)) (h : y ≤ z) :
    normalCdf (ρ * y / √(1 - ρ ^ 2)) ≤ normalCdf (ρ * z / √(1 - ρ ^ 2)) :=
  strictMono_normalCdf.monotone
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h hρ) hs.le)

theorem ornsteinUhlenbeck_indicator_halfSpace_single {ρ : ℝ} (hρ : ρ ∈ Ioo (-1 : ℝ) 1)
    (x : EuclideanSpace ℝ (Fin 1)) :
    ornsteinUhlenbeck ρ ((halfSpace e₀ 0).indicator 1) x =
      normalCdf (ρ * x 0 / √(1 - ρ ^ 2)) := by
  rw [ornsteinUhlenbeck_indicator_halfSpace norm_single_zero 0 hρ x, inner_single_zero, sub_zero]

theorem deficit_Iio_union_Ioo_ge {v : ℝ} (hv : 0 < v) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    2 * ((1 - normalCdf v) - noiseStability ρ (halfSpace e₀ v)) -
        4 * normalCdf (-(ρ * v / √(1 - ρ ^ 2))) ≤
      noiseStability ρ (halfSpace e₀ 0) -
        noiseStability ρ {x : EuclideanSpace ℝ (Fin 1) | x 0 < -v ∨ (0 < x 0 ∧ x 0 < v)} := by
  have hρI : ρ ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, hρ1.le⟩
  have hρO : ρ ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, hρ1⟩
  have hρa : |ρ| ≤ 1 := abs_le.2 ⟨by linarith, hρ1.le⟩
  have hs : 0 < √(1 - ρ ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  have hGl := linearGrowth_indicator (measurableSet_halfSpace e₀ 0)
  have hal := linearGrowth_indicator (measurableSet_halfSpace (-e₀) v)
  have hbl := linearGrowth_indicator (measurableSet_halfSpace e₀ v)
  set c := normalCdf (-(ρ * v / √(1 - ρ ^ 2))) with hc
  have hc0 : 0 ≤ c := normalCdf_nonneg _
  have hc1 : normalCdf (ρ * v / √(1 - ρ ^ 2)) = 1 - c := by
    rw [hc, normalCdf_neg]
    ring
  have h1 : (1 - normalCdf v) * (1 - c) ≤ ∫ x, (halfSpace e₀ v).indicator 1 x *
      ornsteinUhlenbeck ρ ((halfSpace e₀ 0).indicator 1) x ∂γ[1] := by
    have e : (1 - normalCdf v) * (1 - c) =
        ∫ x, (halfSpace e₀ v).indicator (1 : EuclideanSpace ℝ (Fin 1) → ℝ) x * (1 - c) ∂γ[1] := by
      rw [integral_mul_const, integral_indicator_one (measurableSet_halfSpace e₀ v),
        stdGaussian_real_halfSpace norm_single_zero]
    rw [e]
    refine integral_mono (hbl.integrable.mul_const _)
      (hbl.integrable_mul (linearGrowth_ornsteinUhlenbeck hGl hρa)) fun x ↦ ?_
    by_cases hx : x ∈ halfSpace e₀ v
    · simp only [Set.indicator_of_mem hx, Pi.one_apply, one_mul]
      rw [ornsteinUhlenbeck_indicator_halfSpace_single hρO, ← hc1]
      exact normalCdf_mul_div_le hρ0 hs ((mem_halfSpace_single v x).1 hx)
    · simp [Set.indicator_of_notMem hx]
  have h2 : ∫ x, (halfSpace (-e₀) v).indicator 1 x *
      ornsteinUhlenbeck ρ ((halfSpace e₀ 0).indicator 1) x ∂γ[1] ≤ c := by
    have hle : ∫ x, (halfSpace (-e₀) v).indicator 1 x *
        ornsteinUhlenbeck ρ ((halfSpace e₀ 0).indicator 1) x ∂γ[1] ≤
        ∫ x, (halfSpace (-e₀) v).indicator (1 : EuclideanSpace ℝ (Fin 1) → ℝ) x * c ∂γ[1] := by
      refine integral_mono (hal.integrable_mul (linearGrowth_ornsteinUhlenbeck hGl hρa))
        (hal.integrable.mul_const _) fun x ↦ ?_
      by_cases hx : x ∈ halfSpace (-e₀) v
      · simp only [Set.indicator_of_mem hx, Pi.one_apply, one_mul]
        rw [ornsteinUhlenbeck_indicator_halfSpace_single hρO, hc,
          show -(ρ * v / √(1 - ρ ^ 2)) = ρ * (-v) / √(1 - ρ ^ 2) by ring]
        exact normalCdf_mul_div_le hρ0 hs ((mem_halfSpace_neg_single v x).1 hx)
      · simp [Set.indicator_of_notMem hx]
    rw [integral_mul_const, integral_indicator_one (measurableSet_halfSpace (-e₀) v)] at hle
    have hm := measureReal_le_one (μ := γ[1]) (s := halfSpace (-e₀) v)
    nlinarith
  have h3 := integral_indicator_mul_ornsteinUhlenbeck_nonneg (halfSpace (-e₀) v)
    (halfSpace e₀ v) ρ (measurableSet_halfSpace e₀ v)
  have hΦ := normalCdf_le_one v
  have hΦ' := normalCdf_nonneg v
  rw [deficit_Iio_union_Ioo_eq hv hρ0 hρ1]
  nlinarith

end B0130
