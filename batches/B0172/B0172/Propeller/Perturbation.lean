module

public import B0172.Gaussian.Partition

@[expose] public section

namespace B0172

open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace

variable {n k : ℕ}

theorem ae_not_mem_inter {A : Fin k → Set (EuclideanSpace ℝ (Fin n))} (hA : IsPartition A)
    {i j : Fin k} (hij : i ≠ j) :
    ∀ᵐ x ∂stdGaussian (EuclideanSpace ℝ (Fin n)), ¬(x ∈ A i ∧ x ∈ A j) := by
  filter_upwards [hA.2] with x hx h
  obtain ⟨l, _, hl⟩ := hx
  exact hij ((hl i h.1).trans (hl j h.2).symm)

theorem moment_eq_integral_indicator {S : Set (EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S) :
    moment S = ∫ x, S.indicator (fun x ↦ x) x ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  rw [moment, ← integral_indicator hS]

theorem moment_diff_add {S T : Set (EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S)
    (hT : MeasurableSet T) (hST : S ⊆ T) : moment (T \ S) + moment S = moment T := by
  rw [moment_eq_integral_indicator (hT.diff hS), moment_eq_integral_indicator hS,
    moment_eq_integral_indicator hT, ← integral_add
      (integrable_id_stdGaussian.indicator (hT.diff hS)) (integrable_id_stdGaussian.indicator hS)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  by_cases hx : x ∈ S
  · simp [hx, hST hx]
  · by_cases hxT : x ∈ T <;> simp [hx, hxT]

theorem moment_union_eq_add {A : Fin k → Set (EuclideanSpace ℝ (Fin n))} (hA : IsPartition A)
    {i j : Fin k} (hij : i ≠ j) {S : Set (EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S)
    (hSi : S ⊆ A i) : moment (A j ∪ S) = moment (A j) + moment S := by
  rw [moment_eq_integral_indicator ((hA.1 j).union hS), moment_eq_integral_indicator (hA.1 j),
    moment_eq_integral_indicator hS, ← integral_add
      (integrable_id_stdGaussian.indicator (hA.1 j)) (integrable_id_stdGaussian.indicator hS)]
  refine integral_congr_ae ?_
  filter_upwards [ae_not_mem_inter hA hij] with x hx
  by_cases hxS : x ∈ S
  · have hxj : x ∉ A j := fun h ↦ hx ⟨hSi hxS, h⟩
    simp [hxS, hxj]
  · by_cases hxj : x ∈ A j <;> simp [hxS, hxj]

theorem mem_update_update_iff {A : Fin k → Set (EuclideanSpace ℝ (Fin n))}
    {S : Set (EuclideanSpace ℝ (Fin n))} {i j m : Fin k} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ Function.update (Function.update A i (A i \ S)) j (A j ∪ S) m ↔
      if m = j then x ∈ A j ∪ S else if m = i then x ∈ A i \ S else x ∈ A m := by
  simp only [Function.update_apply]
  split_ifs <;> rfl

theorem isPartition_update {A : Fin k → Set (EuclideanSpace ℝ (Fin n))} (hA : IsPartition A)
    {i j : Fin k} {S : Set (EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S)
    (hSi : S ⊆ A i) :
    IsPartition (Function.update (Function.update A i (A i \ S)) j (A j ∪ S)) := by
  refine ⟨fun m ↦ ?_, ?_⟩
  · simp only [Function.update_apply]
    split_ifs
    exacts [(hA.1 j).union hS, (hA.1 i).diff hS, hA.1 m]
  · filter_upwards [hA.2] with x hx
    obtain ⟨l, hl, huniq⟩ := hx
    by_cases hxS : x ∈ S
    · have hli : l = i := (huniq i (hSi hxS)).symm
      refine ⟨j, ?_, fun m hm ↦ ?_⟩
      · show x ∈ _
        rw [mem_update_update_iff, ite_eq_left rfl]
        exact Or.inr hxS
      · change x ∈ _ at hm
        rw [mem_update_update_iff] at hm
        split_ifs at hm with h1 h2
        · exact h1
        · exact (hm.2 hxS).elim
        · exact absurd (huniq m hm) (by rw [hli]; exact h2)
    · refine ⟨l, ?_, fun m hm ↦ ?_⟩
      · show x ∈ _
        rw [mem_update_update_iff]
        split_ifs with h1 h2
        · exact Or.inl (h1 ▸ hl)
        · exact ⟨h2 ▸ hl, hxS⟩
        · exact hl
      · change x ∈ _ at hm
        rw [mem_update_update_iff] at hm
        split_ifs at hm with h1 h2
        · rcases hm with hm | hm
          · rw [h1]
            exact huniq j hm
          · exact (hxS hm).elim
        · rw [h2]
          exact huniq i hm.1
        · exact huniq m hm

theorem sum_norm_sq_update {A : Fin k → Set (EuclideanSpace ℝ (Fin n))} (hA : IsPartition A)
    {i j : Fin k} (hij : i ≠ j) {S : Set (EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S)
    (hSi : S ⊆ A i) :
    ∑ m, ‖moment (Function.update (Function.update A i (A i \ S)) j (A j ∪ S) m)‖ ^ 2 =
      ∑ m, ‖moment (A m)‖ ^ 2 + 2 * ⟪moment (A j) - moment (A i), moment S⟫ +
        2 * ‖moment S‖ ^ 2 := by
  have hdiff : moment (A i \ S) = moment (A i) - moment S :=
    eq_sub_of_add_eq (moment_diff_add hS (hA.1 i) hSi)
  have hunion := moment_union_eq_add hA hij hS hSi
  have hpt : ∀ m, ‖moment (Function.update (Function.update A i (A i \ S)) j (A j ∪ S) m)‖ ^ 2 =
      ‖moment (A m)‖ ^ 2 +
        ((if m = j then 2 * ⟪moment (A j), moment S⟫ + ‖moment S‖ ^ 2 else 0) +
          (if m = i then -(2 * ⟪moment (A i), moment S⟫) + ‖moment S‖ ^ 2 else 0)) := by
    intro m
    by_cases hmj : m = j
    · subst hmj
      rw [Function.update_apply, ite_eq_left rfl, ite_eq_left rfl, ite_eq_right (Ne.symm hij),
        hunion, norm_add_sq_real]
      ring
    · by_cases hmi : m = i
      · subst hmi
        rw [Function.update_apply, ite_eq_right hmj, Function.update_apply, ite_eq_left rfl,
          ite_eq_right hmj, ite_eq_left rfl, hdiff, norm_sub_sq_real]
        ring
      · rw [Function.update_apply, ite_eq_right hmj, Function.update_apply, ite_eq_right hmi,
          ite_eq_right hmj, ite_eq_right hmi]
        ring
  simp only [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, inner_sub_left]
  ring

theorem setIntegral_inner_pos {v : EuclideanSpace ℝ (Fin n)} {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS : MeasurableSet S) (hpos : ∀ x ∈ S, 0 < ⟪v, x⟫)
    (hS0 : stdGaussian (EuclideanSpace ℝ (Fin n)) S ≠ 0) : 0 < ⟪v, moment S⟫ := by
  rw [inner_moment]
  have hnn : 0 ≤ ∫ x in S, ⟪v, x⟫ ∂stdGaussian (EuclideanSpace ℝ (Fin n)) :=
    setIntegral_nonneg hS fun x hx ↦ (hpos x hx).le
  refine lt_of_le_of_ne hnn fun h ↦ hS0 ?_
  have hf0 : 0 ≤ᵐ[(stdGaussian (EuclideanSpace ℝ (Fin n))).restrict S] fun x ↦ ⟪v, x⟫ :=
    (ae_restrict_iff' hS).2 (ae_of_all _ fun x hx ↦ (hpos x hx).le)
  have hz := (integral_eq_zero_iff_of_nonneg_ae hf0
    (integrable_inner_stdGaussian v).integrableOn).1 h.symm
  rw [Filter.EventuallyEq, ae_restrict_iff' hS] at hz
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [hz] with x hx hxS
  have h1 := hx hxS
  simp only [Pi.zero_apply] at h1
  exact (hpos x hxS).ne' h1

theorem ae_inner_le_of_maximal {A : Fin k → Set (EuclideanSpace ℝ (Fin n))} (hA : IsPartition A)
    (hmax : ∀ A' : Fin k → Set (EuclideanSpace ℝ (Fin n)), IsPartition A' →
      ∑ m, ‖moment (A' m)‖ ^ 2 ≤ ∑ m, ‖moment (A m)‖ ^ 2) (i j : Fin k) :
    ∀ᵐ x ∂stdGaussian (EuclideanSpace ℝ (Fin n)), x ∈ A i →
      ⟪moment (A j), x⟫ ≤ ⟪moment (A i), x⟫ := by
  by_cases hij : i = j
  · subst hij
    exact ae_of_all _ fun x _ ↦ le_rfl
  have hS : MeasurableSet (A i ∩ {x | 0 < ⟪moment (A j) - moment (A i), x⟫}) :=
    (hA.1 i).inter (measurableSet_lt measurable_const (by fun_prop))
  have h0 : stdGaussian (EuclideanSpace ℝ (Fin n))
      (A i ∩ {x | 0 < ⟪moment (A j) - moment (A i), x⟫}) = 0 := by
    by_contra hne
    have hpos := setIntegral_inner_pos hS (fun x hx ↦ hx.2) hne
    have h := hmax _ (isPartition_update hA (j := j) hS inter_subset_left)
    rw [sum_norm_sq_update hA hij hS inter_subset_left] at h
    nlinarith [sq_nonneg ‖moment (A i ∩ {x | 0 < ⟪moment (A j) - moment (A i), x⟫})‖]
  rw [measure_eq_zero_iff_ae_notMem] at h0
  filter_upwards [h0] with x hx hxA
  have h1 : ¬0 < ⟪moment (A j) - moment (A i), x⟫ := fun h ↦ hx ⟨hxA, h⟩
  rw [inner_sub_left] at h1
  linarith

end B0172
