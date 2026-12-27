module

public import B0172.Propeller.Perturbation

@[expose] public section

namespace B0172

open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace

variable {n k : ℕ}

theorem measure_inter_inner_pos_eq_zero {A : Fin k → Set (EuclideanSpace ℝ (Fin n))}
    (hA : IsPartition A)
    (hmax : ∀ A' : Fin k → Set (EuclideanSpace ℝ (Fin n)), IsPartition A' →
      ∑ m, ‖moment (A' m)‖ ^ 2 ≤ ∑ m, ‖moment (A m)‖ ^ 2)
    {i j : Fin k} (hij : i ≠ j) (heq : moment (A i) = moment (A j))
    (v : EuclideanSpace ℝ (Fin n)) :
    stdGaussian (EuclideanSpace ℝ (Fin n)) (A i ∩ {x | 0 < ⟪v, x⟫}) = 0 := by
  by_contra hne
  have hS : MeasurableSet (A i ∩ {x | 0 < ⟪v, x⟫}) :=
    (hA.1 i).inter (measurableSet_lt measurable_const (by fun_prop))
  have hpos := setIntegral_inner_pos hS (fun x hx ↦ hx.2) hne
  have h := hmax _ (isPartition_update hA (j := j) hS inter_subset_left)
  rw [sum_norm_sq_update hA hij hS inter_subset_left, heq, sub_self, inner_zero_left] at h
  have hne0 : moment (A i ∩ {x | 0 < ⟪v, x⟫}) ≠ 0 := fun h0 ↦ by
    rw [h0, inner_zero_right] at hpos
    exact lt_irrefl 0 hpos
  have := norm_pos_iff.2 hne0
  nlinarith

theorem moment_ne_of_maximal (hn : 0 < n) {A : Fin k → Set (EuclideanSpace ℝ (Fin n))}
    (hA : IsPartition A)
    (hmax : ∀ A' : Fin k → Set (EuclideanSpace ℝ (Fin n)), IsPartition A' →
      ∑ m, ‖moment (A' m)‖ ^ 2 ≤ ∑ m, ‖moment (A m)‖ ^ 2)
    {i j : Fin k} (hij : i ≠ j) (hpos : stdGaussian (EuclideanSpace ℝ (Fin n)) (A i) ≠ 0) :
    moment (A i) ≠ moment (A j) := by
  intro heq
  set u : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
  have hu1 : ‖u‖ = 1 := by simp [u]
  have hu : u ≠ 0 := norm_ne_zero_iff.1 (by rw [hu1]; exact one_ne_zero)
  have h1 := measure_inter_inner_pos_eq_zero hA hmax hij heq u
  have h2 := measure_inter_inner_pos_eq_zero hA hmax hij heq (-u)
  have h3 := stdGaussian_inner_eq_zero hu
  apply hpos
  refine measure_mono_null (fun x hx ↦ ?_) (measure_union_null (measure_union_null h1 h2) h3)
  rcases lt_trichotomy 0 ⟪u, x⟫ with h | h | h
  · exact Or.inl (Or.inl ⟨hx, h⟩)
  · exact Or.inr h.symm
  · refine Or.inl (Or.inr ⟨hx, ?_⟩)
    change 0 < ⟪-u, x⟫
    rw [inner_neg_left]
    linarith

theorem moment_ne_zero_of_maximal {A : Fin k → Set (EuclideanSpace ℝ (Fin n))} (hA : IsPartition A)
    (hmax : ∀ A' : Fin k → Set (EuclideanSpace ℝ (Fin n)), IsPartition A' →
      ∑ m, ‖moment (A' m)‖ ^ 2 ≤ ∑ m, ‖moment (A m)‖ ^ 2)
    (hF : 0 < ∑ m, ‖moment (A m)‖ ^ 2) {i : Fin k}
    (hpos : stdGaussian (EuclideanSpace ℝ (Fin n)) (A i) ≠ 0) : moment (A i) ≠ 0 := by
  intro h0
  obtain ⟨j₀, hj₀⟩ : ∃ j, moment (A j) ≠ 0 := by
    by_contra hall
    push Not at hall
    simp [hall] at hF
  apply hpos
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [ae_all_iff.2 fun j ↦ ae_inner_le_of_maximal hA hmax i j,
    measure_eq_zero_iff_ae_notMem.1 (stdGaussian_inner_eq_zero hj₀)] with x hx hx0 hxA
  have hall : ∀ j, ⟪moment (A j), x⟫ ≤ 0 := fun j ↦ by
    have := hx j hxA
    rwa [h0, inner_zero_left] at this
  have hsum : ∑ j, ⟪moment (A j), x⟫ = 0 := by
    rw [← sum_inner, sum_moment hA, inner_zero_left]
  exact hx0 ((Finset.sum_eq_zero_iff_of_nonpos fun j _ ↦ hall j).1 hsum j₀ (Finset.mem_univ _))

theorem ae_eq_scoreCell_of_maximal (hn : 0 < n) {A : Fin k → Set (EuclideanSpace ℝ (Fin n))}
    (hA : IsPartition A)
    (hmax : ∀ A' : Fin k → Set (EuclideanSpace ℝ (Fin n)), IsPartition A' →
      ∑ m, ‖moment (A' m)‖ ^ 2 ≤ ∑ m, ‖moment (A m)‖ ^ 2)
    {i : Fin k} (hpos : stdGaussian (EuclideanSpace ℝ (Fin n)) (A i) ≠ 0) :
    A i =ᵐ[stdGaussian (EuclideanSpace ℝ (Fin n))] scoreCell (fun j ↦ moment (A j))
      (Finset.univ.filter fun j ↦ stdGaussian (EuclideanSpace ℝ (Fin n)) (A j) ≠ 0) i := by
  rw [Filter.eventuallyEqSet_iff]
  have hnull : ∀ᵐ x ∂stdGaussian (EuclideanSpace ℝ (Fin n)),
      ∀ m, stdGaussian (EuclideanSpace ℝ (Fin n)) (A m) = 0 → x ∉ A m := by
    refine ae_all_iff.2 fun m ↦ ?_
    by_cases h : stdGaussian (EuclideanSpace ℝ (Fin n)) (A m) = 0
    · exact (measure_eq_zero_iff_ae_notMem.1 h).mono fun x hx _ ↦ hx
    · exact ae_of_all _ fun x h' ↦ absurd h' h
  have hties : ∀ᵐ x ∂stdGaussian (EuclideanSpace ℝ (Fin n)),
      ∀ m, m ≠ i → ⟪moment (A m), x⟫ ≠ ⟪moment (A i), x⟫ := by
    refine ae_all_iff.2 fun m ↦ ?_
    by_cases hmi : m = i
    · exact ae_of_all _ fun x h ↦ absurd hmi h
    · have hne := moment_ne_of_maximal hn hA hmax (Ne.symm hmi) hpos
      filter_upwards [measure_eq_zero_iff_ae_notMem.1
        (stdGaussian_inner_eq_zero (sub_ne_zero.2 hne.symm))] with x hx _ heq
      apply hx
      rw [inner_sub_left, heq, sub_self]
  have hstep : ∀ᵐ x ∂stdGaussian (EuclideanSpace ℝ (Fin n)),
      ∀ m j, x ∈ A m → ⟪moment (A j), x⟫ ≤ ⟪moment (A m), x⟫ :=
    ae_all_iff.2 fun m ↦ ae_all_iff.2 fun j ↦ ae_inner_le_of_maximal hA hmax m j
  filter_upwards [hA.2, hnull, hties, hstep] with x hxA hxn hxt hxs
  refine ⟨fun hxi ↦ mem_scoreCell.2 fun j _ ↦ hxs i j hxi, fun hxc ↦ ?_⟩
  obtain ⟨m, hm, _⟩ := hxA
  have hmJ : stdGaussian (EuclideanSpace ℝ (Fin n)) (A m) ≠ 0 := fun h ↦ hxn m h hm
  have h1 : ⟪moment (A m), x⟫ ≤ ⟪moment (A i), x⟫ :=
    mem_scoreCell.1 hxc m (Finset.mem_filter.2 ⟨Finset.mem_univ _, hmJ⟩)
  have h2 := hxs m i hm
  by_cases hmi : m = i
  · rw [← hmi]
    exact hm
  · exact absurd (le_antisymm h1 h2) (hxt m hmi)

theorem inner_moment_nonpos_of_maximal {A : Fin k → Set (EuclideanSpace ℝ (Fin n))}
    (hA : IsPartition A)
    (hmax : ∀ A' : Fin k → Set (EuclideanSpace ℝ (Fin n)), IsPartition A' →
      ∑ m, ‖moment (A' m)‖ ^ 2 ≤ ∑ m, ‖moment (A m)‖ ^ 2)
    {i j : Fin k} (hij : i ≠ j) : ⟪moment (A i), moment (A j)⟫ ≤ 0 := by
  have h := hmax _ (isPartition_update hA (i := j) (j := i) (hA.1 j) subset_rfl)
  rw [sum_norm_sq_update hA (Ne.symm hij) (hA.1 j) subset_rfl, inner_sub_left,
    real_inner_self_eq_norm_sq] at h
  linarith

end B0172
