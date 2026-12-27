module

public import B0172.Gaussian.Relabeling
public import B0172.Propeller.Duality
public import B0172.Propeller.Attainment

@[expose] public section

namespace B0172

open MeasureTheory ProbabilityTheory Set Finset
open scoped RealInnerProductSpace

variable {n k : ℕ} {C : ℝ}

theorem integral_maxInner_sq_le [NeZero k] (w : Fin k → EuclideanSpace ℝ (Fin n))
    (hC : ∀ (k' : ℕ) (B : Fin k' → Set (EuclideanSpace ℝ (Fin n))),
      IsPartition B → ∑ l, ‖moment (B l)‖ ^ 2 ≤ C) :
    (∫ x, maxInner w x ∂stdGaussian (EuclideanSpace ℝ (Fin n))) ^ 2 ≤
      C * ∑ i, ‖w i‖ ^ 2 := by
  have h0 : 0 ≤ ∫ x, maxInner w x ∂stdGaussian (EuclideanSpace ℝ (Fin n)) :=
    expectedMaximum_nonneg w
  rw [← sum_inner_moment_argmaxCell w] at h0 ⊢
  have hF := hC _ _ (isPartition_argmaxCell w)
  have hcs : ∑ i, ⟪w i, moment (argmaxCell w i)⟫ ≤
      √(∑ i, ‖w i‖ ^ 2) * √(∑ i, ‖moment (argmaxCell w i)‖ ^ 2) := by
    refine (Finset.sum_le_sum fun i _ ↦ real_inner_le_norm _ _).trans ?_
    exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _
  have hw : 0 ≤ ∑ i, ‖w i‖ ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hm : 0 ≤ ∑ i, ‖moment (argmaxCell w i)‖ ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  calc (∑ i, ⟪w i, moment (argmaxCell w i)⟫) ^ 2
      ≤ (√(∑ i, ‖w i‖ ^ 2) * √(∑ i, ‖moment (argmaxCell w i)‖ ^ 2)) ^ 2 :=
        pow_le_pow_left₀ h0 hcs 2
    _ = (∑ i, ‖w i‖ ^ 2) * ∑ i, ‖moment (argmaxCell w i)‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hw, Real.sq_sqrt hm]
    _ ≤ C * ∑ i, ‖w i‖ ^ 2 := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right hF hw

theorem norm_sum_sq_eq (z : Fin k → EuclideanSpace ℝ (Fin n)) (S : Finset (Fin k)) :
    ‖∑ i ∈ S, z i‖ ^ 2 = ∑ i ∈ S, ∑ j ∈ S, ⟪z i, z j⟫ := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  exact Finset.sum_congr rfl fun i _ ↦ inner_sum _ _ _

theorem sum_ite_inner_le {k' : ℕ} {A : Fin k → Set (EuclideanSpace ℝ (Fin n))}
    (hC : ∀ (k' : ℕ) (B : Fin k' → Set (EuclideanSpace ℝ (Fin n))),
      IsPartition B → ∑ l, ‖moment (B l)‖ ^ 2 ≤ C)
    (hA : IsPartition A) (r : Fin k → Fin k') :
    ∑ i, ∑ j, (if r i = r j then ⟪moment (A i), moment (A j)⟫ else 0) ≤
      C := by
  have h := hC _ _ (isPartition_relabel hA r)
  have e : ∀ l, ‖moment (relabel r A l)‖ ^ 2 =
      ∑ i, ∑ j, (if r i = l ∧ r j = l then ⟪moment (A i), moment (A j)⟫ else 0) := by
    intro l
    rw [moment_relabel hA r l, norm_sum_sq_eq (fun i ↦ moment (A i))]
    simp only [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : r i = l
    · simp [hi]
    · simp [hi]
  simp_rw [e] at h
  refine le_trans (le_of_eq ?_) h
  have hpt : ∀ i j, (if r i = r j then ⟪moment (A i), moment (A j)⟫ else 0) =
      ∑ l, (if r i = l ∧ r j = l then ⟪moment (A i), moment (A j)⟫ else 0) := by
    intro i j
    by_cases hij : r i = r j
    · rw [ite_eq_left hij]
      have hc : ∀ l, (r i = l ∧ r j = l) ↔ r i = l :=
        fun l ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, hij.symm.trans h⟩⟩
      simp_rw [hc]
      rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
    · rw [ite_eq_right hij]
      refine (Finset.sum_eq_zero fun l _ ↦ ite_eq_right ?_).symm
      rintro ⟨h1, h2⟩
      exact hij (h1.trans h2.symm)
  calc _ = ∑ i, ∑ j, ∑ l, (if r i = l ∧ r j = l then ⟪moment (A i), moment (A j)⟫ else 0) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hpt i j
    _ = ∑ i, ∑ l, ∑ j, (if r i = l ∧ r j = l then ⟪moment (A i), moment (A j)⟫ else 0) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    _ = _ := Finset.sum_comm

theorem norm_sum_compl_sq_le {A : Fin k → Set (EuclideanSpace ℝ (Fin n))} (hA : IsPartition A)
    (hC : ∀ (k' : ℕ) (B : Fin k' → Set (EuclideanSpace ℝ (Fin n))),
      IsPartition B → ∑ l, ‖moment (B l)‖ ^ 2 ≤ C)
    (S : Finset (Fin k)) :
    ‖∑ i ∈ Sᶜ, moment (A i)‖ ^ 2 ≤
      C - ∑ i ∈ Sᶜ, ‖moment (A i)‖ ^ 2 := by
  rcases S.eq_empty_or_nonempty with hS | ⟨s₀, hs₀⟩
  · subst hS
    simp only [Finset.compl_empty]
    rw [sum_moment hA, norm_zero]
    have := hC _ _ hA
    nlinarith
  have h := sum_ite_inner_le hC hA (fun i ↦ if i ∈ S then s₀ else i)
  set g := fun i j ↦ ⟪moment (A i), moment (A j)⟫ with hg
  have key : ∀ i j, (if (if i ∈ S then s₀ else i) = (if j ∈ S then s₀ else j) then g i j
      else 0) = (if i ∉ S ∧ i = j then g i j else 0) +
        (if i ∈ S ∧ j ∈ S then g i j else 0) := by
    intro i j
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
    · simp [hi, hj]
    · have : s₀ ≠ j := fun h ↦ hj (h ▸ hs₀)
      simp [hi, hj, this]
    · have h1 : i ≠ s₀ := fun h ↦ hi (h ▸ hs₀)
      have h2 : i ≠ j := fun h ↦ hi (h ▸ hj)
      simp [hi, hj, h1, h2]
    · simp [hi, hj]
  change (∑ i, ∑ j, if (if i ∈ S then s₀ else i) = (if j ∈ S then s₀ else j) then g i j
    else 0) ≤ C at h
  simp_rw [key, Finset.sum_add_distrib] at h
  have e1 : ∑ i, ∑ j, (if i ∉ S ∧ i = j then g i j else 0) = ∑ i ∈ Sᶜ, ‖moment (A i)‖ ^ 2 := by
    have : ∀ i, (∑ j, if i ∉ S ∧ i = j then g i j else 0) =
        if i ∈ Sᶜ then ‖moment (A i)‖ ^ 2 else 0 := by
      intro i
      by_cases hi : i ∈ S
      · simp [hi]
      · rw [ite_eq_left (Finset.mem_compl.2 hi)]
        simp only [hi, not_false_eq_true, true_and]
        rw [Finset.sum_ite_eq Finset.univ i (g i), ite_eq_left (Finset.mem_univ i)]
        exact real_inner_self_eq_norm_sq _
    rw [Finset.sum_congr rfl fun i _ ↦ this i, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.univ_inter]
  have e2 : ∑ i, ∑ j, (if i ∈ S ∧ j ∈ S then g i j else 0) = ‖∑ i ∈ S, moment (A i)‖ ^ 2 := by
    have : ∀ i, (∑ j, if i ∈ S ∧ j ∈ S then g i j else 0) =
        if i ∈ S then ∑ j ∈ S, g i j else 0 := by
      intro i
      by_cases hi : i ∈ S
      · simp only [hi, true_and, ite_true]
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      · simp [hi]
    rw [Finset.sum_congr rfl fun i _ ↦ this i, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.univ_inter, norm_sum_sq_eq]
  rw [e1, e2] at h
  have hsum : ∑ i ∈ Sᶜ, moment (A i) = -∑ i ∈ S, moment (A i) := by
    have := sum_moment hA
    rw [← Finset.sum_add_sum_compl S] at this
    exact eq_neg_of_add_eq_zero_right this
  rw [hsum, norm_neg]
  linarith


theorem sum_norm_moment_argmaxCell_sub_sq_le [NeZero k] (w : Fin k → EuclideanSpace ℝ (Fin n))
    (hC : ∀ (k' : ℕ) (B : Fin k' → Set (EuclideanSpace ℝ (Fin n))),
      IsPartition B → ∑ l, ‖moment (B l)‖ ^ 2 ≤ C)
    {δ : ℝ} (hw : ∑ i, ‖w i‖ ^ 2 ≤ C)
    (hΨ : C - δ ≤ ∫ x, maxInner w x ∂stdGaussian (EuclideanSpace ℝ (Fin n))) :
    ∑ i, ‖moment (argmaxCell w i) - w i‖ ^ 2 ≤ 2 * δ := by
  have hF := hC _ _ (isPartition_argmaxCell w)
  have hI := sum_inner_moment_argmaxCell w
  have e : ∑ i, ‖moment (argmaxCell w i) - w i‖ ^ 2 =
      ∑ i, ‖moment (argmaxCell w i)‖ ^ 2 - 2 * ∑ i, ⟪w i, moment (argmaxCell w i)⟫ +
        ∑ i, ‖w i‖ ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [norm_sub_sq_real, real_inner_comm]
  rw [e, hI]
  linarith

end B0172
