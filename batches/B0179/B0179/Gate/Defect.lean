module

public import B0179.Gate.Forward

@[expose] public noncomputable section

namespace B0179

open B0177

open Matrix PPFormula RankProfile

universe u

namespace Circuit

variable {R : Type u} [Ring R] {n : ℕ}

theorem put_zero {M : Type*} [AddCommGroup M] (i : Fin 3) : put i (0 : Fin n → M) = 0 := by
  fin_cases i <;> (funext k; rcases k with k | k | k <;> rfl)

variable (C : Circuit) (x : Fin C.names → RM R n n) (r : SylvesterRank R)

def spanDim (T : Finset C.Label) : ℝ := (span (C.labelMatrix x) T).dim r

theorem labels_union (S T : Finset C.Label) : C.labels (S ∪ T) = C.labels S ∪ C.labels T :=
  Finset.map_union _ _

theorem profile_matrixConfiguration (T : Finset C.Label) :
    profile r (C.matrixConfiguration x) (C.labels T) = C.spanDim x r T :=
  profile_configuration r (spaceEquiv n) (C.labelMatrix x) T

theorem evaluate_condForm (S T : Finset C.Label) :
    evaluate (C.condForm S T) (profile r (C.matrixConfiguration x)) =
      C.spanDim x r (S ∪ T) - C.spanDim x r T := by
  simp only [condForm, evaluate_conditional, ← labels_union, profile_matrixConfiguration]

theorem evaluate_mutualForm (S T : Finset C.Label) :
    evaluate (C.mutualForm S T) (profile r (C.matrixConfiguration x)) =
      C.spanDim x r S + C.spanDim x r T - C.spanDim x r (S ∪ T) := by
  simp only [mutualForm, evaluate_mutualInfo, ← labels_union, profile_matrixConfiguration]

theorem evaluate_complementForm (X Z E : Finset C.Label) :
    evaluate (C.complementForm X Z E) (profile r (C.matrixConfiguration x)) =
      (C.spanDim x r (X ∪ Z) - C.spanDim x r Z) +
        (C.spanDim x r X + C.spanDim x r E - C.spanDim x r (X ∪ E)) +
        (C.spanDim x r (Z ∪ (X ∪ E)) - C.spanDim x r (X ∪ E)) := by
  simp only [complementForm, evaluate_complement, ← labels_union, profile_matrixConfiguration]

section Injectivity

variable {M : Type*} [AddCommGroup M] [Module R M]

theorem labelMatrix_injective (l : C.Label) (u : Fin n → M)
    (h : smulVec (C.labelMatrix x l) u = 0) : u = 0 := by
  rcases l with i | ⟨p, a⟩ | g
  · change smulVec (C.labelMatrix x (C.axis i)) u = 0 at h
    have h₁ := congrArg (part i) h
    simpa [smulVec_axis, part_put, part_zero] using h₁
  · change smulVec (C.labelMatrix x (C.graph p a)) u = 0 at h
    have h₁ := congrArg (part (source p)) h
    simpa [smulVec_graph, part_add, part_put, part_zero, source_ne_target] using h₁
  · change smulVec (C.labelMatrix x (C.adder g)) u = 0 at h
    have h₁ := congrArg (part 0) h
    simpa [smulVec_adder, part_add, part_put, part_zero] using h₁

theorem axis_pair_injective {s t : Fin 3} (hst : s ≠ t) (u v : Fin n → M)
    (h : smulVec (C.labelMatrix x (C.axis s)) u + smulVec (C.labelMatrix x (C.axis t)) v = 0) :
    u = 0 ∧ v = 0 := by
  rw [smulVec_axis, smulVec_axis] at h
  have h₁ := congrArg (part s) h
  have h₂ := congrArg (part t) h
  simp [part_add, part_put, part_zero, hst, hst.symm] at h₁ h₂
  exact ⟨h₁, h₂⟩

theorem graph_axis_injective (p : Fin 3) (a : Fin C.names) {k : Fin 3} (hk : k ≠ source p)
    (u v : Fin n → M)
    (h : smulVec (C.labelMatrix x (C.graph p a)) u + smulVec (C.labelMatrix x (C.axis k)) v = 0) :
    u = 0 ∧ v = 0 := by
  rw [smulVec_graph, smulVec_axis] at h
  have h₁ := congrArg (part (source p)) h
  simp [part_add, part_put, part_zero, source_ne_target, hk.symm] at h₁
  subst h₁
  have h₂ := congrArg (part k) h
  simp [part_put, part_zero, smulVec_zero, put_zero] at h₂
  exact ⟨rfl, h₂⟩

theorem graph_one_axis_injective (hx : x C.one = 1) (p : Fin 3) (u v : Fin n → M)
    (h : smulVec (C.labelMatrix x (C.graph p C.one)) u +
      smulVec (C.labelMatrix x (C.axis (source p))) v = 0) : u = 0 ∧ v = 0 := by
  rw [smulVec_graph, smulVec_axis, hx, one_smulVec] at h
  have h₁ := congrArg (part (target p)) h
  simp [part_add, part_put, part_zero, (source_ne_target p).symm] at h₁
  subst h₁
  have h₂ := congrArg (part (source p)) h
  simp [part_put, part_zero, put_zero] at h₂
  exact ⟨rfl, h₂⟩

end Injectivity

theorem spanDim_singleton (l : C.Label) : C.spanDim x r {l} = n := by
  rw [spanDim, dim_span_single _ r {l} (Finset.mem_singleton_self l)
    (fun X _ _ l' hl' w => ⟨w, by rw [Finset.mem_singleton.1 hl']⟩),
    rankOn_of_injective r _ fun X _ _ u hu => C.labelMatrix_injective x l u hu]

theorem spanDim_full (T : Finset C.Label) (h₀ : C.axis 0 ∈ T) (h₁ : C.axis 1 ∈ T)
    (h₂ : C.axis 2 ∈ T) : C.spanDim x r T = n + n + n := by
  have hT : ∀ (X : Type u) [AddCommGroup X] [Module R X] (l : C.Label), l ∈ T →
      ∀ w : Fin n → X, ∃ u v s, smulVec (C.labelMatrix x l) w =
        smulVec (C.labelMatrix x (C.axis 0)) u + smulVec (C.labelMatrix x (C.axis 1)) v +
          smulVec (C.labelMatrix x (C.axis 2)) s := by
    intro X _ _ l _ w
    refine ⟨part 0 (smulVec (C.labelMatrix x l) w), part 1 (smulVec (C.labelMatrix x l) w),
      part 2 (smulVec (C.labelMatrix x l) w), ?_⟩
    rw [smulVec_axis, smulVec_axis, smulVec_axis]
    exact eq_put _
  have hI : ∀ (X : Type u) [AddCommGroup X] [Module R X] (u v s : Fin n → X),
      smulVec (C.labelMatrix x (C.axis 0)) u + smulVec (C.labelMatrix x (C.axis 1)) v +
        smulVec (C.labelMatrix x (C.axis 2)) s = 0 → u = 0 ∧ v = 0 ∧ s = 0 := by
    intro X _ _ u v s h
    rw [smulVec_axis, smulVec_axis, smulVec_axis] at h
    have e₀ := congrArg (part 0) h
    have e₁ := congrArg (part 1) h
    have e₂ := congrArg (part 2) h
    simp [part_add, part_put, part_zero] at e₀ e₁ e₂
    exact ⟨e₀, e₁, e₂⟩
  rw [spanDim, dim_span_triple _ r T h₀ h₁ h₂ hT, rankOn_fromCols₃_of_injective r _ _ _ hI]

theorem spanDim_axis_pair {s t : Fin 3} (hst : s ≠ t) (T : Finset C.Label) (hs : C.axis s ∈ T)
    (ht : C.axis t ∈ T)
    (hT : ∀ (X : Type u) [AddCommGroup X] [Module R X] (l : C.Label), l ∈ T →
      ∀ w : Fin n → X, ∃ u v, smulVec (C.labelMatrix x l) w = put s u + put t v) :
    C.spanDim x r T = n + n := by
  have hT' : ∀ (X : Type u) [AddCommGroup X] [Module R X] (l : C.Label), l ∈ T →
      ∀ w : Fin n → X, ∃ u v, smulVec (C.labelMatrix x l) w =
        smulVec (C.labelMatrix x (C.axis s)) u + smulVec (C.labelMatrix x (C.axis t)) v := by
    intro X _ _ l hl w
    obtain ⟨u, v, huv⟩ := hT X l hl w
    exact ⟨u, v, by rw [smulVec_axis, smulVec_axis, huv]⟩
  rw [spanDim, dim_span_pair _ r T hs ht hT',
    rankOn_fromCols_of_injective r _ _ fun X _ _ u v h => C.axis_pair_injective x hst u v h]
theorem graph_mem_axis_pair (p : Fin 3) (a : Fin C.names) {X : Type*} [AddCommGroup X]
    [Module R X] (w : Fin n → X) : ∃ u v, smulVec (C.labelMatrix x (C.graph p a)) w =
      put (source p) u + put (target p) v :=
  ⟨w, _, smulVec_graph C x w p a⟩

theorem axis_mem_axis_pair {s t i : Fin 3} (hi : i = s ∨ i = t) {X : Type*} [AddCommGroup X]
    [Module R X] (w : Fin n → X) :
    ∃ u v, smulVec (C.labelMatrix x (C.axis i)) w = put s u + put t v := by
  rcases hi with rfl | rfl
  · exact ⟨w, 0, by rw [smulVec_axis, put_zero, add_zero]⟩
  · exact ⟨0, w, by rw [smulVec_axis, put_zero, zero_add]⟩

theorem spanDim_axes (s t : Fin 3) (hst : s ≠ t) :
    C.spanDim x r {C.axis s, C.axis t} = n + n := by
  refine C.spanDim_axis_pair x r hst _ (by simp) (by simp) fun X _ _ l hl w => ?_
  simp only [Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with rfl | rfl
  · exact C.axis_mem_axis_pair x (Or.inl rfl) w
  · exact C.axis_mem_axis_pair x (Or.inr rfl) w

end Circuit

end B0179
