module

public import B0179.Gate.Defect

@[expose] public noncomputable section

namespace B0179

open B0177

open Matrix PPFormula RankProfile

universe u

namespace Circuit

variable {R : Type u} [Ring R] {n : ℕ}

theorem sub_smulVec {ι κ : Type*} [Fintype κ] {M : Type*} [AddCommGroup M] [Module R M]
    (A B : Matrix ι κ R) (y : κ → M) : smulVec (A - B) y = smulVec A y - smulVec B y := by
  rw [sub_eq_add_neg, add_smulVec, neg_smulVec, sub_eq_add_neg]

section Generic

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ν : Type} [Fintype ν] (L : ι → Matrix ν (Fin n) R)
  {M : Type*} [AddCommGroup M] [Module R M]

omit [Fintype ι] [DecidableEq ι] [Fintype ν] in
theorem exists_pair {l l₁ l₂ : ι} (h : l = l₁ ∨ l = l₂) (w : Fin n → M) :
    ∃ u v, smulVec (L l) w = smulVec (L l₁) u + smulVec (L l₂) v := by
  rcases h with rfl | rfl
  · exact ⟨w, 0, by rw [smulVec_zero, add_zero]⟩
  · exact ⟨0, w, by rw [smulVec_zero, zero_add]⟩

omit [Fintype ι] [DecidableEq ι] [Fintype ν] in
theorem exists_triple {l l₁ l₂ l₃ : ι} (h : l = l₁ ∨ l = l₂ ∨ l = l₃) (w : Fin n → M) :
    ∃ u v s, smulVec (L l) w = smulVec (L l₁) u + smulVec (L l₂) v + smulVec (L l₃) s := by
  rcases h with rfl | rfl | rfl
  · exact ⟨w, 0, 0, by rw [smulVec_zero, smulVec_zero, add_zero, add_zero]⟩
  · exact ⟨0, w, 0, by rw [smulVec_zero, smulVec_zero, add_zero, zero_add]⟩
  · exact ⟨0, 0, w, by rw [smulVec_zero, smulVec_zero, add_zero, zero_add]⟩

end Generic

variable (C : Circuit) (x : Fin C.names → RM R n n) (r : SylvesterRank R)

section Values

variable {M : Type*} [AddCommGroup M] [Module R M] (y : Fin n → M)

theorem smulVec_axis_zero : smulVec (C.labelMatrix x (C.axis 0)) y = vec y 0 0 := by
  simp [labelMatrix, axis, smulVec_blocks, one_smulVec, zero_smulVec]

theorem smulVec_axis_one : smulVec (C.labelMatrix x (C.axis 1)) y = vec 0 y 0 := by
  simp [labelMatrix, axis, smulVec_blocks, one_smulVec, zero_smulVec]

theorem smulVec_axis_two : smulVec (C.labelMatrix x (C.axis 2)) y = vec 0 0 y := by
  simp [labelMatrix, axis, smulVec_blocks, one_smulVec, zero_smulVec]

theorem smulVec_graph_zero (a : Fin C.names) :
    smulVec (C.labelMatrix x (C.graph 0 a)) y = vec y (-smulVec (x a) y) 0 := by
  simp [labelMatrix, graph, smulVec_blocks, one_smulVec, zero_smulVec, neg_smulVec]

theorem smulVec_graph_one (a : Fin C.names) :
    smulVec (C.labelMatrix x (C.graph 1 a)) y = vec 0 y (-smulVec (x a) y) := by
  simp [labelMatrix, graph, smulVec_blocks, one_smulVec, zero_smulVec, neg_smulVec]

theorem smulVec_graph_two (a : Fin C.names) :
    smulVec (C.labelMatrix x (C.graph 2 a)) y = vec y 0 (-smulVec (x a) y) := by
  simp [labelMatrix, graph, smulVec_blocks, one_smulVec, zero_smulVec, neg_smulVec]

theorem smulVec_adder_vec (g : Fin C.addGates) :
    smulVec (C.labelMatrix x (C.adder g)) y =
      vec y (-smulVec (x (C.addGate g).1) y) (-smulVec (x (C.addGate g).2.1) y) := by
  simp [labelMatrix, adder, smulVec_blocks, one_smulVec, neg_smulVec]

end Values

theorem spanDim_pair {l₁ l₂ : C.Label} (T : Finset C.Label) (h₁ : l₁ ∈ T) (h₂ : l₂ ∈ T)
    (hT : ∀ l ∈ T, l = l₁ ∨ l = l₂)
    (hI : ∀ (X : Type u) [AddCommGroup X] [Module R X] (u v : Fin n → X),
      smulVec (C.labelMatrix x l₁) u + smulVec (C.labelMatrix x l₂) v = 0 → u = 0 ∧ v = 0) :
    C.spanDim x r T = n + n := by
  rw [spanDim, dim_span_pair _ r T h₁ h₂ fun X _ _ l hl w => exists_pair _ (hT l hl) w,
    rankOn_fromCols_of_injective r _ _ hI]

theorem spanDim_axis_pair_of_mem {s t : Fin 3} (hst : s ≠ t) (T : Finset C.Label)
    (hs : C.axis s ∈ T) (ht : C.axis t ∈ T) (p : Fin 3) (a : Fin C.names)
    (hp : source p = s) (hp' : target p = t)
    (hT : ∀ l ∈ T, l = C.graph p a ∨ l = C.axis s ∨ l = C.axis t) :
    C.spanDim x r T = n + n := by
  refine C.spanDim_axis_pair x r hst T hs ht fun X _ _ l hl w => ?_
  rcases hT l hl with rfl | rfl | rfl
  · rw [← hp, ← hp']
    exact C.graph_mem_axis_pair x p a w
  · exact C.axis_mem_axis_pair x (Or.inl rfl) w
  · exact C.axis_mem_axis_pair x (Or.inr rfl) w

theorem evaluate_graphDefect (p : Fin 3) (a : Fin C.names) :
    evaluate (C.graphDefect p a) (profile r (C.matrixConfiguration x)) = 0 := by
  have hst := source_ne_target p
  set G := C.graph p a
  set S := C.axis (source p)
  set T := C.axis (target p)
  have e₁ : C.spanDim x r ({G} ∪ {S, T}) = n + n :=
    C.spanDim_axis_pair_of_mem x r hst _ (by simp [S]) (by simp [T]) p a rfl rfl
      (by intro l hl; simp at hl; tauto)
  have e₂ : C.spanDim x r {S, T} = n + n := C.spanDim_axes x r _ _ hst
  have e₃ : C.spanDim x r ({G} ∪ {T}) = n + n :=
    C.spanDim_pair x r (l₁ := G) (l₂ := T) _ (by simp) (by simp)
      (by intro l hl; simpa using hl) fun X _ _ u v h =>
        C.graph_axis_injective x p a hst.symm u v h
  have e₄ : C.spanDim x r ({S, T} ∪ ({G} ∪ {T})) = n + n :=
    C.spanDim_axis_pair_of_mem x r hst _ (by simp [S]) (by simp [T]) p a rfl rfl
      (by intro l hl; simp at hl; tauto)
  rw [graphDefect, evaluate_complementForm, e₁, e₂, e₃, e₄, C.spanDim_singleton,
    C.spanDim_singleton]
  ring

theorem evaluate_identityDefect (hx : x C.one = 1) (p : Fin 3) :
    evaluate (C.identityDefect p) (profile r (C.matrixConfiguration x)) = 0 := by
  have hst := source_ne_target p
  set G := C.graph p C.one
  set S := C.axis (source p)
  set T := C.axis (target p)
  have e₁ : C.spanDim x r ({G} ∪ {S, T}) = n + n :=
    C.spanDim_axis_pair_of_mem x r hst _ (by simp [S]) (by simp [T]) p C.one rfl rfl
      (by intro l hl; simp at hl; tauto)
  have e₂ : C.spanDim x r {S, T} = n + n := C.spanDim_axes x r _ _ hst
  have e₃ : C.spanDim x r ({G} ∪ {S}) = n + n :=
    C.spanDim_pair x r (l₁ := G) (l₂ := S) _ (by simp) (by simp)
      (by intro l hl; simpa using hl) fun X _ _ u v h =>
        C.graph_one_axis_injective x hx p u v h
  have e₄ : C.spanDim x r ({S, T} ∪ ({G} ∪ {S})) = n + n :=
    C.spanDim_axis_pair_of_mem x r hst _ (by simp [S]) (by simp [T]) p C.one rfl rfl
      (by intro l hl; simp at hl; tauto)
  rw [identityDefect, evaluate_complementForm, e₁, e₂, e₃, e₄, C.spanDim_singleton,
    C.spanDim_singleton]
  ring

theorem evaluate_axisDefect :
    evaluate C.axisDefect (profile r (C.matrixConfiguration x)) = 0 := by
  have e₁ : C.spanDim x r ({C.axis 0} ∪ {C.axis 1}) = n + n :=
    C.spanDim_pair x r (l₁ := C.axis 0) (l₂ := C.axis 1) _ (by simp) (by simp)
      (by intro l hl; simpa using hl) fun X _ _ u v h =>
        C.axis_pair_injective x (by decide) u v h
  have e₂ : C.spanDim x r {C.axis 0, C.axis 1} = n + n := C.spanDim_axes x r 0 1 (by decide)
  have e₃ : C.spanDim x r ({C.axis 0, C.axis 1} ∪ {C.axis 2}) = n + n + n :=
    C.spanDim_full x r _ (by simp) (by simp) (by simp)
  have e₄ : C.spanDim x r (Finset.univ ∪ {C.axis 0, C.axis 1, C.axis 2}) = n + n + n :=
    C.spanDim_full x r _ (by simp) (by simp) (by simp)
  have e₅ : C.spanDim x r {C.axis 0, C.axis 1, C.axis 2} = n + n + n :=
    C.spanDim_full x r _ (by simp) (by simp) (by simp)
  rw [axisDefect, evaluate_add, evaluate_add, evaluate_mutualForm, evaluate_mutualForm,
    evaluate_condForm, e₁, e₂, e₃, e₄, e₅, C.spanDim_singleton, C.spanDim_singleton,
    C.spanDim_singleton]
  ring

end Circuit

end B0179
