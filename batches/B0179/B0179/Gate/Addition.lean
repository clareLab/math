module

public import B0179.Gate.Arithmetic

@[expose] public noncomputable section

namespace B0179

open B0177

open Matrix PPFormula RankProfile

universe u

namespace Circuit

variable {R : Type u} [Ring R] {n : ℕ} (C : Circuit) (x : Fin C.names → RM R n n)
  (r : SylvesterRank R)

theorem evaluate_adderDefect (hx : x C.one = 1) (g : Fin C.addGates) :
    evaluate (C.adderDefect g) (profile r (C.matrixConfiguration x)) =
      r.rank (x (C.addGate g).2.2 - x (C.addGate g).1 - x (C.addGate g).2.1) := by
  set K := C.adder g
  set a := (C.addGate g).1
  set b := (C.addGate g).2.1
  set c := (C.addGate g).2.2
  have hK {X : Type u} [AddCommGroup X] [Module R X] (w : Fin n → X) :
      smulVec (C.labelMatrix x K) w = vec w (-smulVec (x a) w) (-smulVec (x b) w) :=
    C.smulVec_adder_vec x w g
  have e₁ : C.spanDim x r ({K} ∪ {C.axis 1, C.axis 2}) = n + n + n := by
    rw [spanDim, dim_span_triple (l₁ := K) (l₂ := C.axis 1) (l₃ := C.axis 2) _ r _ (by simp)
      (by simp) (by simp) (fun X _ _ l hl w => exists_triple _ (by simp at hl; tauto) w),
      rankOn_fromCols₃_of_injective r _ _ _ fun X _ _ u v s h => ?_]
    rw [hK, smulVec_axis_one, smulVec_axis_two, vec_add, vec_add, vec_eq_zero] at h
    simp only [add_zero] at h
    obtain ⟨h₀, h₁, h₂⟩ := h
    subst h₀
    rw [smulVec_zero, neg_zero, zero_add] at h₁ h₂
    exact ⟨rfl, h₁, h₂⟩
  have e₂ : C.spanDim x r ({K} ∪ {C.graph 0 a, C.axis 2}) = n + n :=
    C.spanDim_pair' x r (l₁ := C.graph 0 a) (l₂ := C.axis 2) _ (by simp) (by simp)
      (fun X _ _ l hl w => by
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl | rfl
        · refine ⟨w, -smulVec (x b) w, ?_⟩
          rw [hK, smulVec_graph_zero, smulVec_axis_two, vec_add]
          simp only [add_zero, zero_add]
        · exact exists_pair _ (Or.inl rfl) w
        · exact exists_pair _ (Or.inr rfl) w)
      fun X _ _ u v h => C.graph_axis_injective x 0 a (by decide) u v h
  have e₃ : C.spanDim x r {C.graph 0 a, C.axis 2} = n + n :=
    C.spanDim_pair x r (l₁ := C.graph 0 a) (l₂ := C.axis 2) _ (by simp) (by simp)
      (by intro l hl; simpa using hl) fun X _ _ u v h =>
        C.graph_axis_injective x 0 a (by decide) u v h
  have e₄ : C.spanDim x r ({K} ∪ {C.graph 2 b, C.axis 1}) = n + n :=
    C.spanDim_pair' x r (l₁ := C.graph 2 b) (l₂ := C.axis 1) _ (by simp) (by simp)
      (fun X _ _ l hl w => by
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl | rfl
        · refine ⟨w, -smulVec (x a) w, ?_⟩
          rw [hK, smulVec_graph_two, smulVec_axis_one, vec_add]
          simp only [add_zero, zero_add]
        · exact exists_pair _ (Or.inl rfl) w
        · exact exists_pair _ (Or.inr rfl) w)
      fun X _ _ u v h => C.graph_axis_injective x 2 b (by decide) u v h
  have e₅ : C.spanDim x r {C.graph 2 b, C.axis 1} = n + n :=
    C.spanDim_pair x r (l₁ := C.graph 2 b) (l₂ := C.axis 1) _ (by simp) (by simp)
      (by intro l hl; simpa using hl) fun X _ _ u v h =>
        C.graph_axis_injective x 2 b (by decide) u v h
  have e₆ : C.spanDim x r {C.graph 2 c, C.graph 1 C.one} = n + n :=
    C.spanDim_pair x r (l₁ := C.graph 2 c) (l₂ := C.graph 1 C.one) _ (by simp) (by simp)
      (by intro l hl; simpa using hl) fun X _ _ u v h => by
        rw [smulVec_graph_two, smulVec_graph_one, vec_add, vec_eq_zero] at h
        obtain ⟨h₀, h₁, -⟩ := h
        rw [add_zero] at h₀
        rw [zero_add] at h₁
        exact ⟨h₀, h₁⟩
  have hk : r.rankOn (fromCols (fromCols (C.labelMatrix x K) (C.labelMatrix x (C.graph 2 c)))
      (C.labelMatrix x (C.graph 1 C.one))) = n + n + r.rank (x c - x a - x b) := by
    refine rankOn_fromCols₃_of_kernel r _ _ _ (-1) (x a) _ fun X _ _ u v s => ?_
    rw [hK, smulVec_graph_two, smulVec_graph_one, hx, one_smulVec, vec_add, vec_add,
      vec_eq_zero]
    simp only [add_zero]
    constructor
    · rintro ⟨h₀, h₁, h₂⟩
      have hv : v = -u := eq_neg_of_add_eq_zero_right h₀
      have hs : s = smulVec (x a) u := (neg_add_eq_zero.mp h₁).symm
      subst hv hs
      refine ⟨?_, by rw [neg_smulVec, one_smulVec], rfl⟩
      rw [smulVec_neg, neg_neg] at h₂
      rw [sub_smulVec, sub_smulVec, ← h₂]
      abel
    · rintro ⟨hY, rfl, rfl⟩
      rw [sub_smulVec, sub_smulVec] at hY
      rw [neg_smulVec, one_smulVec, smulVec_neg, neg_neg]
      refine ⟨add_neg_cancel u, neg_add_cancel _, ?_⟩
      rw [show -smulVec (x b) u + smulVec (x c) u + -smulVec (x a) u =
        smulVec (x c) u - smulVec (x a) u - smulVec (x b) u by abel]
      exact hY
  have e₇ : C.spanDim x r ({K} ∪ {C.graph 2 c, C.graph 1 C.one}) =
      n + n + r.rank (x c - x a - x b) := by
    rw [spanDim, dim_span_triple (l₁ := K) (l₂ := C.graph 2 c) (l₃ := C.graph 1 C.one)
      _ r _ (by simp) (by simp) (by simp)
      (fun X _ _ l hl w => exists_triple _ (by simp at hl; tauto) w), hk]
  have e₈ : C.spanDim x r ({K} ∪ Finset.univ) = n + n + n :=
    C.spanDim_full x r _ (by simp) (by simp) (by simp)
  have e₉ : C.spanDim x r Finset.univ = n + n + n :=
    C.spanDim_full x r _ (by simp) (by simp) (by simp)
  have e₁₀ : C.spanDim x r (Finset.univ ∪ ({K} ∪ {C.axis 1, C.axis 2})) = n + n + n :=
    C.spanDim_full x r _ (by simp) (by simp) (by simp)
  rw [adderDefect, evaluate_add, evaluate_add, evaluate_add, evaluate_complementForm,
    evaluate_condForm, evaluate_condForm, evaluate_condForm, e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉,
    e₁₀, C.spanDim_singleton, C.spanDim_axes x r 1 2 (by decide)]
  ring

theorem evaluate_defect (hx : x C.one = 1) :
    evaluate C.defect (profile r (C.matrixConfiguration x)) =
      ∑ g, r.rank (x (C.mulGate g).2.2 - x (C.mulGate g).2.1 * x (C.mulGate g).1) +
        ∑ g, r.rank (x (C.addGate g).2.2 - x (C.addGate g).1 - x (C.addGate g).2.1) := by
  simp only [defect, evaluate_add, evaluate_sum, C.evaluate_axisDefect x r,
    C.evaluate_graphDefect x r, C.evaluate_identityDefect x r hx, C.evaluate_productDefect x r,
    C.evaluate_adderDefect x r hx, hx, one_mul, mul_one, sub_self, r.rank_zero,
    Finset.sum_const_zero, add_zero, zero_add]

end Circuit

end B0179
