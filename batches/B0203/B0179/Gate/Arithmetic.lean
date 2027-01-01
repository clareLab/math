module

public import B0179.Gate.Evaluation

@[expose] public noncomputable section

namespace B0179

open B0177

open Matrix PPFormula RankProfile

universe u

namespace Circuit

variable {R : Type u} [Ring R] {n : ℕ} (C : Circuit) (x : Fin C.names → RM R n n)
  (r : SylvesterRank R)

theorem spanDim_pair' {l₁ l₂ : C.Label} (T : Finset C.Label) (h₁ : l₁ ∈ T) (h₂ : l₂ ∈ T)
    (hT : ∀ (X : Type u) [AddCommGroup X] [Module R X] (l : C.Label), l ∈ T →
      ∀ w : Fin n → X, ∃ u v, smulVec (C.labelMatrix x l) w =
        smulVec (C.labelMatrix x l₁) u + smulVec (C.labelMatrix x l₂) v)
    (hI : ∀ (X : Type u) [AddCommGroup X] [Module R X] (u v : Fin n → X),
      smulVec (C.labelMatrix x l₁) u + smulVec (C.labelMatrix x l₂) v = 0 → u = 0 ∧ v = 0) :
    C.spanDim x r T = n + n := by
  rw [spanDim, dim_span_pair _ r T h₁ h₂ hT, rankOn_fromCols_of_injective r _ _ hI]

theorem evaluate_productDefect (a b c : Fin C.names) :
    evaluate (C.productDefect a b c) (profile r (C.matrixConfiguration x)) =
      r.rank (x c - x b * x a) := by
  have e₁ : C.spanDim x r {C.graph 0 a, C.graph 1 b} = n + n :=
    C.spanDim_pair x r (l₁ := C.graph 0 a) (l₂ := C.graph 1 b) _ (by simp) (by simp)
      (by intro l hl; simpa using hl) fun X _ _ u v h => by
        rw [smulVec_graph_zero, smulVec_graph_one, vec_add, vec_eq_zero] at h
        obtain ⟨h₀, h₁, -⟩ := h
        rw [add_zero] at h₀
        subst h₀
        rw [smulVec_zero, neg_zero, zero_add] at h₁
        exact ⟨rfl, h₁⟩
  have hk : r.rankOn (fromCols (fromCols (C.labelMatrix x (C.graph 0 a))
      (C.labelMatrix x (C.graph 1 b))) (C.labelMatrix x (C.graph 2 c))) =
        n + n + r.rank (x c - x b * x a) := by
    refine rankOn_fromCols₃_of_kernel r _ _ _ (x a) (-1) _ fun X _ _ u v s => ?_
    rw [smulVec_graph_zero, smulVec_graph_one, smulVec_graph_two, vec_add, vec_add, vec_eq_zero]
    simp only [add_zero, zero_add]
    constructor
    · rintro ⟨h₀, h₁, h₂⟩
      have hs : s = -u := eq_neg_of_add_eq_zero_right h₀
      have hv : v = smulVec (x a) u := (neg_add_eq_zero.mp h₁).symm
      subst hs hv
      refine ⟨?_, rfl, by rw [neg_smulVec, one_smulVec]⟩
      rw [smulVec_neg, neg_neg] at h₂
      rw [sub_smulVec, mul_smulVec, sub_eq_add_neg, add_comm]
      exact h₂
    · rintro ⟨hY, rfl, rfl⟩
      rw [sub_smulVec, mul_smulVec, sub_eq_add_neg, add_comm] at hY
      rw [neg_smulVec, one_smulVec, smulVec_neg, neg_neg]
      exact ⟨add_neg_cancel u, neg_add_cancel _, hY⟩
  have e₂ : C.spanDim x r ({C.graph 2 c} ∪ {C.graph 0 a, C.graph 1 b}) =
      n + n + r.rank (x c - x b * x a) := by
    rw [spanDim, dim_span_triple (l₁ := C.graph 0 a) (l₂ := C.graph 1 b) (l₃ := C.graph 2 c)
      _ r _ (by simp) (by simp) (by simp)
      (fun X _ _ l hl w => exists_triple _ (by simp at hl; tauto) w), hk]
  rw [productDefect, evaluate_condForm, e₁, e₂]
  ring

theorem evaluate_rankForm (a : Fin C.names) :
    evaluate (C.rankForm a) (profile r (C.matrixConfiguration x)) = r.rank (x a) := by
  have hk : r.rankOn (fromCols (C.labelMatrix x (C.graph 0 a)) (C.labelMatrix x (C.axis 0))) =
      n + r.rank (x a) := by
    refine rankOn_fromCols_of_kernel r _ _ (-1) _ fun X _ _ u v => ?_
    rw [smulVec_graph_zero, smulVec_axis_zero, vec_add, vec_eq_zero]
    simp only [add_zero]
    constructor
    · rintro ⟨h₀, h₁, -⟩
      refine ⟨neg_eq_zero.mp h₁, ?_⟩
      rw [neg_smulVec, one_smulVec]
      exact eq_neg_of_add_eq_zero_right h₀
    · rintro ⟨hY, rfl⟩
      rw [neg_smulVec, one_smulVec, hY, neg_zero]
      exact ⟨add_neg_cancel u, rfl, trivial⟩
  have e : C.spanDim x r ({C.graph 0 a} ∪ {C.axis 0}) = n + r.rank (x a) := by
    rw [spanDim, dim_span_pair (l₁ := C.graph 0 a) (l₂ := C.axis 0) _ r _ (by simp) (by simp)
      (fun X _ _ l hl w => exists_pair _ (by simpa using hl) w), hk]
  rw [rankForm, evaluate_condForm, e, C.spanDim_singleton]
  ring

end Circuit

end B0179
