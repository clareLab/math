module

public import B0104.Selection

@[expose] public section

namespace B0104

open Finset
open scoped Classical

theorem rank_le_card_of_apply_eq_zero {I J : Type*} [Fintype I] [Fintype J]
    (M : Matrix I J ℝ) (B : Finset J) (h : ∀ i, ∀ j ∉ B, M i j = 0) : M.rank ≤ B.card := by
  set d : J → ℝ := fun j => if j ∈ B then 1 else 0 with hd
  have hM : M = M * Matrix.diagonal d := by
    ext i j
    rw [Matrix.mul_diagonal]
    by_cases hj : j ∈ B
    · simp [hd, hj]
    · simp [hd, hj, h i j hj]
  calc M.rank = (M * Matrix.diagonal d).rank := by rw [← hM]
    _ ≤ (Matrix.diagonal d).rank := Matrix.rank_mul_le_right _ _
    _ = Fintype.card {j // d j ≠ 0} := Matrix.rank_diagonal _
    _ = B.card := by
      rw [Fintype.card_subtype]
      congr 1
      ext j
      by_cases hj : j ∈ B <;> simp [hd, hj]

theorem exists_cover_le {I J : Type*} [Fintype I] [Fintype J] (A : I → J → Prop) (a : I → ℝ)
    (W M : Matrix I J ℝ) (hW : ∀ i, a i ^ 2 ≤ ∑ j, W i j ^ 2 ∧ ∀ j, W i j ≠ 0 → A i j) :
    ∃ B : Finset J, B.card ≤ M.rank ∧
      ∑ i ∈ univ.filter (fun i => ∀ j ∈ B, ¬ A i j), a i ^ 2 ≤
        ∑ i, ∑ j, (W i j - M i j) ^ 2 := by
  obtain ⟨B, hB, hsum⟩ := uncoveredMassBound W M
  refine ⟨B, hB, le_trans ?_ hsum⟩
  calc ∑ i ∈ univ.filter (fun i => ∀ j ∈ B, ¬ A i j), a i ^ 2
      ≤ ∑ i ∈ univ.filter (fun i => ∀ j ∈ B, ¬ A i j), ∑ j, W i j ^ 2 :=
        Finset.sum_le_sum fun i _ => (hW i).1
    _ ≤ ∑ i ∈ univ.filter (fun i => ∀ j ∈ B, W i j = 0), ∑ j, W i j ^ 2 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro i hi
        simp only [mem_filter, mem_univ, true_and] at hi ⊢
        intro j hj
        by_contra hne
        exact hi j hj ((hW i).2 j hne)
      · intro i _ _
        exact Finset.sum_nonneg fun j _ => sq_nonneg _

open Classical in
noncomputable def chosenColumn {I J : Type*} (A : I → J → Prop) (B : Finset J) (i : I) :
    Option J :=
  if h : ∃ j ∈ B, A i j then some h.choose else if h' : ∃ j, A i j then some h'.choose else none

theorem chosenColumn_spec {I J : Type*} {A : I → J → Prop} {B : Finset J} {i : I} {j : J}
    (h : chosenColumn A B i = some j) : A i j := by
  unfold chosenColumn at h
  split_ifs at h with h1 h2
  · obtain rfl := Option.some.inj h
    exact h1.choose_spec.2
  · obtain rfl := Option.some.inj h
    exact h2.choose_spec

theorem chosenColumn_eq_none {I J : Type*} {A : I → J → Prop} {B : Finset J} {i : I}
    (h : chosenColumn A B i = none) : ¬ ∃ j, A i j := by
  unfold chosenColumn at h
  split_ifs at h with h1 h2
  exact h2

theorem chosenColumn_mem {I J : Type*} {A : I → J → Prop} {B : Finset J} {i : I}
    (h : ∃ j ∈ B, A i j) : ∃ j ∈ B, chosenColumn A B i = some j := by
  refine ⟨h.choose, h.choose_spec.1, ?_⟩
  unfold chosenColumn
  rw [dite_eq_left h]

theorem sum_ite_eq_sq {J : Type*} [Fintype J] (j₀ : J) (x : ℝ) :
    ∑ j, (if j₀ = j then x else 0) ^ 2 = x ^ 2 := by
  rw [Finset.sum_eq_single j₀]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · intro h
    exact absurd (mem_univ j₀) h

theorem sum_ite_sub_ite_sq {J : Type*} [Fintype J] (j₀ : J) (B : Finset J) (x : ℝ) :
    ∑ j, ((if j₀ = j then x else 0) - if j ∈ B then (if j₀ = j then x else 0) else 0) ^ 2 =
      if j₀ ∈ B then 0 else x ^ 2 := by
  rw [Finset.sum_eq_single j₀]
  · by_cases h : j₀ ∈ B <;> simp [h]
  · intro j _ hj
    simp [Ne.symm hj]
  · intro h
    exact absurd (mem_univ j₀) h

theorem exists_realisation {I J : Type*} [Fintype I] [Fintype J] (A : I → J → Prop)
    (a : I → ℝ) (ha : ∀ i, a i ≠ 0 → ∃ j, A i j) (B : Finset J) :
    ∃ W M : Matrix I J ℝ, (∀ i, a i ^ 2 ≤ ∑ j, W i j ^ 2 ∧ ∀ j, W i j ≠ 0 → A i j) ∧
      (∀ i, ∀ j ∉ B, M i j = 0) ∧
        ∑ i, ∑ j, (W i j - M i j) ^ 2 =
          ∑ i ∈ univ.filter (fun i => ∀ j ∈ B, ¬ A i j), a i ^ 2 := by
  have hzero : ∀ i, chosenColumn A B i = none → a i = 0 := fun i hc => by
    by_contra hne
    exact chosenColumn_eq_none hc (ha i hne)
  refine ⟨fun i j => if chosenColumn A B i = some j then a i else 0,
    fun i j => if j ∈ B then (if chosenColumn A B i = some j then a i else 0) else 0,
    fun i => ⟨?_, ?_⟩, ?_, ?_⟩
  · dsimp only
    rcases hc : chosenColumn A B i with _ | j₀
    · simp [hzero i hc]
    · simp only [Option.some.injEq]
      exact (sum_ite_eq_sq j₀ (a i)).ge
  · dsimp only
    intro j h
    by_cases hc : chosenColumn A B i = some j
    · exact chosenColumn_spec hc
    · simp [hc] at h
  · dsimp only
    intro i j hj
    simp [hj]
  · dsimp only
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases hc : chosenColumn A B i with _ | j₀
    · simp [hzero i hc]
    · simp only [Option.some.injEq]
      rw [sum_ite_sub_ite_sq]
      by_cases hj₀ : j₀ ∈ B
      · have hP : ¬ ∀ j ∈ B, ¬ A i j := fun hP => hP j₀ hj₀ (chosenColumn_spec hc)
        rw [ite_eq_left hj₀, ite_eq_right hP]
      · have hP : ∀ j ∈ B, ¬ A i j := by
          intro j hj hAj
          obtain ⟨k, hk, hck⟩ := chosenColumn_mem ⟨j, hj, hAj⟩
          rw [hc] at hck
          exact hj₀ (Option.some.inj hck ▸ hk)
        rw [ite_eq_right hj₀, ite_eq_left hP]

theorem supportRestrictedApproximation {I J : Type*} [Fintype I] [Fintype J]
    (A : I → J → Prop) (a : I → ℝ) (ha : ∀ i, a i ≠ 0 → ∃ j, A i j) (r : ℕ) (D : ℝ) :
    (∃ W M : Matrix I J ℝ, (∀ i, a i ^ 2 ≤ ∑ j, W i j ^ 2 ∧ ∀ j, W i j ≠ 0 → A i j) ∧
        M.rank ≤ r ∧ ∑ i, ∑ j, (W i j - M i j) ^ 2 ≤ D) ↔
      ∃ B : Finset J, B.card ≤ r ∧
        ∑ i ∈ univ.filter (fun i => ∀ j ∈ B, ¬ A i j), a i ^ 2 ≤ D := by
  constructor
  · rintro ⟨W, M, hW, hM, hD⟩
    obtain ⟨B, hB, hsum⟩ := exists_cover_le A a W M hW
    exact ⟨B, hB.trans hM, hsum.trans hD⟩
  · rintro ⟨B, hB, hD⟩
    obtain ⟨W, M, hW, hM, heq⟩ := exists_realisation A a ha B
    exact ⟨W, M, hW, (rank_le_card_of_apply_eq_zero M B hM).trans hB, heq.le.trans hD⟩

end B0104
