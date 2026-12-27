module

public import B0152.Multigraph.Girth
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace B0152

open B0073 Finset

variable {V A : Type*} [Fintype V] [DecidableEq V] {ends : A → V × V}

open Classical in
noncomputable def ball (ends : A → V × V) (S : Set A) (x : V) (R : ℕ) : Finset V :=
  univ.filter fun y => ∃ s : List (A × V), IsWalk ends x s y ∧ (∀ q ∈ s, q.1 ∈ S) ∧ s.length ≤ R

open Classical in
noncomputable def neighborSet (ends : A → V × V) (S : Set A) (z : V) : Finset V :=
  univ.filter fun y => ∃ a ∈ S, Joins ends a z y

variable {S : Set A}

omit [DecidableEq V] in
theorem mem_ball {x y : V} {R : ℕ} : y ∈ ball ends S x R ↔
    ∃ s : List (A × V), IsWalk ends x s y ∧ (∀ q ∈ s, q.1 ∈ S) ∧ s.length ≤ R := by
  classical
  simp [ball]

omit [DecidableEq V] in
theorem mem_neighborSet {z y : V} : y ∈ neighborSet ends S z ↔ ∃ a ∈ S, Joins ends a z y := by
  classical
  simp [neighborSet]

omit [DecidableEq V] in
theorem mem_ball_of_not_walkBound {x y : V} {R : ℕ} (h : ¬ WalkBound ends S x y (R + 1)) :
    y ∈ ball ends S x R := by
  rw [mem_ball]
  unfold WalkBound at h
  push Not at h
  obtain ⟨s, hs, hm, hl⟩ := h
  exact ⟨s, hs, hm, by omega⟩

theorem card_ball_le {Δ : ℕ} (hΔ : ∀ z, (neighborSet ends S z).card ≤ Δ) (x : V) (R : ℕ) :
    (ball ends S x R).card ≤ (Δ + 1) ^ R := by
  induction R with
  | zero =>
    have hsub : ball ends S x 0 ⊆ {x} := by
      intro y hy
      obtain ⟨s, hs, -, hl⟩ := mem_ball.1 hy
      have : s = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst this
      cases hs
      exact mem_singleton_self _
    simpa using card_le_card hsub
  | succ R ih =>
    have hsub : ball ends S x (R + 1) ⊆
        ball ends S x R ∪ (ball ends S x R).biUnion (neighborSet ends S) := by
      intro y hy
      obtain ⟨s, hs, hm, hl⟩ := mem_ball.1 hy
      rcases List.eq_nil_or_concat s with rfl | ⟨s', q, rfl⟩
      · exact mem_union_left _ (mem_ball.2 ⟨[], hs, by simp, by simp⟩)
      · simp only [List.concat_eq_append] at hs hm hl
        obtain ⟨z, hz, hq⟩ := IsWalk.of_append hs
        refine mem_union_right _ (mem_biUnion.2 ⟨z, mem_ball.2 ⟨s', hz,
          fun r hr => hm r (List.mem_append_left _ hr), ?_⟩, ?_⟩)
        · simp only [List.length_append, List.length_singleton] at hl
          omega
        · obtain ⟨a, w⟩ := q
          cases hq with
          | cons ha hn =>
            cases hn
            exact mem_neighborSet.2 ⟨a, hm (a, y) (by simp), ha⟩
    calc (ball ends S x (R + 1)).card
        ≤ (ball ends S x R ∪ (ball ends S x R).biUnion (neighborSet ends S)).card :=
          card_le_card hsub
      _ ≤ (ball ends S x R).card + ∑ z ∈ ball ends S x R, (neighborSet ends S z).card :=
          (card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _)
      _ ≤ (ball ends S x R).card + ∑ _z ∈ ball ends S x R, Δ :=
          Nat.add_le_add_left (sum_le_sum fun z _ => hΔ z) _
      _ = (Δ + 1) * (ball ends S x R).card := by
          rw [sum_const, smul_eq_mul]
          ring
      _ ≤ (Δ + 1) * (Δ + 1) ^ R := Nat.mul_le_mul_left _ ih
      _ = (Δ + 1) ^ (R + 1) := by ring

end B0152
