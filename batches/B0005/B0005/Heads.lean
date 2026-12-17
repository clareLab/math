module

public import B0005.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace B0005

open Statements

open Finset

variable {D : Finset Term} {r b : Nat}

theorem heads (cut : ∀ p : Term, ∃ A : Finset Literal, A.card ≤ b ∧
    ∀ t ∈ D, p ⊂ t → ∃ l ∈ A, l ∈ t ∧ l ∉ p) (j : Nat) :
    ∃ H : Finset Term, H.card ≤ (b + 1) ^ j ∧ (∀ p ∈ H, p.card ≤ j) ∧
      ∀ t ∈ D, ∃ p ∈ H, p ⊆ t ∧ (p = t ∨ p.card = j) := by
  induction j with
  | zero =>
    exact ⟨{∅}, by simp, by simp, fun t _ => ⟨∅, by simp⟩⟩
  | succ j ih =>
    obtain ⟨H, size, depth, cover⟩ := ih
    obtain ⟨A, bound⟩ := Classical.axiomOfChoice cut
    let children (p : Term) := insert p ((A p).image fun l => insert l p)
    refine ⟨H.biUnion children, ?_, ?_, ?_⟩
    · rw [Nat.pow_succ]
      refine (card_biUnion_le_card_mul H children (b + 1) ?_).trans (Nat.mul_le_mul_right _ size)
      exact fun p _ => (card_insert_le _ _).trans
        (Nat.add_le_add_right (card_image_le.trans (bound p).1) 1)
    · intro q hq
      obtain ⟨p, hp, child⟩ := mem_biUnion.mp hq
      rcases mem_insert.mp child with rfl | added
      · exact Nat.le_succ_of_le (depth _ hp)
      obtain ⟨l, _, rfl⟩ := mem_image.mp added
      exact (card_insert_le _ _).trans (Nat.succ_le_succ (depth p hp))
    · intro t ht
      obtain ⟨p, hp, sub, level⟩ := cover t ht
      by_cases done : p = t
      · exact ⟨p, mem_biUnion.mpr ⟨p, hp, mem_insert_self _ _⟩, sub, .inl done⟩
      obtain ⟨l, hl, inside, fresh⟩ :=
        (bound p).2 t ht (Finset.ssubset_iff_subset_ne.mpr ⟨sub, done⟩)
      refine ⟨insert l p, mem_biUnion.mpr ⟨p, hp, ?_⟩, insert_subset inside sub, .inr ?_⟩
      · exact mem_insert_of_mem (mem_image_of_mem _ hl)
      · rw [card_insert_of_notMem fresh, level.resolve_left done]

theorem last_heads (hr : 0 < r) (width : ∀ t ∈ D, t.card ≤ r)
    (cut : ∀ p : Term, ∃ A : Finset Literal, A.card ≤ b ∧
      ∀ t ∈ D, p ⊂ t → ∃ l ∈ A, l ∈ t ∧ l ∉ p) :
    ∃ H : Finset Term, H.card ≤ (b + 1) ^ (r - 1) ∧ (∀ p ∈ H, p.card ≤ r - 1) ∧
      ∀ t ∈ D, ∃ p ∈ H, p ⊆ t ∧ (t \ p).card ≤ 1 := by
  obtain ⟨H, size, depth, cover⟩ := heads cut (r - 1)
  refine ⟨H, size, depth, fun t ht => ?_⟩
  obtain ⟨p, hp, sub, level⟩ := cover t ht
  refine ⟨p, hp, sub, ?_⟩
  rw [card_sdiff_of_subset sub]
  have := width t ht
  rcases level with rfl | eq <;> omega

end B0005
