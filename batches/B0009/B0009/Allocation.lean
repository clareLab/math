module

public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace B0009
open Finset

variable {ι β : Type} [Fintype ι] [DecidableEq β]

theorem exists_separating_set (U : ι → Finset β) (P₀ : Finset β) :
    ∃ (P : Finset β) (R : ι → Finset β), P₀ ⊆ P ∧ P.card ≤ P₀.card + Fintype.card ι ∧
      (∀ i, U i ⊆ P ∨ ∃ b ∈ U i, b ∈ R i ∧ b ∉ P) ∧
      ∀ i j, i ≠ j → Disjoint (R i) (R j) := by
  classical
  let N (s : Finset ι) := P₀ ∪ s.biUnion U
  let score (s : Finset ι) : Int := (s.card : Int) - (N s).card
  obtain ⟨Y, _, best⟩ := (univ : Finset ι).powerset.exists_max_image score
    ⟨∅, mem_powerset.mpr (empty_subset _)⟩
  let P := N Y
  have bound : P.card ≤ P₀.card + Fintype.card ι := by
    have h := best ∅ (mem_powerset.mpr (empty_subset _))
    have cap := card_le_univ Y
    have e : N ∅ = P₀ := by simp [N]
    unfold score at h
    rw [e, card_empty] at h
    unfold P
    omega
  let J := {i // i ∉ Y}
  let exterior (j : J) := U j.val \ P
  have hall (s : Finset J) : s.card ≤ (s.biUnion exterior).card := by
    let T := s.image Subtype.val
    have sep : Disjoint T Y := by
      refine disjoint_left.mpr ?_
      intro i hi
      obtain ⟨j, _, rfl⟩ := mem_image.mp hi
      exact j.property
    have size : (T ∪ Y).card = s.card + Y.card := by
      rw [card_union_of_disjoint sep, card_image_of_injective _ Subtype.val_injective]
    have sub : N (T ∪ Y) ⊆ P ∪ s.biUnion exterior := by
      intro b hb
      by_cases hp : b ∈ P
      · exact mem_union_left _ hp
      refine mem_union_right _ ?_
      rcases mem_union.mp hb with old | fromIndex
      · exact (hp (mem_union_left _ old)).elim
      obtain ⟨i, hi, hu⟩ := mem_biUnion.mp fromIndex
      rcases mem_union.mp hi with ht | hy
      · obtain ⟨j, hj, rfl⟩ := mem_image.mp ht
        exact mem_biUnion.mpr ⟨j, hj, mem_sdiff.mpr ⟨hu, hp⟩⟩
      · exact (hp (mem_union_right _ (mem_biUnion.mpr ⟨i, hy, hu⟩))).elim
    have upper := (card_le_card sub).trans (card_union_le _ _)
    have h := best (T ∪ Y) (mem_powerset.mpr (subset_univ _))
    unfold score at h
    rw [size] at h
    unfold P at upper
    omega
  obtain ⟨f, inj, picked⟩ :=
    (all_card_le_biUnion_card_iff_existsInjective' exterior).mp hall
  let R (i : ι) : Finset β := if h : i ∈ Y then ∅ else {f ⟨i, h⟩}
  refine ⟨P, R, subset_union_left, bound, ?_, ?_⟩
  · intro i
    by_cases h : i ∈ Y
    · exact .inl fun b hb => mem_union_right _ (mem_biUnion.mpr ⟨i, h, hb⟩)
    · obtain ⟨inside, out⟩ := mem_sdiff.mp (picked ⟨i, h⟩)
      exact .inr ⟨_, inside, by simp [R, h], out⟩
  · intro i j ne
    by_cases hi : i ∈ Y
    · simp [R, hi]
    by_cases hj : j ∈ Y
    · simp [R, hj]
    have hne : f ⟨i, hi⟩ ≠ f ⟨j, hj⟩ := fun e => ne (congrArg Subtype.val (inj e))
    simp [R, hi, hj, hne]

theorem exists_disjoint_choice (k : Nat) (base : ι → Finset β) (size : ∀ i, (base i).card ≤ k)
    (good : ι → Finset β → Prop)
    (pick : ∀ i (used : Finset β), used.card ≤ Fintype.card ι * k →
      ∃ s, good i s ∧ s.card ≤ k ∧ ∀ b ∈ s, b ∈ used → b ∈ base i) :
    ∃ X : ι → Finset β, (∀ i, good i (X i)) ∧
      ∀ i j, i ≠ j → ∀ b ∈ X i, b ∈ X j → b ∈ base i ∧ b ∈ base j := by
  classical
  have aux (done : Finset ι) : ∃ X : ι → Finset β, (∀ i, (X i).card ≤ k) ∧
      (∀ i ∈ done, good i (X i)) ∧ (∀ i ∉ done, X i = base i) ∧
      ∀ i j, i ≠ j → ∀ b ∈ X i, b ∈ X j → b ∈ base i ∧ b ∈ base j := by
    induction done using Finset.induction_on with
    | empty => exact ⟨base, size, by simp, fun _ _ => rfl, fun _ _ _ _ hi hj => ⟨hi, hj⟩⟩
    | @insert i done fresh ih =>
      obtain ⟨X, cap, assigned, pending, overlap⟩ := ih
      have total := card_biUnion_le_card_mul univ X k (fun j _ => cap j)
      rw [card_univ] at total
      obtain ⟨s, ok, small, avoid⟩ := pick i _ total
      let Y (j : ι) := if j = i then s else X j
      refine ⟨Y, ?_, ?_, ?_, ?_⟩
      · intro j
        unfold Y
        split <;> [exact small; exact cap j]
      · intro j hj
        by_cases e : j = i
        · simpa [Y, e] using ok
        · simpa [Y, e] using assigned j ((mem_insert.mp hj).resolve_left e)
      · intro j hj
        simp only [mem_insert, not_or] at hj
        simpa [Y, hj.1] using pending j hj.2
      · have kept (b : β) (hs : b ∈ s) (j : ι) (hj : b ∈ X j) : b ∈ X i := by
          rw [pending i fresh]
          exact avoid b hs (mem_biUnion.mpr ⟨j, mem_univ _, hj⟩)
        intro r j ne b hr hj
        by_cases e : r = i
        · subst r
          simp only [Y, Ne.symm ne, ↓reduceIte] at hr hj
          exact overlap _ _ ne b (kept b hr j hj) hj
        · simp only [Y, e, ↓reduceIte] at hr
          by_cases h : j = i
          · subst j
            simp only [Y, ↓reduceIte] at hj
            exact overlap _ _ ne b hr (kept b hj r hr)
          · simp only [Y, h, ↓reduceIte] at hj
            exact overlap _ _ ne b hr hj
  obtain ⟨X, _, assigned, _, overlap⟩ := aux univ
  exact ⟨X, fun i => assigned i (mem_univ _), overlap⟩

end B0009
