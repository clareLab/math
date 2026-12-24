module

public import B0097.NonemptySubsets
public import B0097.Statements.Main

@[expose] public section

namespace B0097

open Finset Statements

variable {α : Type} [DecidableEq α]

theorem ground_succAbove {k : ℕ} (A : Fin (k + 1) → Finset α) (B : Finset α) (j : Fin (k + 1)) :
    Ground A B = A j ∪ (univ.biUnion (fun i => A (j.succAbove i)) ∪ B) := by
  ext x
  simp only [Ground, mem_union, mem_biUnion, mem_univ, true_and]
  constructor
  · rintro (⟨a, ha⟩ | h)
    · rcases Fin.eq_self_or_eq_succAbove j a with rfl | ⟨i, rfl⟩
      · exact Or.inl ha
      · exact Or.inr (Or.inl ⟨i, ha⟩)
    · exact Or.inr (Or.inr h)
  · rintro (h | ⟨i, h⟩ | h)
    · exact Or.inl ⟨j, h⟩
    · exact Or.inl ⟨_, h⟩
    · exact Or.inr h

theorem split_iff {k : ℕ} (A : Fin (k + 1) → Finset α) (B : Finset α) (j : Fin (k + 1))
    (S : Finset α) :
    ((S ⊆ univ.biUnion (fun i => A (j.succAbove i)) ∪ B ∧ (S ∩ B).Nonempty) ∨
      (S ⊆ A j ∪ (univ.biUnion (fun i => A (j.succAbove i)) ∪ B) ∧
        (S ∩ A j ⊆ A j ∧ (S ∩ A j).Nonempty) ∧
        (S ∩ (univ.biUnion (fun i => A (j.succAbove i)) ∪ B) ⊆
            univ.biUnion (fun i => A (j.succAbove i)) ∪ B ∧
          Meets (fun i => A (j.succAbove i)) B
            (S ∩ (univ.biUnion (fun i => A (j.succAbove i)) ∪ B))))) ↔
      S ⊆ Ground A B ∧ Meets A B S := by
  rw [ground_succAbove A B j]
  simp only [Meets]
  set C := univ.biUnion (fun i => A (j.succAbove i))
  constructor
  · rintro (⟨hS, hB⟩ | ⟨hS, ⟨-, hX⟩, -, hY⟩)
    · exact ⟨hS.trans subset_union_right, Or.inl hB⟩
    · refine ⟨hS, ?_⟩
      rcases hY with hY | hY
      · left
        refine hY.mono fun x hx => ?_
        simp only [mem_inter] at hx ⊢
        exact ⟨hx.1.1, hx.2⟩
      · right
        refine (Fin.forall_iff_succAbove j).2 ⟨hX, fun i => (hY i).mono fun x hx => ?_⟩
        simp only [mem_inter] at hx ⊢
        exact ⟨hx.1.1, hx.2⟩
  · rintro ⟨hS, hH⟩
    by_cases hX : (S ∩ A j).Nonempty
    · right
      refine ⟨hS, ⟨inter_subset_right, hX⟩, inter_subset_right, ?_⟩
      rcases hH with hB | hall
      · left
        refine hB.mono fun x hx => ?_
        simp only [mem_inter, mem_union] at hx ⊢
        exact ⟨⟨hx.1, Or.inr hx.2⟩, hx.2⟩
      · right
        intro i
        refine (hall (j.succAbove i)).mono fun x hx => ?_
        simp only [mem_inter, mem_union] at hx ⊢
        exact ⟨⟨hx.1, Or.inl (mem_biUnion.2 ⟨i, mem_univ _, hx.2⟩)⟩, hx.2⟩
    · left
      have hSV : S ⊆ C ∪ B := by
        intro x hx
        rcases mem_union.1 (hS hx) with h | h
        · exact absurd ⟨x, mem_inter.2 ⟨hx, h⟩⟩ hX
        · exact h
      refine ⟨hSV, ?_⟩
      rcases hH with hB | hall
      · exact hB
      · exact absurd (hall j) hX

theorem nonempty_of_split {k : ℕ} (A : Fin (k + 1) → Finset α) (B : Finset α)
    (j : Fin (k + 1)) (hA : Pairwise fun i j => Disjoint (A i) (A j))
    (hB : ∀ i, Disjoint (A i) B) (q : ℕ)
    (h₀ : B.Nonempty →
      q ≤ (univ.biUnion (fun i => A (j.succAbove i))).card + (B.card + 1) / 2)
    (h₁ : (A j).Nonempty → Nonempty (IntervalPartition
      (fun S => S ⊆ Ground (fun i => A (j.succAbove i)) B ∧
        Meets (fun i => A (j.succAbove i)) B S) (q - ((A j).card + 1) / 2))) :
    Nonempty (IntervalPartition (fun S => S ⊆ Ground A B ∧ Meets A B S) q) := by
  have dCB : Disjoint (univ.biUnion (fun i => A (j.succAbove i))) B :=
    (disjoint_biUnion_left _ _ _).2 fun i _ => hB _
  have dAC : Disjoint (A j) (univ.biUnion (fun i => A (j.succAbove i))) :=
    (disjoint_biUnion_right _ _ _).2 fun i _ => hA (Fin.ne_succAbove j i)
  have dAV := disjoint_union_right.2 ⟨dAC, hB j⟩
  have Z₀ : Nonempty (IntervalPartition (fun S =>
      S ⊆ univ.biUnion (fun i => A (j.succAbove i)) ∪ B ∧ (S ∩ B).Nonempty) q) := by
    by_cases hBn : B.Nonempty
    · refine ⟨((((IntervalPartition.cube _).prod (nonemptySubsets B) _ B dCB
        (fun _ h => h) (fun _ h => h.1))).congr fun S => ?_).mono (h₀ hBn)⟩
      simp only [inter_subset_right, true_and]
    · refine ⟨IntervalPartition.ofEmpty (fun S h => ?_) q⟩
      have h' : (S ∩ B).Nonempty := h.2
      rw [not_nonempty_iff_eq_empty.1 hBn, inter_empty] at h'
      exact not_nonempty_empty h'
  have Z₁ : Nonempty (IntervalPartition (fun S =>
      S ⊆ A j ∪ (univ.biUnion (fun i => A (j.succAbove i)) ∪ B) ∧
        (S ∩ A j ⊆ A j ∧ (S ∩ A j).Nonempty) ∧
        (S ∩ (univ.biUnion (fun i => A (j.succAbove i)) ∪ B) ⊆
            univ.biUnion (fun i => A (j.succAbove i)) ∪ B ∧
          Meets (fun i => A (j.succAbove i)) B
            (S ∩ (univ.biUnion (fun i => A (j.succAbove i)) ∪ B)))) q) := by
    by_cases hAn : (A j).Nonempty
    · obtain ⟨D⟩ := h₁ hAn
      exact ⟨((nonemptySubsets (A j)).prod D _ _ dAV (fun _ h => h.1)
        (fun _ h => h.1)).mono (by omega)⟩
    · refine ⟨IntervalPartition.ofEmpty (fun S h => ?_) q⟩
      have h' : (S ∩ A j).Nonempty := h.2.1.2
      rw [not_nonempty_iff_eq_empty.1 hAn, inter_empty] at h'
      exact not_nonempty_empty h'
  obtain ⟨Z₀⟩ := Z₀
  obtain ⟨Z₁⟩ := Z₁
  refine ⟨(Z₀.union Z₁ fun S h₀ h₁ => ?_).congr (split_iff A B j)⟩
  obtain ⟨x, hx⟩ := h₁.2.1.2
  rw [mem_inter] at hx
  exact disjoint_left.1 dAV hx.2 (h₀.1 hx.1)

end B0097
