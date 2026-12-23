module

public import B0061.Bernoulli.Basic

@[expose] public section

namespace B0061

open Finset

section General

variable {α : Type*} [DecidableEq α]

theorem Submodular.diff_le {φ : Finset α → ℝ} (hφ : Submodular φ) {X X' Y : Finset α}
    (hX : X ⊆ X') (hY : Disjoint Y X') : φ (X' ∪ Y) - φ X' ≤ φ (X ∪ Y) - φ X := by
  have h := hφ (X ∪ Y) X'
  have e1 : (X ∪ Y) ∩ X' = X := by
    ext a
    simp only [Finset.mem_inter, Finset.mem_union]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact h1
      · exact absurd h2 (Finset.disjoint_left.mp hY h1)
    · exact fun h1 => ⟨Or.inl h1, hX h1⟩
  have e2 : X ∪ Y ∪ X' = X' ∪ Y := by
    ext a
    simp only [Finset.mem_union]
    constructor
    · rintro ((h1 | h1) | h1)
      · exact Or.inl (hX h1)
      · exact Or.inr h1
      · exact Or.inl h1
    · rintro (h1 | h1)
      · exact Or.inr h1
      · exact Or.inl (Or.inr h1)
  rw [e1, e2] at h
  linarith

theorem Submodular.grad_antitone {φ : Finset α → ℝ} (hφ : Submodular φ) (x : α) :
    Antitone (grad φ x) := by
  intro S T hST
  have hsub : S.erase x ⊆ T.erase x := Finset.erase_subset_erase x hST
  have h := hφ.diff_le hsub (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase x T))
  have e : ∀ U : Finset α, U.erase x ∪ {x} = insert x U := fun U => by
    rw [Finset.union_comm, ← Finset.insert_eq, Finset.insert_erase_eq_insert]
  rw [e, e] at h
  exact h

theorem submodular_bern {β : Type*} {F : Finset α → Finset β → ℝ}
    (hF : ∀ T, Submodular (F · T)) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (Ω : Finset β) :
    Submodular (fun S => bern p Ω (F S)) := by
  intro S T
  show bern p Ω (F (S ∩ T)) + bern p Ω (F (S ∪ T)) ≤ bern p Ω (F S) + bern p Ω (F T)
  rw [← bern_add, ← bern_add]
  exact bern_mono hp0 hp1 fun U _ => hF U S T

theorem submodular_sum {ι : Type*} (s : Finset ι) {φ : ι → Finset α → ℝ}
    (h : ∀ i ∈ s, Submodular (φ i)) : Submodular (fun S => ∑ i ∈ s, φ i S) := fun S T => by
  show ∑ i ∈ s, φ i (S ∩ T) + ∑ i ∈ s, φ i (S ∪ T) ≤ ∑ i ∈ s, φ i S + ∑ i ∈ s, φ i T
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i hi => h i hi S T

end General

section Slices

theorem submodular_comp_rowSlice {ι κ : Type*} [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {φ : Finset κ → ℝ} (hφ : Submodular φ) (i : ι) :
    Submodular (fun S : Finset (ι × κ) => φ (rowSlice S i)) := fun S T => by
  show φ (rowSlice (S ∩ T) i) + φ (rowSlice (S ∪ T) i) ≤ φ (rowSlice S i) + φ (rowSlice T i)
  rw [rowSlice_inter, rowSlice_union]
  exact hφ _ _

end Slices

end B0061
