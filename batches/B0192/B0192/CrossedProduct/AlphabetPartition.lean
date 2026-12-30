module

public import B0192.CrossedProduct.AmalgamPresentation

@[expose] public section

namespace B0192

open Monoid.Coprod

universe u

variable {ι : Type u} (s : Set ι)

abbrev letterSubgroup : Subgroup (FreeGroup ι) :=
  Subgroup.closure (FreeGroup.of '' s)

theorem letterSubgroup_ext {G : Type u} [Group G] (f : FreeGroup ι →* G)
    (p : letterSubgroup s →* G)
    (h : ∀ i, ∀ hi : i ∈ s, f (FreeGroup.of i) =
      p ⟨FreeGroup.of i, Subgroup.subset_closure ⟨i, hi, rfl⟩⟩) :
    ∀ x : letterSubgroup s, f x.val = p x := by
  rintro ⟨x, hx⟩
  change f x = p ⟨x, hx⟩
  induction hx using Subgroup.closure_induction with
  | mem y hy => obtain ⟨i, hi, rfl⟩ := hy; exact h i hi
  | one => exact (map_one f).trans (map_one p).symm
  | mul x y hx hy ih jh =>
    rw [map_mul, ih, jh]
    exact (map_mul p ⟨x, hx⟩ ⟨y, hy⟩).symm
  | inv x hx ih =>
    rw [map_inv, ih]
    exact (map_inv p ⟨x, hx⟩).symm

theorem isAmalgam_letterSubgroup :
    IsAmalgam (letterSubgroup s).subtype (letterSubgroup sᶜ).subtype 1 1 := by
  classical
  have hm (i : ι) : FreeGroup.of i ∈ letterSubgroup s ∨ FreeGroup.of i ∈ letterSubgroup sᶜ := by
    by_cases h : i ∈ s
    · exact .inl (Subgroup.subset_closure ⟨i, h, rfl⟩)
    · exact .inr (Subgroup.subset_closure ⟨i, h, rfl⟩)
  constructor
  · rw [map_one, map_one]
  · intro P hl hr hmul w
    induction w with
    | one => exact hl 1
    | of i =>
      rcases hm i with h | h
      · exact hl ⟨_, h⟩
      · exact hr ⟨_, h⟩
    | inv_of i _ =>
      rcases hm i with h | h
      · exact hl ⟨_, inv_mem h⟩
      · exact hr ⟨_, inv_mem h⟩
    | mul x y hx hy => exact hmul _ _ hx hy
  intro G _ p q _
  let f := FreeGroup.lift fun i =>
    if h : i ∈ s then p ⟨FreeGroup.of i, Subgroup.subset_closure ⟨i, h, rfl⟩⟩
    else q ⟨FreeGroup.of i, Subgroup.subset_closure ⟨i, h, rfl⟩⟩
  refine ⟨f, letterSubgroup_ext s f p ?_, letterSubgroup_ext sᶜ f q ?_⟩
  · intro i hi
    unfold f
    rw [FreeGroup.lift_apply_of, dite_eq_left hi]
  · intro i hi
    unfold f
    rw [FreeGroup.lift_apply_of, dite_eq_right hi]

end B0192
