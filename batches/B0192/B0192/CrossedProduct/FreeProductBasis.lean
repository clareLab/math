module

public import B0192.CrossedProduct.AlphabetPartition
public import B0192.Tree.FreeAction

@[expose] public section

namespace B0192

open Monoid.Coprod

universe u

variable {A B P : Type u} [Group A] [Group B] [Group P]
  {i : A →* P} {j : B →* P} [IsFreeGroup A] [IsFreeGroup B]

theorem IsAmalgam.exists_partition (h : IsAmalgam i j 1 1) :
    ∃ (ι : Type u) (s : Set ι) (e : P ≃* FreeGroup ι),
      (∀ a, e (i a) ∈ letterSubgroup s) ∧ (∀ b, e (j b) ∈ letterSubgroup sᶜ) := by
  let ι := IsFreeGroup.Generators A ⊕ IsFreeGroup.Generators B
  let s : Set ι := Set.range Sum.inl
  let l := IsFreeGroup.lift fun x : IsFreeGroup.Generators A =>
    FreeGroup.of (Sum.inl x : ι)
  let r := IsFreeGroup.lift fun y : IsFreeGroup.Generators B =>
    FreeGroup.of (Sum.inr y : ι)
  obtain ⟨g, hl, hr⟩ := h.lift _ l r (by simp)
  let f := FreeGroup.lift (Sum.elim (i ∘ IsFreeGroup.of) (j ∘ IsFreeGroup.of))
  have hfl : f.comp l = i := by
    apply IsFreeGroup.ext_hom
    intro x
    rw [MonoidHom.comp_apply, IsFreeGroup.lift_of]
    exact FreeGroup.lift_apply_of
  have hfr : f.comp r = j := by
    apply IsFreeGroup.ext_hom
    intro y
    rw [MonoidHom.comp_apply, IsFreeGroup.lift_of]
    exact FreeGroup.lift_apply_of
  have hfg (x : P) : f (g x) = x := by
    refine h.induction (fun x => f (g x) = x) ?_ ?_ ?_ x
    · intro a
      rw [hl]
      exact DFunLike.congr_fun hfl a
    · intro b
      rw [hr]
      exact DFunLike.congr_fun hfr b
    · intro a b ha hb
      rw [map_mul, map_mul, ha, hb]
  have hgf : g.comp f = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    rintro (x | y)
    · change g (f (FreeGroup.of (Sum.inl x))) = FreeGroup.of (Sum.inl x)
      rw [show f (FreeGroup.of (Sum.inl x)) = i (IsFreeGroup.of x) from FreeGroup.lift_apply_of,
        hl, IsFreeGroup.lift_of]
    · change g (f (FreeGroup.of (Sum.inr y))) = FreeGroup.of (Sum.inr y)
      rw [show f (FreeGroup.of (Sum.inr y)) = j (IsFreeGroup.of y) from FreeGroup.lift_apply_of,
        hr, IsFreeGroup.lift_of]
  let e : P ≃* FreeGroup ι :=
    { g with invFun := f
             left_inv := hfg
             right_inv := fun x => DFunLike.congr_fun hgf x }
  refine ⟨ι, s, e, ?_, ?_⟩
  · intro a
    change g (i a) ∈ _
    rw [hl]
    induction a using freeGroup_induction with
    | h₁ => rw [map_one]; exact one_mem _
    | hg x =>
      rw [IsFreeGroup.lift_of]
      exact Subgroup.subset_closure ⟨_, ⟨x, rfl⟩, rfl⟩
    | hi x hx => rw [map_inv]; exact inv_mem hx
    | hm x y hx hy => rw [map_mul]; exact mul_mem hx hy
  · intro b
    change g (j b) ∈ _
    rw [hr]
    induction b using freeGroup_induction with
    | h₁ => rw [map_one]; exact one_mem _
    | hg y =>
      rw [IsFreeGroup.lift_of]
      exact Subgroup.subset_closure ⟨Sum.inr y, by simp [s], rfl⟩
    | hi x hx => rw [map_inv]; exact inv_mem hx
    | hm x y hx hy => rw [map_mul]; exact mul_mem hx hy

end B0192
