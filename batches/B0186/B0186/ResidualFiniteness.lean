module

public import B0186.Statements.Main
public import Mathlib.Logic.Equiv.Fintype

public section

namespace B0186

open Statements

universe u

variable {S : Type}

theorem extend_translation {G : Type} [Group G] (X : Finset G) (a : G) :
    ∃ f : Equiv.Perm X, ∀ x : X, a * x.val ∈ X → (f x).val = a * x.val := by
  classical
  let p := fun x : X => a * x.val ∈ X
  let q := fun x : X => a⁻¹ * x.val ∈ X
  let e : {x : X // p x} ≃ {x : X // q x} :=
    { toFun := fun x => ⟨⟨a * x.val.val, x.property⟩, by
        change a⁻¹ * (a * x.val.val) ∈ X
        simp⟩
      invFun := fun x => ⟨⟨a⁻¹ * x.val.val, x.property⟩, by
        change a * (a⁻¹ * x.val.val) ∈ X
        simp⟩
      left_inv := fun x => Subtype.ext (Subtype.ext (inv_mul_cancel_left _ _))
      right_inv := fun x => Subtype.ext (Subtype.ext (mul_inv_cancel_left _ _)) }
  refine ⟨e.extendSubtype, fun x hx => ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem e x hx]
  rfl

theorem finite_orbit_segment (g z : FreeGroup S) :
    ∃ X : Finset (FreeGroup S), z ∈ X ∧
      ∀ (Y : Finset (FreeGroup S)), X ⊆ Y → ∀ f : S → Equiv.Perm Y,
        (∀ s (y : Y), FreeGroup.of s * y.val ∈ Y → (f s y).val = FreeGroup.of s * y.val) →
        ∀ y : Y, y.val = z → (FreeGroup.lift f g y).val = g * z := by
  classical
  induction g generalizing z with
  | one =>
    refine ⟨{z}, by simp, ?_⟩
    intro Y _ f _ y hy
    simp [hy]
  | of s =>
    refine ⟨{z, FreeGroup.of s * z}, by simp, ?_⟩
    intro Y hY f hf y hy
    rw [FreeGroup.lift_apply_of, hf s y (hY (by simp [hy])), hy]
  | inv_of s ih =>
    obtain ⟨X, hx, h⟩ := ih ((FreeGroup.of s)⁻¹ * z)
    refine ⟨insert z X, by simp, ?_⟩
    intro Y hY f hf y hy
    have hs : X ⊆ Y := (Finset.subset_insert _ _).trans hY
    let x : Y := ⟨_, hs hx⟩
    have he : FreeGroup.lift f (FreeGroup.of s) x = y := by
      apply Subtype.ext
      rw [h Y hs f hf x rfl, mul_inv_cancel_left, hy]
    rw [map_inv, ← he]
    exact congrArg Subtype.val ((FreeGroup.lift f (FreeGroup.of s)).symm_apply_apply x)
  | mul a b ha hb =>
    obtain ⟨X, _, hx⟩ := ha (b * z)
    obtain ⟨W, hw, hw'⟩ := hb z
    refine ⟨X ∪ W, Finset.mem_union_right _ hw, ?_⟩
    intro Y hY f hf y hy
    have h₁ := (Finset.union_subset_iff.mp hY).1
    have h₂ := (Finset.union_subset_iff.mp hY).2
    rw [map_mul, Equiv.Perm.mul_apply, mul_assoc]
    exact hx Y h₁ f hf _ (hw' Y h₂ f hf y hy)

theorem free_separation (g : FreeGroup S) (hg : g ≠ 1) :
    ∃ (H : Type) (_ : Group H) (_ : Finite H) (f : FreeGroup S →* H), f g ≠ 1 := by
  classical
  obtain ⟨X, hX, h⟩ := finite_orbit_segment g 1
  choose f hf using fun s : S => extend_translation X (FreeGroup.of s)
  refine ⟨Equiv.Perm X, inferInstance, inferInstance, FreeGroup.lift f, ?_⟩
  intro he
  have e := h X (by exact fun _ hx => hx) f hf ⟨1, hX⟩ rfl
  rw [he, mul_one] at e
  exact hg e.symm

theorem free_residually_finite (S : Type) : Group.ResiduallyFinite (FreeGroup S) :=
  Group.residuallyFinite_of_forall_exists_finite_monoidHom free_separation

theorem cyclic_residually_finite : Group.ResiduallyFinite Cyclic := by
  let e : FreeGroup Unit ≃* Cyclic := FreeGroup.mulEquivIntOfUnique
  apply Group.residuallyFinite_of_forall_exists_finite_monoidHom.{0}
  intro g hg
  obtain ⟨H, i, j, f, hf⟩ := free_separation (e.symm g) (by simpa using hg)
  exact ⟨H, i, j, f.comp e.symm.toMonoidHom, hf⟩

end B0186
