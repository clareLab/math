module

public import Mathlib.GroupTheory.Coprod.Basic
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.Tactic.Abel

@[expose] public section

namespace B0192

open Module

universe u

variable {G H D : Type u} [Group G] [Group H] [DivisionRing D]

def crossedHomomorphisms (ρ : G →* D) : Submodule D (G → D) where
  carrier := {d | ∀ x y, d (x * y) = d x + d y * ρ x⁻¹}
  zero_mem' := by simp
  add_mem' := by
    intro d e hd he x y
    simp only [Pi.add_apply, hd x y, he x y, add_mul]
    abel
  smul_mem' := by
    intro a d hd x y
    simp only [Pi.smul_apply, smul_eq_mul, hd x y, mul_add, mul_assoc]

namespace crossedHomomorphisms

variable (ρ : G →* D)

theorem one (d : crossedHomomorphisms ρ) : d.val 1 = 0 := by
  have h := d.2 1 1
  simpa using h

def affine (d : crossedHomomorphisms ρ) : G →* Equiv.Perm D where
  toFun g :=
    { toFun := fun x => d.val g + x * ρ g⁻¹
      invFun := fun x => (x - d.val g) * ρ g
      left_inv := fun x => by
        simp only [add_sub_cancel_left, mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]
      right_inv := fun x => by
        simp only [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
        abel }
  map_one' := by
    ext x
    change d.val 1 + x * ρ (1 : G)⁻¹ = x
    rw [one, inv_one, map_one, mul_one, zero_add]
  map_mul' := by
    intro x y
    ext z
    change d.val (x * y) + z * ρ (x * y)⁻¹ = d.val x + (d.val y + z * ρ y⁻¹) * ρ x⁻¹
    rw [d.2, mul_inv_rev, map_mul, add_mul, add_assoc, mul_assoc]

def restriction (f : H →* G) :
    crossedHomomorphisms ρ →ₗ[D] crossedHomomorphisms (ρ.comp f) where
  toFun d := ⟨d.val ∘ f, by
    intro x y
    simp only [Function.comp_apply, MonoidHom.comp_apply, map_mul, map_inv, d.2 (f x) (f y)]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def evaluation (s : Finset G) : crossedHomomorphisms ρ →ₗ[D] (s → D) where
  toFun d x := d.val x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem evaluation_injective {s : Finset G} (hs : Subgroup.closure (s : Set G) = ⊤) :
    Function.Injective (evaluation ρ s) := by
  intro d e h
  have hh : Subgroup.closure (s : Set G) ≤ (affine ρ d).eqLocus (affine ρ e) := by
    rw [Subgroup.closure_le]
    intro x hx
    change affine ρ d x = affine ρ e x
    ext z
    change d.val x + z * ρ x⁻¹ = e.val x + z * ρ x⁻¹
    rw [show d.val x = e.val x from congrFun h ⟨x, hx⟩]
  rw [hs] at hh
  apply Subtype.ext
  funext x
  have he : affine ρ d x = affine ρ e x := hh (Subgroup.mem_top x)
  have hz : d.val x + 0 * ρ x⁻¹ = e.val x + 0 * ρ x⁻¹ :=
    congrArg (fun t : Equiv.Perm D => t 0) he
  exact add_right_cancel hz

instance finite [IsMulFG G] : Module.Finite D (crossedHomomorphisms ρ) := by
  obtain ⟨s, hs⟩ := Group.isMulFG_iff.mp (inferInstance : IsMulFG G)
  exact Module.Finite.of_injective _ (evaluation_injective ρ hs)

theorem finrank_le {s : Finset G} (hs : Subgroup.closure (s : Set G) = ⊤) :
    finrank D (crossedHomomorphisms ρ) ≤ s.card := by
  simpa using LinearMap.finrank_le_finrank_of_injective (evaluation_injective ρ hs)

theorem positive [Nontrivial G] [IsMulFG G] (hi : Function.Injective ρ) :
    0 < finrank D (crossedHomomorphisms ρ) := by
  let d : crossedHomomorphisms ρ := ⟨fun x => 1 - ρ x⁻¹, by
    intro x y
    change 1 - ρ (x * y)⁻¹ = 1 - ρ x⁻¹ + (1 - ρ y⁻¹) * ρ x⁻¹
    rw [mul_inv_rev, map_mul, sub_mul, one_mul]
    abel⟩
  obtain ⟨x, hx⟩ := exists_ne (1 : G)
  apply finrank_pos_iff_exists_ne_zero.mpr
  refine ⟨d, fun h => hx ?_⟩
  have he : 1 - ρ x⁻¹ = 0 := congrArg (fun z : crossedHomomorphisms ρ => z.val x) h
  exact inv_eq_one.mp (hi ((sub_eq_zero.mp he).symm.trans (map_one ρ).symm))

end crossedHomomorphisms

end B0192
