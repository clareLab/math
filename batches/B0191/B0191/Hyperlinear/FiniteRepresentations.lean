module

public import B0191.Hyperlinear.Normalizers
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.Algebra.Basic

@[expose] public section

namespace B0191

noncomputable section

open Statements

variable {P : Type*} [Group P] {H : Subgroup P}
  (k : Type*) [Field k] {R : Type*} [Ring R] [Algebra k R]
  (f : P →* Rˣ)

def commutingSubmodule (H : Subgroup P) : Submodule k R where
  carrier := {x | ∀ a ∈ H, (f a).val * x = x * (f a).val}
  zero_mem' := fun _ _ => by simp
  add_mem' := by
    intro x y hx hy a ha
    rw [mul_add, add_mul, hx a ha, hy a ha]
  smul_mem' := by
    intro c x hx a ha
    rw [mul_smul_comm, smul_mul_assoc, hx a ha]

variable [FiniteDimensional k R]

include k in
theorem conj_mem_commutingSubmodule {t : P} (ht : ∀ a ∈ H, t * a * t⁻¹ ∈ H)
    (x : R) (hx : x ∈ commutingSubmodule k f H) :
    (f t).val * x * ((f t)⁻¹).val ∈ commutingSubmodule k f H := by
  let C := commutingSubmodule k f H
  let u := (f t).val
  let v := ((f t)⁻¹).val
  have huv : u * v = 1 := Units.mul_inv _
  have hvu : v * u = 1 := Units.inv_mul _
  have h (y : C) : v * y.val * u ∈ C := by
    intro a ha
    have hh := y.property (t * a * t⁻¹) (ht a ha)
    rw [map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul] at hh
    change u * (f a).val * v * y.val = y.val * (u * (f a).val * v) at hh
    calc
      _ = v * (u * (f a).val * v * y.val) * u := by
        simp only [← mul_assoc, hvu, one_mul]
      _ = _ := by
        rw [hh]
        simp only [mul_assoc, hvu, mul_one]
  let g : C →ₗ[k] C := {
    toFun y := ⟨_, h y⟩
    map_add' y z := Subtype.ext (by
      change v * (y.val + z.val) * u = v * y.val * u + v * z.val * u
      rw [mul_add, add_mul])
    map_smul' c y := Subtype.ext (by
      change v * (c • y.val) * u = c • (v * y.val * u)
      rw [mul_smul_comm, smul_mul_assoc]) }
  have hi : Function.Injective g := by
    intro y z he
    have hh : v * y.val * u = v * z.val * u := congrArg Subtype.val he
    apply Subtype.ext
    have h₁ := congrArg (fun r => u * r * v) hh
    simp only [mul_assoc, huv, mul_one] at h₁
    simpa only [← mul_assoc, huv, one_mul] using h₁
  obtain ⟨y, hy⟩ := (LinearMap.injective_iff_surjective.mp hi) ⟨x, hx⟩
  have he : v * y.val * u = x := congrArg Subtype.val hy
  change u * x * v ∈ C
  rw [← he, ← mul_assoc, ← mul_assoc, huv, one_mul, mul_assoc, huv, mul_one]
  exact y.property

include k in
theorem map_conjugate_commutes {t z a : P} (ht : ∀ h ∈ H, t * h * t⁻¹ ∈ H)
    (hz : z ∈ Subgroup.centralizer (H : Set P)) (ha : a ∈ H) :
    f (a * (t * z * t⁻¹)) = f (t * z * t⁻¹ * a) := by
  have hc : (f z).val ∈ commutingSubmodule k f H := by
    intro b hb
    exact congrArg Units.val (map_mul f b z |>.symm.trans
      ((congrArg f (Subgroup.mem_centralizer_iff.mp hz b hb)).trans (map_mul f z b)))
  have hh := conj_mem_commutingSubmodule k f ht _ hc a ha
  simp only [map_mul, map_inv]
  exact Units.ext hh

end

end B0191
