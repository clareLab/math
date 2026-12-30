module

public import B0187.Groups.ElementaryIdeal

@[expose] public section

namespace B0187

noncomputable section

open scoped commutatorElement

variable {R S : Type*} [Ring R] [Group S]

abbrev MatrixFive (R : Type*) := Matrix (Fin 5) (Fin 5) R

def elementaryMatrix (x : ElementaryGroup 5 R) : MatrixFive R := x.val.val

theorem elementaryMatrix_injective :
    Function.Injective (elementaryMatrix (R := R)) :=
  fun _ _ h => Subtype.ext (Units.ext h)

theorem elementaryMatrix_mul (x y : ElementaryGroup 5 R) :
    elementaryMatrix (x * y) = elementaryMatrix x * elementaryMatrix y := rfl

theorem elementaryMatrix_transvection (i j : Fin 5) (h : i ≠ j) (r : R) :
    elementaryMatrix (transvection i j h r) = 1 + Matrix.single i j r := rfl

theorem elementaryMatrix_inv (x : ElementaryGroup 5 R) {X : MatrixFive R}
    (hx : elementaryMatrix x = 1 + X) (hX : X * X = 0) :
    elementaryMatrix x⁻¹ = 1 - X := by
  have h : elementaryMatrix x⁻¹ * elementaryMatrix x = 1 := Units.inv_mul x.val
  have he : elementaryMatrix x * (1 - X) = 1 := by rw [hx]; noncomm_ring [hX]
  exact left_inv_eq_right_inv h he

theorem elementaryMatrix_commutator (x y : ElementaryGroup 5 R) {X Y : MatrixFive R}
    (hx : elementaryMatrix x = 1 + X) (hy : elementaryMatrix y = 1 + Y)
    (hX : X * X = 0) (hY : Y * Y = 0) (hYX : Y * X = 0) :
    elementaryMatrix ⁅x, y⁆ = 1 + X * Y := by
  rw [commutatorElement_def, elementaryMatrix_mul, elementaryMatrix_mul, elementaryMatrix_mul,
    elementaryMatrix_inv x hx hX, elementaryMatrix_inv y hy hY, hx, hy]
  noncomm_ring [hX, hY, hYX]

theorem elementaryMatrix_product (x y : ElementaryGroup 5 R) {X Y : MatrixFive R}
    (hx : elementaryMatrix x = 1 + X) (hy : elementaryMatrix y = 1 + Y)
    (hXY : X * Y = 0) : elementaryMatrix (x * y) = 1 + (X + Y) := by
  rw [elementaryMatrix_mul, hx, hy]
  noncomm_ring [hXY]

theorem map_commutator_eq_one (φ : ElementaryGroup 5 R →* S) (g x y : ElementaryGroup 5 R)
    (hg : φ g = 1) {X Y : MatrixFive R} (hx : elementaryMatrix x = 1 + X)
    (hy : elementaryMatrix y = 1 + Y)
    (h₁ : X * elementaryMatrix g * Y = 0) (h₂ : Y * elementaryMatrix g⁻¹ * X = 0) :
    φ ⁅x, y⁆ = 1 := by
  have hgi : elementaryMatrix g * elementaryMatrix g⁻¹ = 1 := Units.mul_inv g.val
  have he : elementaryMatrix (g * y * g⁻¹) =
      1 + elementaryMatrix g * Y * elementaryMatrix g⁻¹ := by
    rw [elementaryMatrix_mul, elementaryMatrix_mul, hy, mul_add, mul_one, add_mul, hgi]
  have hxy : Commute x (g * y * g⁻¹) := by
    apply elementaryMatrix_injective
    rw [elementaryMatrix_mul x, elementaryMatrix_mul _ x, hx, he]
    have h₃ : X * (elementaryMatrix g * Y * elementaryMatrix g⁻¹) = 0 := by
      rw [← mul_assoc, ← mul_assoc, h₁, zero_mul]
    have h₄ : elementaryMatrix g * Y * elementaryMatrix g⁻¹ * X = 0 := by
      rw [mul_assoc (elementaryMatrix g) Y, mul_assoc (elementaryMatrix g), h₂, mul_zero]
    simp only [add_mul, mul_add, one_mul, mul_one, h₃, h₄, add_zero]
    abel
  have h := hxy.map φ
  rw [map_mul, map_mul, hg, map_inv, hg, inv_one, mul_one, one_mul] at h
  rw [map_commutatorElement, commutatorElement_eq_one_iff_commute]
  exact h

end

end B0187
