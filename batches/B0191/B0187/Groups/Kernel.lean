module

public import B0187.Groups.TransvectionCommutator

@[expose] public section

namespace B0187

noncomputable section

open GroupApproximation
open scoped commutatorElement

variable {R S : Type*} [Ring R] [Group S]

theorem trivial_of_commutators [IsSimpleRing R] (φ : ElementaryGroup 5 R →* S)
    (g x y z : ElementaryGroup 5 R) (hg : φ g = 1) {X Y Z : MatrixFive R}
    (hx : elementaryMatrix x = 1 + X) (hy : elementaryMatrix y = 1 + Y)
    (hz : elementaryMatrix z = 1 + Z) (hX : X * X = 0) (hY : Y * Y = 0)
    (hZ : Z * Z = 0) (hxy : X * Y = 0) (hzy : Z * Y = 0)
    (h₁ : X * elementaryMatrix g * Z = 0) (h₂ : Z * elementaryMatrix g⁻¹ * Y = 0)
    (i j k : Fin 5) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (a b : R) (ha : a ≠ 0)
    (he : Y * X * Z = Matrix.single k j a + Matrix.single i j b)
    (u : ElementaryGroup 5 R) : φ u = 1 := by
  let B := ⁅y, x⁆
  have hB : elementaryMatrix B = 1 + Y * X :=
    elementaryMatrix_commutator y x hy hx hY hX hxy
  have hφ : φ ⁅B, z⁆ = 1 := by
    refine map_commutator_eq_one φ g B z hg hB hz ?_ ?_
    · rw [mul_assoc Y X, mul_assoc Y, h₁, mul_zero]
    · rw [← mul_assoc, h₂, zero_mul]
  have hB' : Y * X * (Y * X) = 0 := by
    rw [← mul_assoc, mul_assoc Y X Y, hxy, mul_zero, zero_mul]
  have hC := elementaryMatrix_commutator B z hB hz hB' hZ
    (by rw [← mul_assoc, hzy, zero_mul])
  rw [he] at hC
  let t := transvection i k hik (1 : R)
  have heq : ⁅t, ⁅B, z⁆⁆ = transvection i j hij a := by
    apply elementaryMatrix_injective
    have hzx : (Matrix.single k j a + Matrix.single i j b) * Matrix.single i k 1 = 0 := by
      simp [add_mul, Matrix.single_mul_single_of_ne, hij.symm]
    have hzz : (Matrix.single k j a + Matrix.single i j b) *
        (Matrix.single k j a + Matrix.single i j b) = 0 := by
      simp [add_mul, mul_add, Matrix.single_mul_single_of_ne, hij.symm, hjk]
    rw [elementaryMatrix_commutator t _ (elementaryMatrix_transvection _ _ _ _) hC
      (single_mul_self_eq_zero _ _ hik _) hzz hzx, elementaryMatrix_transvection,
      mul_add, Matrix.single_mul_single_same]
    simp [hik.symm]
  have heφ : φ (transvection i j hij a) = 1 := by
    rw [← heq, map_commutatorElement, hφ, commutatorElement_one_right]
  exact trivial_of_transvection φ ha heφ u

end

end B0187
