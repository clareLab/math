module

public import B0198.Cohomology.Defs
import Mathlib.Algebra.QuadraticAlgebra.NormDeterminant

public section

namespace B0198.Cohomology

open QuadraticAlgebra

variable {K A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]

theorem norm_units_equiv (e : A ≃ₐ[K] B) (b : K) :
    (∃ z : Aˣ, Algebra.norm K z.val = b) ↔ ∃ z : Bˣ, Algebra.norm K z.val = b := by
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨Units.map e.toAlgHom.toRingHom.toMonoidHom z,
      (Algebra.norm_eq_of_algEquiv e z.val).trans hz⟩
  · rintro ⟨z, hz⟩
    exact ⟨Units.map e.symm.toAlgHom.toRingHom.toMonoidHom z,
      (Algebra.norm_eq_of_algEquiv e.symm z.val).trans hz⟩

theorem quadratic_unit_norm (a b : K) (hb : b ≠ 0) :
    (∃ z : (QuadraticAlgebra K a 0)ˣ, Algebra.norm K z.val = b) ↔
      ∃ x y : K, b = x ^ 2 - a * y ^ 2 := by
  have det (z : QuadraticAlgebra K a 0) : Algebra.norm K z = z.norm :=
    det_toLinearMap_eq_norm z
  have e (z : QuadraticAlgebra K a 0) : z.norm = z.re ^ 2 - a * z.im ^ 2 := by
    rw [norm_def, zero_mul, zero_mul, add_zero, mul_assoc a, sq, sq]
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨z.val.re, z.val.im, hz.symm.trans ((det z.val).trans (e z.val))⟩
  · rintro ⟨x, y, h⟩
    let z : QuadraticAlgebra K a 0 := ⟨x, y⟩
    have hz : z.norm = b := (e z).trans h.symm
    have hu : IsUnit z := isUnit_iff_norm_isUnit.mpr (hz.symm ▸ isUnit_iff_ne_zero.mpr hb)
    exact ⟨hu.unit, (det z).trans hz⟩

theorem quadraticDeterminant : Statements.QuadraticDeterminant := by
  intro K k _ _ _ a b
  unfold IsTensorNorm
  rw [norm_units_equiv (baseChangeEquiv k a 0), map_zero]
  exact quadratic_unit_norm _ _ ((map_ne_zero _).mpr b.ne_zero)

end B0198.Cohomology
