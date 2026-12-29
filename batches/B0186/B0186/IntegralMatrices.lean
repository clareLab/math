module

public import B0186.Presentation
public import Mathlib.Data.Matrix.Basis

public section

namespace B0186

open Statements

universe u

open Matrix

namespace IntegralMatrices

variable {L : ℕ} {R : Type*} [CommRing R]

@[expose] def generatorMatrix (R : Type*) [CommRing R] (i : Fin L) : Mat R (L + 1) :=
  1 + single i.castSucc i.castSucc 1 + single i.castSucc (Fin.last L) 1 +
    single (Fin.last L) i.castSucc 1

@[expose] def inverseMatrix (R : Type*) [CommRing R] (i : Fin L) : Mat R (L + 1) :=
  1 + single (Fin.last L) (Fin.last L) 1 - single i.castSucc (Fin.last L) 1 -
    single (Fin.last L) i.castSucc 1

theorem generatorMatrix_cast (i j : Fin L) (x : Fin (L + 1) → R) :
    (generatorMatrix R i *ᵥ x) j.castSucc =
      if j = i then x j.castSucc + x j.castSucc + x (Fin.last L) else x j.castSucc := by
  by_cases h : j = i
  · subst j
    simp [generatorMatrix, add_mulVec, single_mulVec_eq]
  · simp [generatorMatrix, add_mulVec, single_mulVec_eq, h]

theorem generatorMatrix_last (i : Fin L) (x : Fin (L + 1) → R) :
    (generatorMatrix R i *ᵥ x) (Fin.last L) = x (Fin.last L) + x i.castSucc := by
  simp [generatorMatrix, add_mulVec, single_mulVec_eq]

theorem inverseMatrix_cast (i j : Fin L) (x : Fin (L + 1) → R) :
    (inverseMatrix R i *ᵥ x) j.castSucc =
      if j = i then x j.castSucc - x (Fin.last L) else x j.castSucc := by
  by_cases h : j = i
  · subst j
    simp [inverseMatrix, sub_mulVec, add_mulVec, single_mulVec_eq]
  · simp [inverseMatrix, sub_mulVec, add_mulVec, single_mulVec_eq, h]

theorem inverseMatrix_last (i : Fin L) (x : Fin (L + 1) → R) :
    (inverseMatrix R i *ᵥ x) (Fin.last L) =
      x (Fin.last L) + x (Fin.last L) - x i.castSucc := by
  simp [inverseMatrix, sub_mulVec, add_mulVec, single_mulVec_eq]

@[expose] def integralUnit (i : Fin L) : UnitMat ℤ (L + 1) where
  val := generatorMatrix ℤ i
  inv := inverseMatrix ℤ i
  val_inv := by
    apply Matrix.mulVec_injective
    funext x j
    rw [← mulVec_mulVec, one_mulVec]
    refine Fin.lastCases ?_ (fun k => ?_) j
    · rw [generatorMatrix_last, inverseMatrix_last, inverseMatrix_cast, ite_eq_left rfl]
      abel
    · rw [generatorMatrix_cast, inverseMatrix_cast, inverseMatrix_last]
      split
      · subst k
        abel
      · rfl
  inv_val := by
    apply Matrix.mulVec_injective
    funext x j
    rw [← mulVec_mulVec, one_mulVec]
    refine Fin.lastCases ?_ (fun k => ?_) j
    · rw [inverseMatrix_last, generatorMatrix_last, generatorMatrix_cast, ite_eq_left rfl]
      abel
    · rw [inverseMatrix_cast, generatorMatrix_cast, generatorMatrix_last]
      split
      · subst k
        abel
      · rfl

variable {F : Type*} [Field F]

@[expose] def generators (F : Type*) [Field F] (i : Fin L) : UnitMat F (L + 1) :=
  mapped (Int.castRingHom F) integralUnit i

theorem generators_val (i : Fin L) : (generators F i).val = generatorMatrix F i := by
  let f := Int.castRingHom F
  change f.mapMatrix (generatorMatrix ℤ i) = _
  unfold generatorMatrix
  simp only [map_add, map_one]
  congr 1 <;> ext <;> simp [RingHom.mapMatrix_apply, Matrix.single_apply, f]

theorem generators_inv (i : Fin L) : ((generators F i)⁻¹).val = inverseMatrix F i := by
  let f := Int.castRingHom F
  change f.mapMatrix (inverseMatrix ℤ i) = _
  unfold inverseMatrix
  simp only [map_sub, map_add, map_one]
  congr 1 <;> ext <;> simp [RingHom.mapMatrix_apply, Matrix.single_apply, f]

end IntegralMatrices

end B0186
