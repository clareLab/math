module

public import B0187.Envelope.Levels

@[expose] public section

namespace B0187

noncomputable section

open Statements

universe u

variable {A : Type u} [Ring A]

section Subring

variable (S : Subring (Operator A))

theorem levelUnit_mem (h₁ : translation 1 ∈ S) (h₂ : translation (-1) ∈ S)
    (hE : parityProjection ∈ S) (m : ℕ) (i j : Fin (2 ^ m)) :
    (levelUnit m i j : Operator A) ∈ S :=
  S.mul_mem (translation_mem S h₁ h₂ _) (classProjection_mem S h₁ h₂ hE _ _)

theorem isMatrixUnitSystem_subring (h₁ : translation 1 ∈ S) (h₂ : translation (-1) ∈ S)
    (hE : parityProjection ∈ S) (hsc : ∀ a, scalar a ∈ S) (m : ℕ) :
    IsMatrixUnitSystem (fun i j => (⟨levelUnit m i j, levelUnit_mem S h₁ h₂ hE m i j⟩ : S))
      ((scalar : A →+* Operator A).codRestrict S hsc) where
  mul_eq i j k l := by
    apply Subtype.ext
    simp only [Subring.coe_mul, levelUnit_mul]
    split_ifs <;> rfl
  sum_diag := Subtype.ext (by simp [sum_levelUnit_diag])
  comm c i j := Subtype.ext (scalar_mul_levelUnit m c i j)

variable (h₁ : translation 1 ∈ S) (h₂ : translation (-1) ∈ S) (hE : parityProjection ∈ S)
  (hsc : ∀ a, scalar a ∈ S)

def dyadicMap (m : ℕ) : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) A →+* S :=
  (isMatrixUnitSystem_subring S h₁ h₂ hE hsc m).unitRingHom

theorem dyadicMap_coe (m : ℕ) (X : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) A) :
    (dyadicMap S h₁ h₂ hE hsc m X : Operator A) =
      unitMap (levelUnit m) (scalar : A →+* Operator A) X := by
  simp [dyadicMap, IsMatrixUnitSystem.unitRingHom_apply, unitMap]

theorem dyadicMap_zero (a : A) :
    dyadicMap S h₁ h₂ hE hsc 0 (Matrix.of fun _ _ => a) =
      (scalar : A →+* Operator A).codRestrict S hsc a := by
  apply Subtype.ext
  rw [dyadicMap_coe, unitMap_levelUnit_zero]
  rfl

theorem dyadicMap_doubleDiagonal (m : ℕ) (X : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) A) :
    dyadicMap S h₁ h₂ hE hsc (m + 1) (doubleDiagonal X) = dyadicMap S h₁ h₂ hE hsc m X := by
  apply Subtype.ext
  rw [dyadicMap_coe, dyadicMap_coe, unitMap_doubleDiagonal]

theorem rank_map_dyadicMap (r : RankFunction S) (hr : IsSylvesterRank r) (m a b : ℕ)
    (X : Matrix (Fin a) (Fin b) (Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) A)) :
    r a b (X.map (dyadicMap S h₁ h₂ hE hsc m)) =
      RankFunction.comap ((scalar : A →+* Operator A).codRestrict S hsc)
        r (a * 2 ^ m) (b * 2 ^ m) (blockExpand X) / 2 ^ m := by
  have h := (isMatrixUnitSystem_subring S h₁ h₂ hE hsc m).rank_map_unitMap hr
    ⟨0, Nat.two_pow_pos m⟩ X
  rw [RankFunction.comap, ← h]
  push_cast
  field_simp
  rfl

end Subring

end

end B0187
