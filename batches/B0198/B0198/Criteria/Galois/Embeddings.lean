module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.Algebra.Algebra.Hom.Rat
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.Algebra.CharP.Algebra

@[expose] public section

noncomputable section

namespace B0198.Criteria

section Embeddings

theorem charZero_of_algebra (F L : Type*) [Field F] [CharZero F] [Field L] [Algebra F L] :
    CharZero L :=
  charZero_of_injective_algebraMap (algebraMap F L).injective

variable {F L : Type*} [Field F] [Field L] [Algebra F L] [Algebra ℚ L]

theorem isScalarTower_rat [CharZero F] : IsScalarTower ℚ F L :=
  IsScalarTower.of_algebraMap_eq fun q => by
    rw [eq_ratCast (algebraMap ℚ L), eq_ratCast (algebraMap ℚ F), map_ratCast]

theorem isAlgClosure_rat [NumberField F] [IsAlgClosure F L] : IsAlgClosure ℚ L := by
  have := isScalarTower_rat (F := F) (L := L)
  exact ⟨IsAlgClosure.isAlgClosed F, Algebra.IsAlgebraic.trans ℚ F L⟩

theorem exists_pow_fixes [NumberField F] (τ : Gal(L/ℚ)) :
    ∃ N : ℕ, 0 < N ∧ ∀ x : F, (τ ^ N) (algebraMap F L x) = algebraMap F L x := by
  let ι : F →ₐ[ℚ] L := (algebraMap F L).toRatAlgHom
  obtain ⟨m, k, hmk, h⟩ :=
    Finite.exists_ne_map_eq_of_infinite fun j : ℕ => (τ ^ j).toAlgHom.comp ι
  wlog hlt : m < k generalizing m k
  · exact this k m hmk.symm h.symm (lt_of_le_of_ne (not_lt.mp hlt) hmk.symm)
  refine ⟨k - m, Nat.sub_pos_of_lt hlt, fun x => ?_⟩
  have hx : (τ ^ m) (algebraMap F L x) = (τ ^ k) (algebraMap F L x) :=
    congrArg (fun φ : F →ₐ[ℚ] L => φ x) h
  apply (τ ^ m).injective
  rw [← AlgEquiv.mul_apply, ← pow_add, Nat.add_sub_cancel' hlt.le]
  exact hx.symm

def fixingEquiv (τ : Gal(L/ℚ)) (h : ∀ x : F, τ (algebraMap F L x) = algebraMap F L x) :
    Gal(L/F) :=
  AlgEquiv.ofRingEquiv (f := τ.toRingEquiv) h

theorem fixingEquiv_apply (τ : Gal(L/ℚ)) (h : ∀ x : F, τ (algebraMap F L x) = algebraMap F L x)
    (x : L) : fixingEquiv τ h x = τ x :=
  rfl

end Embeddings

end B0198.Criteria
