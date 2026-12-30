module

public import B0192.Sylvester.MatrixRepresentation
public import B0192.Fraction.Universal
public import Mathlib.LinearAlgebra.Matrix.InvariantBasisNumber

@[expose] public section

namespace B0192

universe u

open Matrix

variable {R : Type u} [Ring R] {U : DivRep R}
  {S : Type*} [Ring S] [Nontrivial S] [IsStablyFiniteRing S]

theorem DivRep.IsUniversal.isUnit_of_map (hu : U.IsUniversal) (hR : IsSylvesterDomain R)
    (g : R →+* S) {n : ℕ} {A : Matrix (Fin n) (Fin n) R} (ha : IsUnit (A.map g)) :
    IsUnit (A.map U.map) := by
  rw [isUnit_iff_columnRank_eq, ← rightRank_eq_columnRank, hu.rightRank_eq_innerRank hR,
    Fintype.card_fin]
  refine le_antisymm (by simpa using innerRank_le_width A) (le_innerRank ?_)
  intro s P Q hpq
  apply (rankCondition_iff_matrix.mp (inferInstance : RankCondition S)) s n
    (Q.map g) (Ring.inverse (A.map g) * P.map g)
  rw [Matrix.mul_assoc, ← Matrix.map_mul, ← hpq, Ring.inverse_mul_cancel _ ha]

theorem DivRep.IsUniversal.exists_equiv_of_factorization
    (hu : U.IsUniversal) (hR : IsSylvesterDomain R)
    {A : Type u} [Ring A] {B C : DivRep A} (hB : B.IsEpic) (hC : C.IsEpic)
    (ι : A →+* R) (g : R →+* S) (e : B.D →+* S) (j : C.D →+* U.D)
    (he : ∀ a, e (B.map a) = g (ι a)) (hj : ∀ a, j (C.map a) = U.map (ι a))
    (hle : ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) A),
      rightRank (M.map C.map) ≤ rightRank (M.map B.map)) :
    ∃! φ : B.D ≃+* C.D, ∀ a, φ (B.map a) = C.map a := by
  apply DivRep.existsUnique_ringEquiv_of_isUnit_iff hB hC
  intro n M
  constructor
  · intro hm
    have hg : IsUnit ((M.map ι).map g) := by
      have hh : (M.map ι).map g = (M.map B.map).map e := by
        ext a b
        exact (he _).symm
      rw [hh]
      exact hm.map e.mapMatrix
    have hh := hu.isUnit_of_map hR g hg
    have heq : (M.map ι).map U.map = (M.map C.map).map j := by
      ext a b
      exact (hj _).symm
    rwa [heq, isUnit_iff_columnRank_eq, columnRank_map, ← isUnit_iff_columnRank_eq] at hh
  · intro hm
    rw [isUnit_iff_columnRank_eq]
    have h := hle n M
    rw [rightRank_eq_columnRank, rightRank_eq_columnRank, columnRank_of_isUnit hm] at h
    exact le_antisymm (columnRank_le_card _) h

end B0192
