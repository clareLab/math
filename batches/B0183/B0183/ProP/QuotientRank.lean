module

public import B0183.ProP.GroupAlgebra
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Basic.Real.Basic

@[expose] public section

noncomputable section

namespace B0183

universe u v w

variable {G : Type u} [Group G] [TopologicalSpace G] (R : Type v) [CommRing R]

def groupElement (g : G) : completedGroupAlgebra G R :=
  ⟨fun U => MonoidAlgebra.single (QuotientGroup.mk' U.toSubgroup g) 1, by
    intro U V h
    simp [quotientAlgebraMap, quotientHom]
    rfl⟩

def subgroupSum {H : Type w} [Group H] [Fintype H] (f : H →* G) :
    Matrix (Fin 1) (Fin 1) (LocalizedGroupAlgebra G R) :=
  Matrix.of fun _ _ => ∑ h, toLocalization G R (groupElement R (f h))

theorem fractionEvaluation_groupElement (g : G) (U : OpenNormalSubgroup G) :
    fractionEvaluation R U (toLocalization G R (groupElement R g)) =
      MonoidAlgebra.single (QuotientGroup.mk' U.toSubgroup g) 1 := by
  rw [fractionEvaluation_toLocalization]
  simp [groupElement]

variable {R} {a b : ℕ}

def quotientMatrix (A : Matrix (Fin a) (Fin b) (LocalizedGroupAlgebra G R))
    (U : OpenNormalSubgroup G) :
    Matrix (Fin a × GroupQuotient U) (Fin b × GroupQuotient U) (FractionRing R) :=
  Matrix.of fun i j => (fractionEvaluation R U (A i.1 j.1)).coeff (i.2 * j.2⁻¹)

variable [IsTopologicalGroup G] [CompactSpace G]

theorem finite_groupQuotient (U : OpenNormalSubgroup G) : Finite (GroupQuotient U) :=
  U.toSubgroup.quotient_finite_of_isOpen U.toOpenSubgroup.isOpen

variable [IsDomain R]

def quotientRank (A : Matrix (Fin a) (Fin b) (LocalizedGroupAlgebra G R))
    (U : OpenNormalSubgroup G) : ℕ :=
  let _ := finite_groupQuotient U
  let _ := Fintype.ofFinite (GroupQuotient U)
  (quotientMatrix A U).rank

def normalizedRank (A : Matrix (Fin a) (Fin b) (LocalizedGroupAlgebra G R))
    (U : OpenNormalSubgroup G) : ℝ :=
  (quotientRank A U : ℝ) / U.toSubgroup.index

end B0183
