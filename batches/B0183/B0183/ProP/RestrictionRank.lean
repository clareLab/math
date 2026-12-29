module

public import B0183.ProP.CosetRestriction
public import B0183.ProP.IntegralRank

@[expose] public section

open B0176

noncomputable section

namespace B0183

open MonoidAlgebra Filter Topology

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {R : Type u} [CommRing R] [IsDomain R] {a c : ℕ}

omit [IsDomain R] in
theorem quotientRank_regularMatrix (A : Mat (completedGroupAlgebra G R) a c)
    (U : OpenNormalSubgroup G) [Fintype (GroupQuotient U)] :
    quotientRank (A.map (toLocalization G R)) U =
      (regularMatrix ((A.map (quotientEvaluation R U)).map
        (mapRingHom _ (algebraMap R (FractionRing R))))).rank := by
  classical
  rw [regularMatrix_map]
  have h := quotientMatrix_integral U A
  unfold quotientRank
  rw [h]
  congr!

variable (H : Subgroup G) (ho : IsOpen (H : Set G)) [CompactSpace H]

include ho in
theorem exists_integral_restriction [T2Space G]
    (A : Mat (completedGroupAlgebra G R) a c) :
    ∃ B : Mat (completedGroupAlgebra H R) (a * H.index) (c * H.index),
      ∀ U : OpenNormalSubgroup G, U.toSubgroup ≤ H →
        integralRank A U = integralRank B (subgroupIntersection H U) / H.index := by
  classical
  have : Finite (G ⧸ H) := H.quotient_finite_of_isOpen ho
  let _ := Fintype.ofFinite (G ⧸ H)
  let e : Fin H.index ≃ G ⧸ H :=
    (Fintype.equivFinOfCardEq (by rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card])).symm
  choose y hy using fun (i : Fin a) (j : Fin c) (l m : Fin H.index) =>
    exists_coset_entry H ho e l m (A i j)
  let B : Mat (completedGroupAlgebra H R) (a * H.index) (c * H.index) :=
    Matrix.of fun i j =>
      let x := finProdFinEquiv.symm i
      let z := finProdFinEquiv.symm j
      y x.1 z.1 x.2 z.2
  refine ⟨B, fun U hU => ?_⟩
  let V := subgroupIntersection H U
  let _ := Fintype.ofFinite (GroupQuotient V)
  let _ := Fintype.ofFinite (GroupQuotient U)
  have he : B.map (quotientEvaluation R V) =
      cosetMatrix (quotientInclusion H U) (cosetRepresentatives H U e)
        (A.map (quotientEvaluation R U)) := by
    refine Matrix.ext fun i j => ?_
    exact hy (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1
      (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2 U hU
  have hb := cosetMap_bijective H U e hU
  have hr : quotientRank (B.map (toLocalization H R)) V =
      quotientRank (A.map (toLocalization G R)) U := by
    rw [quotientRank_regularMatrix, quotientRank_regularMatrix, he]
    exact rank_cosetMatrix _ _ hb _ _
  have hi : U.toSubgroup.index = H.index * V.toSubgroup.index := by
    have hc := Nat.card_congr (Equiv.ofBijective _ hb)
    rw [Nat.card_prod, Nat.card_fin] at hc
    exact hc.symm
  change integralRank A U = integralRank B V / H.index
  unfold integralRank normalizedRank
  rw [hr, hi, Nat.cast_mul]
  simp only [div_eq_mul_inv, mul_inv_rev, mul_assoc]

end B0183
