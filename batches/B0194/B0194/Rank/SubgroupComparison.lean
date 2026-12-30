module

public import B0194.Rank.ProjectedRank
public import B0194.Rank.InducedKernel

@[expose] public noncomputable section

namespace B0194

open InvariantSubspace Matrix MonoidAlgebra

variable {G : Type*} [Group G] {p : SylvesterRank (MonoidAlgebra ℂ G)}
  {H : Subgroup G} {ι κ μ ν α β : Type*}
  [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] [Fintype α] [Fintype β]

def AgreesOnSubgroup (p : SylvesterRank (MonoidAlgebra ℂ G)) (H : Subgroup G) : Prop :=
  ∀ m n (A : Mat (MonoidAlgebra ℂ H) m n),
    p.rank (A.map (mapDomain H.subtype)) = vnRank A

namespace AgreesOnSubgroup

theorem rankOf (h : AgreesOnSubgroup p H) (A : Matrix ι κ (MonoidAlgebra ℂ H)) :
    p.rankOf (A.map (mapDomain H.subtype)) = vnRank A := by
  unfold SylvesterRank.rankOf
  rw [Matrix.submatrix_map, h, vnRank_submatrix_equiv]

theorem mono (h : AgreesOnSubgroup p H) {K : Subgroup G} (hk : K ≤ H) :
    AgreesOnSubgroup p K := by
  intro m n A
  let i := Subgroup.inclusion hk
  have he : A.map (mapDomain K.subtype) =
      (A.map (mapDomain i)).map (mapDomain H.subtype) := by
    refine Matrix.ext fun a b => ?_
    simp only [Matrix.map_apply]
    induction A a b using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [mapDomain_add, hx, hy]
    | single t x => rw [mapDomain_single, mapDomain_single, mapDomain_single]; rfl
  rw [he, h, vnRank_map_injective _ (Subgroup.inclusion_injective hk)]

theorem ppLength (h : AgreesOnSubgroup p H) (A : Matrix ι κ (MonoidAlgebra ℂ H))
    (B : Matrix ι μ (MonoidAlgebra ℂ H)) :
    p.ppLength (A.map (mapDomain H.subtype)) (B.map (mapDomain H.subtype)) =
      dim (projectedKernel A B) := by
  rw [dim_projectedKernel, SylvesterRank.ppLength, SylvesterRank.ppLength,
    ← fromCols_map, h.rankOf, h.rankOf, rankOf_vnRankSylvester, rankOf_vnRankSylvester]

theorem rankOf_map (h : AgreesOnSubgroup p H) (X : Matrix ι κ (MonoidAlgebra ℂ H)) :
    p.rankOf (X.map (mapDomainRingHom ℂ H.subtype)) = (vnRankSylvester H).rankOf X := by
  rw [rankOf_vnRankSylvester]
  exact h.rankOf X

theorem relativeRank (h : AgreesOnSubgroup p H)
    (A : Matrix ι κ (MonoidAlgebra ℂ H)) (B : Matrix ι μ (MonoidAlgebra ℂ H))
    (C : Matrix α ν (MonoidAlgebra ℂ H)) (D : Matrix α β (MonoidAlgebra ℂ H))
    (M : Matrix ν κ (MonoidAlgebra ℂ H)) :
    let f := mapDomainRingHom ℂ H.subtype
    p.relativeRank (fromCols (A.map f) (B.map f)) (D.map f)
      (fromCols (C.map f * M.map f) 0) =
        dim (projectedKernel A B) - dim (projectedKernel A B ⊓
          comapInv (convolveCLM M) (convolveCLM_commutes M) (projectedKernel C D)) := by
  intro f
  have hx := relativeRank_projectedKernel A B C D M
  unfold SylvesterRank.relativeRank at hx ⊢
  rw [← h.rankOf_map, ← h.rankOf_map, ← h.rankOf_map] at hx
  simp only [fromBlocks_map, fromCols_map, Matrix.map_zero _ (map_zero _),
    Matrix.map_mul] at hx
  exact hx

end AgreesOnSubgroup

end B0194
