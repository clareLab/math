module

public import B0188.ProP.ProjectedColumns
public import B0188.ProP.FoxPowers

@[expose] public section

open B0176 B0183

noncomputable section

namespace B0188

open MonoidAlgebra

universe u v w z

variable {G : Type v} [Group G] [TopologicalSpace G] {Q : Type z} [Group Q]
  {f : G →* Q} {t : Q →* G} {he : Function.RightInverse t f}
  {R : Type u} [Field R] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [CompactSpace f.ker] {p : ℕ} [Fact p.Prime] {X : Type w}
  {hp : (p : R) ∈ (⊥ : Ideal R)} {hG : IsProPGroup p G} {b : FreeProPBasis p f.ker X}

local notation "A" => completedGroupAlgebra G R

open LinearMap Module

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] in
theorem map_quotientMatrix {U W : OpenNormalSubgroup G} (h : W ≤ U) {a c : ℕ}
    (M : Mat (completedGroupAlgebra G R) a c) :
    (M.map (quotientEvaluation R W)).map (mapDomainAlgHom R R (quotientHom h)) =
      M.map (quotientEvaluation R U) :=
  Matrix.ext fun i j => quotientEvaluation_compatible R h (M i j)

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] in
theorem modelMap_quotientElement {U W : OpenNormalSubgroup G} [Fintype (GroupQuotient W)]
    (h : W ≤ U) {a c : ℕ} (M : Mat (completedGroupAlgebra G R) a c) :
    modelMap (leftRepresentation (quotientElement R h) R) (M.map (quotientEvaluation R W)) =
      matrixColumns (M.map (quotientEvaluation R U)) := by
  rw [quotientElement, modelMap_leftRepresentation, map_quotientMatrix]

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] in
theorem rank_quotient_adjoinColumn [CharP R p] {U V : OpenNormalSubgroup G}
    [Fintype (GroupQuotient U)] [Fintype (GroupQuotient V)]
    (h : U ≤ V) (j : Q) (n s r m : ℕ)
    (hs : s + r + 1 = p ^ m)
    (hd : Fintype.card (GroupQuotient U) = p ^ m * Fintype.card (GroupQuotient V))
    {a c : ℕ} (M : Mat (completedGroupAlgebra G R) a c)
    (y : Fin a → completedGroupAlgebra G R) :
    let τ := QuotientGroup.mk' U.toSubgroup (t (j ^ (p ^ n)))
    (quotientHom h).ker ≤ Subgroup.zpowers τ → τ ∈ Subgroup.center (GroupQuotient U) →
    τ ^ (p ^ m) = 1 →
    let L := range (matrixColumns (M.map (quotientEvaluation R U)))
    let z := groupElement R (t j) - 1
    ∀ T : Submodule R ((Fin a → MonoidAlgebra R (GroupQuotient U)) ⧸ L),
    (∀ v, L.mkQ (fun i => quotientEvaluation R U (y i) *
      (quotientEvaluation R U (z ^ (p ^ n * s)) * v)) ∈ T) →
    let B := M.map (quotientEvaluation R V)
    (r + 1) * (regularMatrix (adjoinColumn B (fun i => quotientEvaluation R V (y i)))).rank +
      s * (regularMatrix B).rank ≤ finrank R T + (regularMatrix
        (M.map (quotientEvaluation R U))).rank := by
  intro τ hk hc hg L z T ht B
  have he : quotientEvaluation R U (z ^ (p ^ n * s)) = (single τ 1 - 1) ^ s := by
    unfold z
    rw [pow_mul, FoxDerivatives.groupElement_sub_one_pow (p := p), map_pow, map_sub,
      quotientEvaluation_groupElement, map_one]
  rw [he] at ht
  have hq : Function.Surjective (quotientHom h) := by
    intro x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective V.toSubgroup x
    exact ⟨QuotientGroup.mk g, rfl⟩
  have hh := rank_cyclic_column_le (quotientHom h) hq τ hk hc hg hs hd
    (M.map (quotientEvaluation R U)) (fun i => quotientEvaluation R U (y i)) T ht
  have hy : quotientColumns (quotientHom h) R a (fun i => quotientEvaluation R U (y i)) =
      fun i => quotientEvaluation R V (y i) :=
    funext fun i => quotientEvaluation_compatible R h (y i)
  rw [hy, map_quotientMatrix] at hh
  exact hh

end B0188
