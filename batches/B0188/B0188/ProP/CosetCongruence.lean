module

public import B0188.ProP.CosetRank
public import B0188.ProP.ElementaryExponentLimit

@[expose] public section

open B0176 B0183

namespace B0188

open Filter Topology IsLocalRing MatrixRepresentation MonoidAlgebra

universe u v

variable {R : Type u} [CommRing R] [IsLocalRing R]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {a c : ℕ} (H : Subgroup G) (ho : IsOpen (H : Set G)) [CompactSpace H]
  (e : Fin H.index ≃ G ⧸ H) (s : R)
  (A : Mat (completedGroupAlgebra G R) a c)
  (B : Mat (completedGroupAlgebra H R) (a * H.index) (c * H.index))

theorem IsCosetRestriction.congruenceRank_eq (he : IsCosetRestriction H e A B)
    (h : ℕ) (U : OpenNormalSubgroup G) (hU : U.toSubgroup ≤ H) :
    normalizedCongruenceRank s A h U =
      normalizedCongruenceRank s B h (subgroupIntersection H U) / H.index := by
  classical
  let V := subgroupIntersection H U
  let _ := Fintype.ofFinite (GroupQuotient V)
  let _ := Fintype.ofFinite (GroupQuotient U)
  have hb := cosetMap_bijective H U e hU
  let f := quotientInclusion H U
  let r := cosetRepresentatives H U e
  have hm : evaluate (integralRepresentation R V) B =
      (evaluate (integralRepresentation R U) A).submatrix
        (cosetEquiv f r hb a) (cosetEquiv f r hb c) := by
    change regularMatrix (B.map (quotientEvaluation R V)) =
      (regularMatrix (A.map (quotientEvaluation R U))).submatrix _ _
    rw [he U hU]
    refine Matrix.ext fun i j => ?_
    simp only [regularMatrix, cosetMatrix, Matrix.map_apply, Matrix.of_apply, coeff_cosetEntry,
      Matrix.submatrix_apply, cosetEquiv, Equiv.trans_apply, Equiv.prodCongr_apply,
      Equiv.prodAssoc_apply, Equiv.ofBijective_apply, Equiv.refl_apply, cosetMap, map_mul, map_inv,
      Prod.map_fst, Prod.map_snd, _root_.mul_inv_rev, mul_assoc, f, r]
  have hi : U.toSubgroup.index = H.index * V.toSubgroup.index := by
    have hc := Nat.card_congr (Equiv.ofBijective _ hb)
    rw [Nat.card_prod, Nat.card_fin] at hc
    exact hc.symm
  change normalizedCongruenceRank s A h U = normalizedCongruenceRank s B h V / H.index
  rw [normalizedCongruenceRank_eq, normalizedCongruenceRank_eq, hm, congruenceRank_submatrix,
    hi, Nat.cast_mul]
  simp only [div_eq_mul_inv, mul_inv_rev, mul_assoc]

include ho in
theorem congruenceLimit_cosetRestriction (he : IsCosetRestriction H e A B)
    (h : ℕ) {d : ℝ} (hd : CongruenceLimit s B h d) :
    CongruenceLimit s A h (d / H.index) := by
  intro ch
  refine ((hd (ch.subgroupChain H)).div_const (H.index : ℝ)).congr' ?_
  obtain ⟨i, hi⟩ := ch.exists_subset _ (ho.mem_nhds (one_mem H))
  filter_upwards [eventually_ge_atTop i] with j hj
  exact (he.congruenceRank_eq H e s A B h _ (fun g hg => hi (ch.decreasing hj hg))).symm

end B0188
