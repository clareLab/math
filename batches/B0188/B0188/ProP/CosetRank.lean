module

public import B0188.ProP.ClosedSubgroup
public import B0183.ProP.OvergroupApproximation

@[expose] public section

open B0176 B0183

noncomputable section

namespace B0188

open MonoidAlgebra Filter Topology

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {R : Type u} [CommRing R] {a c : ℕ} (H : Subgroup G) (ho : IsOpen (H : Set G))
  [CompactSpace H] (e : Fin H.index ≃ G ⧸ H)
  (A : Mat (completedGroupAlgebra G R) a c)
  (B : Mat (completedGroupAlgebra H R) (a * H.index) (c * H.index))

def IsCosetRestriction : Prop :=
  ∀ U : OpenNormalSubgroup G, U.toSubgroup ≤ H →
    B.map (quotientEvaluation R (subgroupIntersection H U)) =
      cosetMatrix (quotientInclusion H U) (cosetRepresentatives H U e)
        (A.map (quotientEvaluation R U))

omit [CompactSpace G] in
theorem hausdorff_of_chain (ch : SeparatingChain G) : T2Space G := by
  rw [IsTopologicalGroup.t2Space_iff_one_closed]
  have he : ({1} : Set G) = ⋂ n, (ch.subgroup n : Set G) := by
    ext x
    rw [Set.mem_singleton_iff, Set.mem_iInter]
    exact ⟨fun h n => by rw [h]; exact one_mem _, ch.separates x⟩
  rw [he]
  exact isClosed_iInter fun n => (ch.subgroup n).toOpenSubgroup.isClosed

include ho in
theorem exists_cosetRestriction (ch : SeparatingChain G) :
    ∃ B, IsCosetRestriction H e A B := by
  have : T2Space G := hausdorff_of_chain ch
  choose y hy using fun (i : Fin a) (j : Fin c) (l m : Fin H.index) =>
    exists_coset_entry H ho e l m (A i j)
  refine ⟨Matrix.of fun i j =>
    y (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1
      (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2, ?_⟩
  intro U hU
  refine Matrix.ext fun i j => ?_
  exact hy (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1
    (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2 U hU

variable [IsDomain R]

theorem IsCosetRestriction.integralRank (he : IsCosetRestriction H e A B)
    (U : OpenNormalSubgroup G) (hU : U.toSubgroup ≤ H) :
    integralRank A U = integralRank B (subgroupIntersection H U) / H.index := by
  classical
  let V := subgroupIntersection H U
  let _ := Fintype.ofFinite (GroupQuotient V)
  let _ := Fintype.ofFinite (GroupQuotient U)
  have hb := cosetMap_bijective H U e hU
  have hr : quotientRank (B.map (toLocalization H R)) V =
      quotientRank (A.map (toLocalization G R)) U := by
    rw [quotientRank_regularMatrix, quotientRank_regularMatrix, he U hU]
    exact rank_cosetMatrix _ _ hb _ _
  have hi : U.toSubgroup.index = H.index * V.toSubgroup.index := by
    have hc := Nat.card_congr (Equiv.ofBijective _ hb)
    rw [Nat.card_prod, Nat.card_fin] at hc
    exact hc.symm
  change B0183.integralRank A U =
    B0183.integralRank B V / H.index
  unfold B0183.integralRank normalizedRank
  rw [hr, hi, Nat.cast_mul]
  simp only [div_eq_mul_inv, mul_inv_rev, mul_assoc]

include ho in
theorem rankLimit_cosetRestriction (hr : HasIntegralApproximation H R)
    (he : IsCosetRestriction H e A B) :
    RankLimit (A.map (toLocalization G R)) ((innerRank B : ℝ) / H.index) :=
  rankLimit_of_restriction H ho A B (he.integralRank H e A B) (hr B)

include ho in
theorem innerRank_cosetRestriction_le (ch : SeparatingChain G)
    (hr : HasIntegralApproximation H R) (he : IsCosetRestriction H e A B) :
    innerRank B ≤ innerRank A * H.index := by
  have ht := rankLimit_cosetRestriction H ho e A B hr he ch
  have hb : (innerRank B : ℝ) / H.index ≤ innerRank A := by
    refine le_of_tendsto ht (Eventually.of_forall fun i => ?_)
    exact (normalizedRank_le_innerRank _ _).trans
      (Nat.cast_le.mpr (innerRank_map_le (toLocalization G R).toRingHom A))
  have : Finite (G ⧸ H) := H.quotient_finite_of_isOpen ho
  have hp : (0 : ℝ) < H.index := by rw [Subgroup.index_eq_card]; exact_mod_cast Nat.card_pos
  exact_mod_cast (div_le_iff₀ hp).mp hb

include ho in
theorem integralApproximation_iff_cosetRank (hr : HasIntegralApproximation H R)
    (ch : SeparatingChain G) :
    HasIntegralApproximation G R ↔
      ∀ {m n : ℕ} (M : Mat (completedGroupAlgebra G R) m n) (N),
        IsCosetRestriction H e M N → innerRank M * H.index ≤ innerRank N := by
  have : Finite (G ⧸ H) := H.quotient_finite_of_isOpen ho
  have hp : (0 : ℝ) < H.index := by rw [Subgroup.index_eq_card]; exact_mod_cast Nat.card_pos
  constructor
  · intro hg m n M N he
    have h := tendsto_nhds_unique (hg M ch) (rankLimit_cosetRestriction H ho e M N hr he ch)
    exact_mod_cast ((eq_div_iff hp.ne').mp h).le
  · intro h m n M
    obtain ⟨N, he⟩ := exists_cosetRestriction H ho e M ch
    have hi := le_antisymm (innerRank_cosetRestriction_le H ho e M N ch hr he) (h M N he)
    have ht := rankLimit_cosetRestriction H ho e M N hr he
    rwa [hi, Nat.cast_mul, mul_div_cancel_right₀ _ hp.ne'] at ht

end B0188
