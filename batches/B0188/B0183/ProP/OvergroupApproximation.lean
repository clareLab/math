module

public import B0183.ProP.RestrictionRank
public import B0183.ProP.NoetherianApproximation

@[expose] public section

open B0176

noncomputable section

namespace B0183

open Filter IsLocalRing

universe u v w

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {R : Type u} [CommRing R] [IsDomain R] {a c : ℕ}
  (H : Subgroup G) (ho : IsOpen (H : Set G)) [CompactSpace H]

include ho in
omit [IsDomain R] in
theorem rankLimit_of_restriction (A : Mat (completedGroupAlgebra G R) a c)
    {m n : ℕ} (B : Mat (completedGroupAlgebra H R) m n)
    (he : ∀ U : OpenNormalSubgroup G, U.toSubgroup ≤ H →
      integralRank A U = integralRank B (subgroupIntersection H U) / H.index)
    {d : ℝ} (hd : RankLimit (B.map (toLocalization H R)) d) :
    RankLimit (A.map (toLocalization G R)) (d / H.index) := by
  intro ch
  refine ((hd (ch.subgroupChain H)).div_const (H.index : ℝ)).congr' ?_
  obtain ⟨i, hi⟩ := ch.exists_subset _ (ho.mem_nhds (one_mem H))
  filter_upwards [eventually_ge_atTop i] with j hj
  exact (he _ (fun g hg => hi (ch.decreasing hj hg))).symm

include ho in
theorem rankLimit_denominator [T2Space G] (A : Mat (LocalizedGroupAlgebra G R) a c)
    (h : ∀ (B : Mat (completedGroupAlgebra H R) (a * H.index) (c * H.index)),
      ∃ d : ℕ, RankLimit (B.map (toLocalization H R)) d) :
    ∃ d : ℕ, RankLimit A ((d : ℝ) / H.index) := by
  by_cases hc : Nonempty (SeparatingChain G)
  · obtain ⟨s, hs, M, hM⟩ := exists_smul_matrix_eq A
    obtain ⟨B, he⟩ := exists_integral_restriction H ho M
    obtain ⟨d, hd⟩ := h B
    refine ⟨d, ?_⟩
    rw [← rankLimit_smul_iff hs, hM]
    exact rankLimit_of_restriction H ho M B he hd
  · exact ⟨0, fun ch => (hc ⟨ch⟩).elim⟩

variable [T2Space G] {p : ℕ} [Fact p.Prime] [IsLocalRing R] [IsNoetherianRing R]
  [CharP (ResidueField R) p]

include ho in
theorem rankLimit_free_overgroup (hH : IsProPGroup p H)
    {X : Type w} (b : FreeProPBasis p H X) (A : Mat (LocalizedGroupAlgebra G R) a c) :
    ∃ d : ℕ, RankLimit A ((d : ℝ) / H.index) := by
  apply rankLimit_denominator H ho
  intro B
  obtain ⟨d, hd, _⟩ := noetherianFreeApproximation p R H hH X b (B.map (toLocalization H R))
  exact ⟨d, hd⟩

end B0183
