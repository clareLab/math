module

public import B0188.ProP.HomologyLimit
public import B0183.ProP.ResidualApproximation
public import B0188.ProP.ChainLimit

@[expose] public section

open B0176 B0183

namespace B0188

open Filter Topology

universe u v

variable {R : Type u} [CommRing R] [IsDomain R]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  (ch : SeparatingChain G) (hr : HasIntegralApproximation G R)

include ch hr in
theorem HasIntegralApproximation.isSylvesterDomain :
    IsSylvesterDomain (completedGroupAlgebra G R) := by
  have h : Nontrivial (completedGroupAlgebra G R) :=
    ⟨0, 1, fun he => by
      have hh := congrArg (quotientEvaluation R (ch.subgroup 0)) he
      rw [map_zero, map_one] at hh
      exact zero_ne_one hh⟩
  refine ⟨h, fun {a b c} A B hab => ?_⟩
  let f := (toLocalization G R).toRingHom
  have he : A.map f * B.map f = 0 := by
    rw [← Matrix.map_mul, hab]
    ext
    simp
  have ht := homologyLimit_of_rankLimit _ _ he (hr A) (hr B) ch
  have hle : (0 : ℝ) ≤ b - (innerRank A : ℝ) - (innerRank B : ℝ) :=
    ge_of_tendsto ht (Eventually.of_forall fun _ => by unfold normalizedHomology; positivity)
  rw [sub_sub, sub_nonneg] at hle
  exact_mod_cast hle

include ch hr in
theorem HasIntegralApproximation.tendsto_atBot {a b : ℕ}
    (A : Mat (completedGroupAlgebra G R) a b) :
    Tendsto (integralRank A) atBot (𝓝 (innerRank A : ℝ)) :=
  (rankLimit_iff_tendsto_atBot ch _ _).mp (hr A)

end B0188
