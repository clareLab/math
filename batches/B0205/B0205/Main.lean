module

public import B0205.Crossed.Approximation
public import B0205.GroupRing.Main
public import B0205.Permutation.PermutationApproximation
public import B0205.Permutation.UniformApproximation
public import B0205.Permutation.CofinalCovers
public import B0205.Statements.Main

@[expose] public noncomputable section

namespace B0205

open B0194

universe u v w x

theorem twisted_rank_approximation : Statements.TwistedRankApproximation.{u, v, w} := by
  unfold Statements.TwistedRankApproximation
  exact ⟨crossedProductApproximation.{u}, GroupRing.twisted_approximation.{u, v, w},
    crossedProductExactTwist.{u}⟩

theorem greatest_sylvester_matrix_rank :
    Statements.GreatestSylvesterMatrixRank.{u, v, w, x} := by
  unfold Statements.GreatestSylvesterMatrixRank
  refine ⟨fun G E R I _ _ _ C l _ P h p _ _ hp D _ φ hφ => ⟨fun s m n A =>
    crossedProductGreatestRank.{u} G E R I C l P h p hp s D φ hφ m n A,
    fun L _ θ m n A => ?_⟩, fun G I E _ _ p _ _ l _ P h hp D _ φ hφ =>
    ⟨GroupRing.greatest_sylvester_rank.{u, v, w} G I E p l P h hp D φ hφ,
    fun L _ θ m n A => GroupRing.divisionRank_le p l P h hp φ hφ θ A,
    (GroupRing.quotient_and_idempotent_ranks.{u, v, w} G I E p l P h hp D φ hφ).2,
    (GroupRing.quotient_and_idempotent_ranks.{u, v, w} G I E p l P h hp D φ hφ).1⟩⟩
  have hg := crossedProductGreatestRank.{u} G E R I C l P h p hp
    ((divisionRank L).comap θ) D φ hφ m n A
  rw [SylvesterRank.comap_rank, SylvesterRank.rank_eq_rowRank] at hg
  exact_mod_cast hg

theorem permutation_rank_approximation : Statements.PermutationRankApproximation.{u, v} := by
  unfold Statements.PermutationRankApproximation
  exact ⟨permutation_approximation.{u, v}, uniform_permutation_approximation.{u, v},
    cofinal_stabilizer_growth.{u}, coset_stabilizer_growth.{u}⟩

end B0205
