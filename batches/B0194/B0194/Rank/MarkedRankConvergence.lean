module

public import B0194.Rank.MarkedApproximation

public section

namespace B0194

universe u v w z

theorem marked_rank_convergence : Statements.MarkedRankConvergence.{u, v, w, z} := by
  intro F G _ _ I Q _ q p l h m n A
  have he : MarkedConvergence q.rangeRestrict p l := by
    intro g
    filter_upwards [h g] with i hi
    exact hi.trans ⟨fun hq => Subtype.ext hq, fun hq => congrArg Subtype.val hq⟩
  dsimp only
  rw [← vnRank_rangeRestrict q A]
  refine ⟨fun _ ha => he.rank_lower_bound q.rangeRestrict_surjective A ha, fun hm => ?_⟩
  apply he.tendsto_of_maximal q.rangeRestrict_surjective _ A
  exact hm.elim (fun ha => maximal_vnRank (maximalRank_of_amenable ⊤ ha)) id

end B0194
