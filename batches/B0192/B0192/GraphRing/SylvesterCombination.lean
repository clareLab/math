module

public import B0192.GraphRing.PathRank
public import B0192.GraphRing.RankCriterion

public section

namespace B0192

universe u

open MulAction

namespace CrossedProduct

variable {K G : Type u} [DivisionRing K] [Group G] {X : CrossedProduct K G}
  {T : TreeAction G} {i : ∀ v : T.V, DivRep (X.sub (stabilizer G v))}

theorem isHughesFree_treeRep_of_isSylvesterDomain (hG : IsLocallyIndicable G)
    (hi : ∀ v, X.IsHughesFree _ (i v)) (hr : IsSylvesterDomain (X.treeRing T i))
    {U : DivRep (X.treeRing T i)} (hu : U.IsUniversal) :
    X.IsHughesFree ⊤ (X.treeRep T i U) := by
  refine (X.isHughesFree_iff_subgroupTwist _).mpr
    ⟨X.isEpic_treeRep T i (fun v => (hi v).2.2.1) hu.2.1, fun H hf hn n A => ?_⟩
  obtain ⟨χ, hχ, hl⟩ := exists_subgroupTwist_of_isSylvesterDomain hG hi hu hr hn hf A
  exact ⟨χ, hχ, by rw [rightRank_eq_columnRank, rightRank_eq_columnRank]; exact hl⟩

theorem graphCombination_of_isSylvesterDomain (hG : IsLocallyIndicable G)
    (hi : ∀ v, X.IsHughesFree _ (i v)) (hr : IsSylvesterDomain (X.treeRing T i)) :
    (∃ U : DivRep (X.treeRing T i), U.IsUniversal) ∧
      ∀ U : DivRep (X.treeRing T i), U.IsUniversal → X.IsHughesFree ⊤ (X.treeRep T i U) := by
  obtain ⟨U, hu, -⟩ := sylvesterUniversal _ hr
  exact ⟨⟨U, hu⟩, fun _ => isHughesFree_treeRep_of_isSylvesterDomain hG hi hr⟩

end CrossedProduct

theorem graphCombination_of_finiteQuotient_sylvester
    (h : ∀ (G K : Type u) [Group G] [IsMulFG G] [DivisionRing K] (T : TreeAction G)
      (X : CrossedProduct K G) (i : ∀ v : T.V, DivRep (X.sub (stabilizer G v))),
      T.HasFiniteQuotient → IsLocallyIndicable G → (∀ v, X.IsHughesFree _ (i v)) →
        IsSylvesterDomain (X.treeRing T i)) :
    GraphCombination.{u} := by
  apply graphCombination_iff_finiteQuotient.mpr
  intro G K _ _ _ T X i ht hg hi
  obtain ⟨⟨U, hu⟩, hf⟩ := CrossedProduct.graphCombination_of_isSylvesterDomain hg hi
    (h G K T X i ht hg hi)
  exact ⟨U, hu, hf U hu⟩

end B0192
