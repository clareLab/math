module

public import B0192.GraphRing.FreeProductRelator

public section

namespace B0192

universe u

theorem oneRelatorProductEmbedding : OneRelatorProductEmbedding.{u} := oneRelatorTheorems.1

theorem oneRelatorProductHereditary : OneRelatorProductHereditary.{u} := oneRelatorTheorems.2.1

theorem oneRelatorEmbedding : OneRelatorEmbedding.{u} := oneRelatorTheorems.2.2.1

theorem oneRelatorCoherence : OneRelatorCoherence.{u} := oneRelatorTheorems.2.2.2


end B0192

namespace B0192

open MulAction

universe u

theorem treeRelator : TreeRelator.{u} := by
  intro P _ T w o p hl ht hp he hs N q
  obtain ⟨hr, hb⟩ := TreeAction.relatorConclusion (T := T) hl ht hp p hs he
  obtain ⟨x, y, he⟩ := he
  obtain ⟨hg, hk⟩ := TreeAction.relator_deletion (T := T) hl hp p hs he
    (ht x y (p.edges_subset_edgeSet he))
  refine ⟨hg, fun v => ?_, hb, hr⟩
  rw [← MonoidHom.ker_eq_bot_iff]
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro a ha
  have hm : a.val ∈ N := (QuotientGroup.eq_one_iff _).mp ha
  apply Subtype.ext
  apply Subgroup.disjoint_def.mp (hk v) hm
  apply (T.mem_componentStabilizer x y v a.val).mpr
  rw [mem_stabilizer_iff.mp a.2]

theorem oneRelatorProductSubgroups : OneRelatorProductSubgroups.{u} := by
  intro A B _ _ w ha hb hl hr hp N q L K _ X hx hy
  have hm : IsMixed w := ⟨hl, hr⟩
  have hn : ¬ IsProperPower w := by
    rintro ⟨a, n, h, he⟩
    exact hp a n h he
  obtain ⟨_, hg⟩ := oneRelatorProduct_locallyIndicable ha hb hm hn
  obtain ⟨hc, _⟩ := oneRelatorProduct_relativeCombination_and_basis ha hb hm hn
  exact hc L K L.subtype X (isLocallyIndicable_of_injective L.subtype L.subtype_injective hg) hx hy


end B0192
