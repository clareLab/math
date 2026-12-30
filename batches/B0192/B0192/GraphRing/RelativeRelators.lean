module

public import B0192.GraphRing.RelatorConsequences
public import B0192.Tree.OneRelatorProduct

public section

namespace B0192

universe u

theorem oneRelatorConsequences_of_combination_and_basis
    (h : ∀ (A B : Type u) [Group A] [Group B] [IsMulFG A] [IsMulFG B]
      (w : Monoid.Coprod A B), IsLocallyIndicable A → IsLocallyIndicable B →
      IsMixed w → ¬ IsProperPower w → HasRelativeCombination w ∧ HasCohenLyndonBasis w) :
    OneRelatorProductEmbedding.{u} ∧ OneRelatorProductHereditary.{u} ∧
      OneRelatorEmbedding.{u} ∧ OneRelatorCoherence.{u} := by
  apply oneRelatorConsequences
  intro A B _ _ _ _ w ha hb hm hp
  obtain ⟨hi, hg⟩ := oneRelatorProduct_locallyIndicable ha hb hm hp
  exact ⟨⟨hi, h A B w ha hb hm hp⟩, hg⟩


end B0192
