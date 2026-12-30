module

public import B0192.GraphRing.Sylvester
public import B0192.GraphRing.SylvesterCombination
public import B0192.Descent.FiniteQuotient
public import B0192.Reduction

public section

namespace B0192

universe u

theorem graphCombination : GraphCombination.{u} := by
  apply graphCombination_of_finiteQuotient_sylvester
  intro G K _ _ _ T X i ht hg hi
  have hn := isLocallyIndicable_of_injective (⊤ : Subgroup G).subtype
    (⊤ : Subgroup G).subtype_injective hg
  exact CrossedProduct.isSylvesterDomain_treeRing_of_finiteQuotient hn
    (fun v => X.isLinnell_of_isHughesFree (hi v)) ht

theorem groupCombination : GroupCombination.{u} :=
  groupCombination_of_graphCombination graphCombination

theorem hereditaryGroupCombination : HereditaryGroupCombination.{u} :=
  hereditaryGroupCombination_of_graphCombination graphCombination

theorem graphDescent : GraphDescent.{u} := by
  apply graphDescent_of_finiteQuotient_sylvester graphCombination
  intro G K _ _ _ T N _ _ X i ht _ hn hi
  exact CrossedProduct.isSylvesterDomain_treeRing_of_finiteQuotient hn hi ht

end B0192
