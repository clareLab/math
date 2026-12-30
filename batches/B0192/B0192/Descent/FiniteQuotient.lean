module

public import B0192.GraphRing.Subtree
public import B0192.Descent.Sylvester

@[expose] public section

namespace B0192

universe u

open MulAction

theorem graphDescent_of_finiteQuotient
    (h : ∀ (G K : Type u) [Group G] [IsMulFG G] [DivisionRing K] (T : TreeAction G)
      (N : Subgroup G) [N.Normal] [N.FiniteIndex] (X : CrossedProduct K G)
      (i : ∀ v : T.V, DivRep (X.sub (stabilizer G v))),
      T.HasFiniteQuotient → IsTorsionFreeGroup G → IsLocallyIndicable N →
        (∀ v, X.IsLinnell _ (i v)) → IsSylvesterDomain (X.treeRing T i) ∧
          ∃ U : DivRep (X.treeRing T i), U.IsUniversal ∧ X.IsLinnell ⊤ (X.treeRep T i U)) :
    GraphDescent.{u} := by
  intro G K _ _ T N _ _ X i hG hN hi
  have hd := X.graphDescent_of_fg (T := T) (i := i) hN (fun v => (hi v).2.1) (by
    intro M hm
    let _ : IsMulFG M := hm
    have hM : IsTorsionFreeGroup M := by
      intro g hg
      obtain ⟨n, hn, he⟩ := isOfFinOrder_iff_pow_eq_one.mp hg
      exact Subtype.ext (hG g (isOfFinOrder_iff_pow_eq_one.mpr
        ⟨n, hn, by rw [← Subgroup.coe_pow, he, Subgroup.coe_one]⟩))
    have hu := isLocallyIndicable_subgroupOf hN M
    apply (X.restrict M).exists_universal_of_finiteQuotient
      (T := T.restrict M) (i := X.restrictVertex M T i) hu (X.isLinnell_restrictVertex M T i hi)
    exact fun S hs j hj => h M K S (N.subgroupOf M) (X.restrict M) j hs hM hu hj)
  exact ⟨hd.2.1, hd.2.2.1, fun U hU => ⟨hd.2.2.2 U hU, X.section_basis (hd.2.2.2 U hU)⟩⟩

theorem graphDescent_of_finiteQuotient_sylvester (ha : GraphCombination.{u})
    (h : ∀ (G K : Type u) [Group G] [IsMulFG G] [DivisionRing K] (T : TreeAction G)
      (N : Subgroup G) [N.Normal] [N.FiniteIndex] (X : CrossedProduct K G)
      (i : ∀ v : T.V, DivRep (X.sub (stabilizer G v))),
      T.HasFiniteQuotient → IsTorsionFreeGroup G → IsLocallyIndicable N →
        (∀ v, X.IsLinnell _ (i v)) → IsSylvesterDomain (X.treeRing T i)) :
    GraphDescent.{u} := by
  apply graphDescent_of_finiteQuotient
  intro G K _ _ _ T N _ _ X i hf hG hN hi
  have hr := h G K T N X i hf hG hN hi
  obtain ⟨B, hb, hle⟩ := X.exists_hughesFree_of_graphCombination (T := T) (i := i) ha hN hi
  obtain ⟨U, hu, -⟩ := sylvesterUniversal _ hr
  exact ⟨hr, U, hu, X.isLinnell_treeRep_of_isSylvesterDomain hi hr hu hb (fun n => hle U n n)⟩

end B0192
