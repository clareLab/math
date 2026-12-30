module

public import B0192.GraphRing.Combination
public import B0192.CrossedProduct.LocalUniqueness

public section

namespace B0192.CrossedProduct

universe u

open MulAction

variable {G K : Type u} [Group G] [DivisionRing K] {X : CrossedProduct K G}
  {T : TreeAction G} {i : ∀ v : T.V, DivRep (X.sub (stabilizer G v))}

theorem exists_universal_linnell_of_finiteIndex [IsMulFG G]
    {N : Subgroup G} [N.FiniteIndex] (hn : IsLocallyIndicable N)
    (hi : ∀ v, X.IsLinnell _ (i v)) :
    IsSylvesterDomain (X.treeRing T i) ∧
      ∃ U : DivRep (X.treeRing T i), U.IsUniversal ∧ X.IsLinnell ⊤ (X.treeRep T i U) := by
  apply X.exists_universal_of_finiteQuotient (T := T) (i := i) hn hi
  intro S hs j hj
  have hc := isLocallyIndicable_of_le N.normalCore_le hn
  have hr := isSylvesterDomain_treeRing_of_finiteQuotient (T := S) (X := X) (i := j) hc hj hs
  obtain ⟨B, hb, hle⟩ :=
    X.exists_hughesFree_of_graphCombination (T := S) (i := j) graphCombination hc hj
  obtain ⟨U, hu, -⟩ := sylvesterUniversal _ hr
  exact ⟨hr, U, hu, X.isLinnell_treeRep_of_isSylvesterDomain hj hr hu hb
    (fun n => hle U n n)⟩

theorem exists_universal_linnell_restriction
    (hg : ∀ M : Subgroup G, M.FG → ∃ N : Subgroup M, N.FiniteIndex ∧ IsLocallyIndicable N)
    (hi : ∀ v, X.IsLinnell _ (i v)) (M : Subgroup G) (hm : M.FG) :
    (X.restrict M).HasUniqueLinnell ∧ IsSylvesterDomain (X.restrictedTreeRing T i M) ∧
      ∃ U : DivRep (X.restrictedTreeRing T i M), U.IsUniversal ∧
        X.IsLinnell M (U.comp (X.restrictedTreeMap T i M)) := by
  let _ : IsMulFG M := hm
  obtain ⟨N, hf, hn⟩ := hg M hm
  obtain ⟨hr, U, hu, hl⟩ := exists_universal_linnell_of_finiteIndex (X := X.restrict M)
    (T := T.restrict M) (i := X.restrictVertex M T i) hn (X.isLinnell_restrictVertex M T i hi)
  exact ⟨(X.restrict M).hasUniqueLinnell_of_finiteIndex hn hl, hr, U, hu,
    X.isLinnell_of_restrict M hl⟩

end B0192.CrossedProduct
