module

public import B0192.GraphRing.Combination

public section

namespace B0192.CrossedProduct

universe u

open MulAction

variable {K G : Type u} [DivisionRing K] [Group G] {T : TreeAction G}
  {X : CrossedProduct K G} {i : ∀ v : T.V, DivRep (X.sub (stabilizer G v))}

theorem isSylvesterDomain_treeRing (hg : IsLocallyIndicable G)
    (hi : ∀ v, X.IsHughesFree _ (i v)) : IsSylvesterDomain (X.treeRing T i) := by
  have hn := isLocallyIndicable_of_injective _ (⊤ : Subgroup G).subtype_injective hg
  have hl (v) := X.isLinnell_of_isHughesFree (hi v)
  have he := X.graphDescent_of_fg (T := T) (i := i) hn (fun v => (hl v).2.1) (by
    intro M hm
    let _ : IsMulFG M := hm
    have hM := isLocallyIndicable_of_injective _ M.subtype_injective hg
    have ht := isLocallyIndicable_of_injective _ (⊤ : Subgroup M).subtype_injective hM
    apply (X.restrict M).exists_universal_of_finiteQuotient
      (T := T.restrict M) (i := X.restrictVertex M T i) ht (X.isLinnell_restrictVertex M T i hl)
    intro S hs j hj
    have hJ (w) := (X.restrict M).isHughesFree_of_isLinnell
      (isLocallyIndicable_of_injective _ (stabilizer M w).subtype_injective hM) (hj w)
    obtain ⟨⟨U, hu⟩, hf⟩ := graphCombination M K S (X.restrict M) j hM hJ
    exact ⟨isSylvesterDomain_treeRing_of_finiteQuotient ht hj hs, U, hu,
      (X.restrict M).isLinnell_of_isHughesFree (hf U hu)⟩)
  exact he.1

end B0192.CrossedProduct
