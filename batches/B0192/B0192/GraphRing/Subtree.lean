module

public import B0192.GraphRing.Domination
public import B0192.Tree.FiniteQuotient

@[expose] public section

namespace B0192

universe u

open MulAction

namespace CrossedProduct

variable {G K : Type u} [Group G] [DivisionRing K] (X : CrossedProduct K G)
  {T : TreeAction G} {N : Subgroup G} [N.FiniteIndex] (hN : IsLocallyIndicable N)
  {i : ∀ v : T.V, DivRep (X.sub (stabilizer G v))} (hi : ∀ v, X.IsLinnell _ (i v))

include hi hN

theorem exists_equiv_subtree (W : Set T.V) (hW : ∀ (g : G) v, v ∈ W → g • v ∈ W)
    (hc : (T.graph.induce W).Connected) (j : ∀ w : (T.subtree W hW hc).V,
      DivRep (X.sub (stabilizer G w))) (hj : ∀ w, X.IsLinnell _ (j w)) :
    ∃! e : X.treeRing T i ≃+* X.treeRing (T.subtree W hW hc) j,
      ∀ x, e (X.treeRingOf T i x) = X.treeRingOf (T.subtree W hW hc) j x := by
  refine X.exists_treeRingEquiv_of_domination hN hi hj ?_ ?_
  · intro v
    obtain ⟨w, hw, h⟩ := T.exists_stabilizer_le_subtree hW hc v
    exact ⟨T.toSubtree hW hc ⟨w, hw⟩, fun g hg =>
      (T.mem_stabilizer_subtree_iff _ _).mpr (h hg)⟩
  · intro w
    exact ⟨T.ofSubtree w, fun g hg => (T.mem_stabilizer_subtree_iff w g).mp hg⟩

theorem exists_universal_of_finiteQuotient [IsMulFG G]
    (h : ∀ S : TreeAction G, S.HasFiniteQuotient →
      ∀ j : ∀ w : S.V, DivRep (X.sub (stabilizer G w)), (∀ w, X.IsLinnell _ (j w)) →
        IsSylvesterDomain (X.treeRing S j) ∧
          ∃ U : DivRep (X.treeRing S j), U.IsUniversal ∧ X.IsLinnell ⊤ (X.treeRep S j U)) :
    IsSylvesterDomain (X.treeRing T i) ∧
      ∃ V : DivRep (X.treeRing T i), V.IsUniversal ∧ X.IsLinnell ⊤ (X.treeRep T i V) := by
  obtain ⟨W, hW, hc, hf⟩ := T.exists_subtree_hasFiniteQuotient
  let S := T.subtree W hW hc
  have hex (w : S.V) : ∃ d : DivRep (X.sub (stabilizer G w)), X.IsLinnell _ d := by
    have he : stabilizer G w = stabilizer G (T.ofSubtree w : T.V) :=
      Subgroup.ext (T.mem_stabilizer_subtree_iff w)
    rw [he]
    exact ⟨_, hi _⟩
  choose j hj using hex
  obtain ⟨e, he, -⟩ := X.exists_equiv_subtree hN hi W hW hc j hj
  obtain ⟨hs, U, hu, hl⟩ := h S hf j hj
  refine ⟨isSylvesterDomain_of_equiv e hs, _, hu.comp_equiv e,
    X.isLinnell_of_ringEquiv hl (RingEquiv.refl U.D) ?_⟩
  exact fun s => congrArg U.map (he s).symm

end CrossedProduct

theorem graphCombination_of_finiteQuotient
    (h : ∀ (G K : Type u) [Group G] [IsMulFG G] [DivisionRing K] (T : TreeAction G)
      (X : CrossedProduct K G) (i : ∀ v : T.V, DivRep (X.sub (stabilizer G v))),
      T.HasFiniteQuotient → IsLocallyIndicable G → (∀ v, X.IsHughesFree _ (i v)) →
        IsSylvesterDomain (X.treeRing T i) ∧
          ∃ U : DivRep (X.treeRing T i), U.IsUniversal ∧ X.IsHughesFree ⊤ (X.treeRep T i U)) :
    GraphCombination.{u} := by
  apply graphCombination_of_finitely_generated
  intro G K _ _ _ T X i hG hi
  have ht := isLocallyIndicable_of_injective _ (⊤ : Subgroup G).subtype_injective hG
  have hr := X.exists_universal_of_finiteQuotient (T := T) (i := i) ht
    (fun v => X.isLinnell_of_isHughesFree (hi v)) (by
      intro S hs j hj
      obtain ⟨hr, U, hu, hh⟩ := h G K S X j hs hG fun w =>
        X.isHughesFree_of_isLinnell
          (isLocallyIndicable_of_injective _ (stabilizer G w).subtype_injective hG) (hj w)
      exact ⟨hr, U, hu, X.isLinnell_of_isHughesFree hh⟩)
  obtain ⟨hs, U, hu, hh⟩ := hr
  exact ⟨hs, U, hu, X.isHughesFree_of_isLinnell ht hh⟩

end B0192
