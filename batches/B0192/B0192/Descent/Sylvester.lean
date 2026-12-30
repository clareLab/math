module

public import B0192.Descent.Matrix
public import B0192.Descent.Specialization
public import B0192.Descent.VertexExtension

@[expose] public section

namespace B0192

universe u

open MulAction

namespace CrossedProduct

variable {K G : Type u} [DivisionRing K] [Group G] (X : CrossedProduct K G)
  {T : TreeAction G} {i : ∀ v : T.V, DivRep (X.sub (stabilizer G v))}
  {N : Subgroup G} [N.Normal] [N.FiniteIndex] {B : DivRep (X.sub N)}

theorem isLinnell_treeRep_of_isSylvesterDomain
    (hi : ∀ v, X.IsLinnell _ (i v)) (hR : IsSylvesterDomain (X.treeRing T i))
    {U : DivRep (X.treeRing T i)} (hU : U.IsUniversal) (hB : X.IsHughesFree N B)
    (hle : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) (X.sub N)),
      rightRank (A.map fun x => U.map (X.treeRingOf T i x)) ≤ rightRank (A.map B.map)) :
    X.IsLinnell ⊤ (X.treeRep T i U) := by
  classical
  let _ := Fintype.ofFinite (G ⧸ N)
  let s := fun a : G ⧸ N => a.out
  have hs : ∀ a, (s a : G ⧸ N) = a := QuotientGroup.out_eq'
  obtain ⟨f, e, he, hind⟩ := X.exists_matrix_representation hs hB
  obtain ⟨g, hg, -⟩ := X.existsUnique_treeRingHom_of_finiteIndex
    (T := T) (j := i) hi hB f e he
  refine X.isLinnell_treeRep_of_specialization hi hR hU hB hle g e
    (fun x => (he x).trans (hg x).symm) s hs ?_
  intro c hc
  apply hind c
  simpa only [hg] using hc

theorem hasUniqueLinnell_of_isSylvesterDomain
    (hi : ∀ v, X.IsLinnell _ (i v)) (hR : IsSylvesterDomain (X.treeRing T i))
    (hB : X.IsHughesFree N B) (hu : B.IsUniversal) : X.HasUniqueLinnell := by
  obtain ⟨U, hU, -⟩ := sylvesterUniversal _ hR
  apply X.hasUniqueLinnell_of_finiteIndex hB.1
  apply X.isLinnell_treeRep_of_isSylvesterDomain (T := T) (i := i) hi hR hU hB
  intro n A
  exact hu.2.2 (U.comp ((X.treeRingOf T i).comp (X.sub N).subtype)) n n A

end CrossedProduct

theorem graphDescent_of_isSylvesterDomain (ha : GraphCombination.{u})
    (h : ∀ (G K : Type u) [Group G] [DivisionRing K] (T : TreeAction G) (N : Subgroup G)
      [N.Normal] [N.FiniteIndex] (X : CrossedProduct K G)
      (i : ∀ v : T.V, DivRep (X.sub (stabilizer G v))),
      IsTorsionFreeGroup G → IsLocallyIndicable N → (∀ v, X.IsLinnell _ (i v)) →
        IsSylvesterDomain (X.treeRing T i)) :
    GraphDescent.{u} := by
  intro G K _ _ T N _ _ X i hG hN hi
  have hR := h G K T N X i hG hN hi
  obtain ⟨B, hB, hle⟩ := X.exists_hughesFree_of_graphCombination (T := T) (i := i) ha hN hi
  have hl (U : DivRep (X.treeRing T i)) (hU : U.IsUniversal) :
      X.IsLinnell ⊤ (X.treeRep T i U) :=
    X.isLinnell_treeRep_of_isSylvesterDomain hi hR hU hB (fun n => hle U n n)
  obtain ⟨U, hU, -⟩ := sylvesterUniversal _ hR
  exact ⟨X.hasUniqueLinnell_of_finiteIndex hN (hl U hU), ⟨U, hU⟩,
    fun V hV => ⟨hl V hV, X.section_basis (hl V hV)⟩⟩

end B0192
