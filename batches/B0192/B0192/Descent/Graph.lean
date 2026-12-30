module

public import B0192.Descent.Section
public import B0192.GraphRing.Generation

@[expose] public section

namespace B0192

universe u

open MulAction

theorem graphDescent_of_exists
    (h : ∀ (G K : Type u) [Group G] [DivisionRing K] (T : TreeAction G) (N : Subgroup G)
      [N.Normal] [N.FiniteIndex] (X : CrossedProduct K G)
      (i : ∀ v : T.V, DivRep (X.sub (stabilizer G v))),
      IsTorsionFreeGroup G → IsLocallyIndicable N → (∀ v, X.IsLinnell _ (i v)) →
        ∃ U : DivRep (X.treeRing T i), U.IsUniversal ∧ Function.Injective (X.treeRingOf T i) ∧
          (∃ j : DivRep (X.sub N), X.IsHughesFree N j ∧ ∃ e : j.D →+* U.D,
            ∀ s : X.sub N, e (j.map s) = U.map (X.treeRingOf T i s)) ∧
          ∃ s : G ⧸ N → G, (∀ a, (s a : G ⧸ N) = a) ∧
            LinearIndependent (X.coefficientField (X.treeRep T i U) N)
              (fun a => (X.treeRep T i U).map (X.subUnit ⊤ ⟨s a, Subgroup.mem_top _⟩))) :
    GraphDescent.{u} := by
  intro G K _ _ T N _ _ X i hG hN hi
  obtain ⟨U, hU, hinj, ⟨j, hj, e, he⟩, s, hs, hlin⟩ := h G K T N X i hG hN hi
  have hrep : X.IsLinnell ⊤ (X.treeRep T i U) := by
    refine X.isLinnell_of_finiteIndex (N := N) le_top ?_
      (X.isEpic_treeRep T i (fun v => (hi v).2.1) hU.2.1) ?_
      (X.isLinnell_of_isHughesFree hj) e ?_
    · exact fun a b hab => Subtype.ext (hinj (hU.1 hab))
    · apply X.independentCosets_of_transversal _ hlin
      intro g
      refine ⟨↑(g : G), ?_⟩
      have hh := QuotientGroup.eq_iff_div_mem.1 (hs ↑(g : G)).symm
      rw [div_eq_mul_inv] at hh
      exact hh
    · intro a b hab
      exact (he a).trans (congrArg (fun x => U.map (X.treeRingOf T i x)) hab)
  refine ⟨X.hasUniqueLinnell_of_finiteIndex hN hrep, ⟨U, hU⟩, fun V hV => ?_⟩
  obtain ⟨φ, hφ, -⟩ := hU.existsUnique_ringEquiv hV
  have hv : X.IsLinnell ⊤ (X.treeRep T i V) :=
    X.isLinnell_of_ringEquiv hrep φ (fun x => hφ (X.treeRingOf T i x))
  exact ⟨hv, X.section_basis hv⟩

end B0192
