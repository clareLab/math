module

public import B0192.Descent.Graph
public import B0192.Descent.Injective
public import B0192.Descent.Rank

@[expose] public section

namespace B0192

universe u

open MulAction

theorem graphDescent_of_rank (hA : GraphCombination.{u})
    (h : ∀ (G K : Type u) [Group G] [DivisionRing K] (T : TreeAction G) (N : Subgroup G)
      [N.Normal] [N.FiniteIndex] (X : CrossedProduct K G)
      (i : ∀ v : T.V, DivRep (X.sub (stabilizer G v))),
      IsTorsionFreeGroup G → IsLocallyIndicable N → (∀ v, X.IsLinnell _ (i v)) →
        ∀ B : DivRep (X.sub N), X.IsHughesFree N B →
          ∃ U : DivRep (X.treeRing T i), U.IsUniversal ∧
            (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) (X.sub N)),
              rightRank (A.map B.map) ≤ rightRank (A.map fun x => U.map (X.treeRingOf T i x))) ∧
            ∃ s : G ⧸ N → G, (∀ a, (s a : G ⧸ N) = a) ∧
              LinearIndependent (X.coefficientField (X.treeRep T i U) N)
                (fun a => (X.treeRep T i U).map (X.subUnit ⊤ ⟨s a, Subgroup.mem_top _⟩))) :
    GraphDescent.{u} := by
  apply graphDescent_of_exists
  intro G K _ _ T N _ _ X i hG hN hi
  obtain ⟨B, hB, hle⟩ := X.exists_hughesFree_of_graphCombination (T := T) (i := i) hA hN hi
  obtain ⟨U, hU, hge, s, hs, hlin⟩ := h G K T N X i hG hN hi B hB
  obtain ⟨e, he⟩ := X.exists_embedding_of_rank_eq hB.2.2.1 U fun n A =>
    le_antisymm (hge n A) (hle U n n A)
  refine ⟨U, hU, ?_, ⟨B, hB, e, he⟩, s, hs, hlin⟩
  let f := U.map.comp (X.treeRingOf T i)
  let F : Subfield U.D := X.coefficientField (X.treeRep T i U) N
  have hf : ∀ x : X.sub N, f x ∈ F := fun x =>
    Subfield.subset_closure ⟨⟨x, X.mem_sub_top _⟩, x.2, rfl⟩
  have hinj : ∀ x : X.sub N, f x = 0 → x = 0 := by
    intro x hx
    apply hB.2.1
    apply e.injective
    rw [he, map_zero, map_zero]
    exact hx
  have hr : ∀ g, ∃ a, g * (s a)⁻¹ ∈ N := by
    intro g
    have hh := QuotientGroup.eq_iff_div_mem.1 (hs ↑g).symm
    rw [div_eq_mul_inv] at hh
    exact ⟨↑g, hh⟩
  let _ := Fintype.ofFinite (G ⧸ N)
  have hfi := X.injective_of_transversal f F hf hinj hr hlin
  exact fun a b hab => hfi (congrArg U.map hab)

end B0192
