module

public import B0083.DegreeReduction.Simple

@[expose] public section

namespace B0083

open B0073 B0073.Network

namespace Network

open Classical

noncomputable section

variable {N : Network}

theorem adj_of_ends (hN : N.IsSimple) (e : N.E) :
    N.underlyingGraph.Adj (N.ends e).1 (N.ends e).2 := by
  unfold underlyingGraph
  rw [SimpleGraph.fromRel_adj]
  exact ⟨hN.1 e, Or.inl ⟨e, rfl⟩⟩

theorem reachable_path (hN : N.IsSimple) (π : NonterminalDart N) (b : Bool) :
    ∀ (n : ℕ) (i : Fin (dartCount N)), i.val = n →
      (degreeReduction N).underlyingGraph.Reachable (Sum.inr (Sum.inr (π, i, b)))
        (Sum.inr (Sum.inl π)) := by
  intro n
  induction n <;> intro i hi <;>
    have e : (degreeReduction N).underlyingGraph.Adj (predecessor N π i b)
        (Sum.inr (Sum.inr (π, i, b))) :=
      adj_of_ends (degreeReduction_isSimple hN) (Sum.inr (Sum.inr (π, i, b)))
  case zero =>
    rw [predecessor_eq_nonterminal_iff.mpr ⟨hi, rfl⟩] at e
    exact e.symm.reachable
  case succ n ih =>
    have hj : n < dartCount N := by have := i.isLt; omega
    have hp : predecessor N π i b = Sum.inr (Sum.inr (π, ⟨n, hj⟩, b)) :=
      predecessor_eq_path_iff.mpr ⟨rfl, by show n + 1 = i.val; omega, rfl⟩
    rw [hp] at e
    exact e.symm.reachable.trans (ih _ rfl)

theorem reachable_dart_of_dartPair (hN : N.IsSimple) (x : DartPair N) :
    (degreeReduction N).underlyingGraph.Reachable (Sum.inr (Sum.inl x.1.1))
      (Sum.inr (Sum.inl ⟨x.1.2, not_isTerminal_of_dartPair N x⟩)) := by
  have e := adj_of_ends (degreeReduction_isSimple hN) (Sum.inr (Sum.inl x))
  change (degreeReduction N).underlyingGraph.Adj (Sum.inr (Sum.inr (x.1.1, dartRank N x.1.2, true)))
    (Sum.inr (Sum.inr (⟨x.1.2, not_isTerminal_of_dartPair N x⟩, dartRank N x.1.1.1, false))) at e
  exact (reachable_path hN x.1.1 true _ _ rfl).symm.trans
    (e.reachable.trans (reachable_path hN _ false _ _ rfl))

theorem reachable_dartImage_of_tail_eq (hN : N.IsSimple) {π π' : Dart N}
    (h : tail N π = tail N π') :
    (degreeReduction N).underlyingGraph.Reachable (dartImage N π) (dartImage N π') := by
  by_cases ht : IsTerminal N (tail N π)
  · have ht' : IsTerminal N (tail N π') := h ▸ ht
    have e : dartImage N π = dartImage N π' := by
      rw [dartImage_terminal ht, dartImage_terminal ht']
      exact congrArg Sum.inl (Subtype.ext h)
    rw [e]
  · by_cases hπ : π = π'
    · rw [hπ]
    · have ht' : ¬IsTerminal N (tail N π') := h ▸ ht
      rw [dartImage_nonterminal ⟨π, ht⟩, dartImage_nonterminal ⟨π', ht'⟩]
      exact reachable_dart_of_dartPair hN ⟨(⟨π, ht⟩, π'), h.symm, fun e => hπ e.symm⟩

theorem reachable_dartImage_of_walk (hN : N.IsSimple) {u w : N.V}
    (q : N.underlyingGraph.Walk u w) : ∀ π π' : Dart N, tail N π = u → tail N π' = w →
      (degreeReduction N).underlyingGraph.Reachable (dartImage N π) (dartImage N π') := by
  induction q with
  | nil =>
    intro π π' h h'
    exact reachable_dartImage_of_tail_eq hN (h.trans h'.symm)
  | @cons a b _ hadj q ih =>
    intro π π' h h'
    obtain ⟨σ, σ', hσ, hσ', hσσ'⟩ : ∃ σ σ' : Dart N, tail N σ = a ∧ tail N σ' = b ∧
        (degreeReduction N).underlyingGraph.Adj (dartImage N σ) (dartImage N σ') := by
      unfold underlyingGraph at hadj
      rw [SimpleGraph.fromRel_adj] at hadj
      have hd := fun e : N.E => adj_of_ends (degreeReduction_isSimple hN) (Sum.inl e)
      obtain ⟨-, ⟨e, he⟩ | ⟨e, he⟩⟩ := hadj
      · exact ⟨(e, true), (e, false), by rw [tail_true, he], by rw [tail_false, he], hd e⟩
      · exact ⟨(e, false), (e, true), by rw [tail_false, he], by rw [tail_true, he], (hd e).symm⟩
    exact (reachable_dartImage_of_tail_eq hN (h.trans hσ.symm)).trans
      (hσσ'.reachable.trans (ih _ _ hσ' h'))

theorem exists_edge_of_connected (hc : N.underlyingGraph.Connected) {u w : N.V} (huw : u ≠ w)
    (v : N.V) : ∃ e, (N.ends e).1 = v ∨ (N.ends e).2 = v := by
  obtain ⟨x, hx⟩ : ∃ x, x ≠ v := by
    by_cases h : u = v
    · exact ⟨w, fun h' => huw (h.trans h'.symm)⟩
    · exact ⟨u, h⟩
  obtain ⟨q⟩ := hc.preconnected v x
  cases q with
  | nil => exact absurd rfl hx
  | cons hadj _ =>
    unfold underlyingGraph at hadj
    rw [SimpleGraph.fromRel_adj] at hadj
    obtain ⟨-, ⟨e, he⟩ | ⟨e, he⟩⟩ := hadj
    · exact ⟨e, Or.inl (by rw [he])⟩
    · exact ⟨e, Or.inr (by rw [he])⟩

theorem exists_reachable_dartImage (hN : N.IsSimple) (hleaf : N.HasLeafTerminals)
    (x : DegreeReductionVertex N) :
    ∃ π : Dart N, (degreeReduction N).underlyingGraph.Reachable x (dartImage N π) := by
  rcases x with ⟨v, hv⟩ | π | ⟨π, i, b⟩
  · have hl : N.IsLeaf v := by
      obtain ⟨j, hj | hj⟩ := hv
      · rw [← hj]
        exact (hleaf.2.2.2 j).1
      · rw [← hj]
        exact (hleaf.2.2.2 j).2
    unfold IsLeaf at hl
    obtain ⟨e, he⟩ := Finset.card_eq_one.mp hl
    have hm : e ∈ Finset.univ.filter fun e => (N.ends e).1 = v ∨ (N.ends e).2 = v := by
      rw [he]
      exact Finset.mem_singleton_self e
    rw [Finset.mem_filter] at hm
    obtain ⟨σ, rfl⟩ : ∃ σ : Dart N, tail N σ = v := by
      rcases hm.2 with h | h
      · exact ⟨(e, true), (tail_true e).trans h⟩
      · exact ⟨(e, false), (tail_false e).trans h⟩
    exact ⟨σ, by rw [dartImage_terminal hv]⟩
  · refine ⟨π.1, ?_⟩
    rw [dartImage_nonterminal]
  · refine ⟨π.1, ?_⟩
    rw [dartImage_nonterminal]
    exact reachable_path hN π b _ i rfl

theorem degreeReduction_connected (hN : N.IsSimple) (hleaf : N.HasLeafTerminals)
    (hc : N.underlyingGraph.Connected) (i : N.S) :
    (degreeReduction N).underlyingGraph.Connected := by
  rw [SimpleGraph.connected_iff]
  refine ⟨fun x y => ?_, ⟨(degreeReduction N).src i⟩⟩
  obtain ⟨π, hx⟩ := exists_reachable_dartImage hN hleaf x
  obtain ⟨π', hy⟩ := exists_reachable_dartImage hN hleaf y
  obtain ⟨q⟩ := hc.preconnected (tail N π) (tail N π')
  exact hx.trans ((reachable_dartImage_of_walk hN q π π' rfl rfl).trans hy.symm)

end

end Network

end B0083
