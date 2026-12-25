module

public import B0073.Statements.Main

@[expose] public section

namespace B0126

open B0073 B0073.Network

namespace Network

variable (N : B0073.Network) (k n : ℕ)

abbrev SplitVertex : Type := N.V ⊕ (N.E × Fin n) ⊕ (N.S × Fin k × Bool)

abbrev SplitEdge : Type := (N.E × Fin n × Bool) ⊕ (N.S × Fin k × Bool)

def splitEnds : SplitEdge N k n → SplitVertex N k n × SplitVertex N k n
  | .inl (e, j, true) => (.inl (N.ends e).1, .inr (.inl (e, j)))
  | .inl (e, j, false) => (.inr (.inl (e, j)), .inl (N.ends e).2)
  | .inr (i, a, true) => (.inr (.inr (i, a, true)), .inl (N.src i))
  | .inr (i, a, false) => (.inl (N.snk i), .inr (.inr (i, a, false)))

abbrev splitNetwork : B0073.Network where
  V := SplitVertex N k n
  E := SplitEdge N k n
  S := N.S × Fin k
  ends := splitEnds N k n
  cap _ := 1
  src j := .inr (.inr (j.1, j.2, true))
  snk j := .inr (.inr (j.1, j.2, false))

variable {N k n}

theorem splitNetwork_isSimple (hloop : ∀ e, (N.ends e).1 ≠ (N.ends e).2) :
    (splitNetwork N k n).IsSimple := by
  have hloop' : ∀ e, (N.ends e).2 ≠ (N.ends e).1 := fun e h => hloop e h.symm
  refine ⟨?_, ?_⟩
  · rintro (⟨e, j, _ | _⟩ | ⟨i, a, _ | _⟩) <;> simp [splitEnds]
  · rintro (⟨e, j, _ | _⟩ | ⟨i, a, _ | _⟩) (⟨e', j', _ | _⟩ | ⟨i', a', _ | _⟩) h <;>
      simp_all [splitEnds, Prod.swap] <;>
      first
        | (obtain ⟨⟨rfl, rfl⟩, h⟩ := h; exact hloop' _ h)
        | (obtain ⟨h, rfl, rfl⟩ := h; exact hloop _ h)

theorem splitNetwork_isLeaf_src (j : N.S × Fin k) :
    (splitNetwork N k n).IsLeaf ((splitNetwork N k n).src j) := by
  refine Finset.card_eq_one.mpr ⟨Sum.inr (j.1, j.2, true), ?_⟩
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  rcases x with ⟨e, j', _ | _⟩ | ⟨i, a, _ | _⟩ <;> simp [splitEnds, Prod.ext_iff]

theorem splitNetwork_isLeaf_snk (j : N.S × Fin k) :
    (splitNetwork N k n).IsLeaf ((splitNetwork N k n).snk j) := by
  refine Finset.card_eq_one.mpr ⟨Sum.inr (j.1, j.2, false), ?_⟩
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  rcases x with ⟨e, j', _ | _⟩ | ⟨i, a, _ | _⟩ <;> simp [splitEnds, Prod.ext_iff]

theorem splitNetwork_hasLeafTerminals : (splitNetwork N k n).HasLeafTerminals := by
  refine ⟨fun j j' h => ?_, fun j j' h => ?_, fun j j' => by simp, fun j =>
    ⟨splitNetwork_isLeaf_src j, splitNetwork_isLeaf_snk j⟩⟩
  · simp only [Sum.inr.injEq, Prod.mk.injEq, and_true] at h
    exact Prod.ext h.1 h.2
  · simp only [Sum.inr.injEq, Prod.mk.injEq, and_true] at h
    exact Prod.ext h.1 h.2

theorem card_splitNetwork_vertex :
    Fintype.card (splitNetwork N k n).V =
      Fintype.card N.V + n * Fintype.card N.E + 2 * k * Fintype.card N.S := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  ring

theorem card_splitNetwork_session :
    Fintype.card (splitNetwork N k n).S = k * Fintype.card N.S := by
  simp only [Fintype.card_prod, Fintype.card_fin]
  ring

theorem card_le_card_splitNetwork :
    Fintype.card N.V ≤ Fintype.card (splitNetwork N k n).V :=
  Fintype.card_le_of_injective (Sum.inl : N.V → SplitVertex N k n) Sum.inl_injective

theorem splitNetwork_exists_edge (hn : 0 < n)
    (hedge : ∀ v, ∃ e, (N.ends e).1 = v ∨ (N.ends e).2 = v) (x : (splitNetwork N k n).V) :
    ∃ y, ((splitNetwork N k n).ends y).1 = x ∨ ((splitNetwork N k n).ends y).2 = x := by
  rcases x with v | ⟨e, j⟩ | ⟨i, a, _ | _⟩
  · obtain ⟨e, he | he⟩ := hedge v
    · exact ⟨Sum.inl (e, ⟨0, hn⟩, true), Or.inl (by simp [splitEnds, he])⟩
    · exact ⟨Sum.inl (e, ⟨0, hn⟩, false), Or.inr (by simp [splitEnds, he])⟩
  · exact ⟨Sum.inl (e, j, true), Or.inr rfl⟩
  · exact ⟨Sum.inr (i, a, false), Or.inr rfl⟩
  · exact ⟨Sum.inr (i, a, true), Or.inl rfl⟩

theorem splitNetwork_adj {x y : (splitNetwork N k n).V} (hxy : x ≠ y)
    (y' : (splitNetwork N k n).E) (h : (splitNetwork N k n).ends y' = (x, y)) :
    (splitNetwork N k n).underlyingGraph.Adj x y := by
  rw [underlyingGraph, SimpleGraph.fromRel_adj]
  exact ⟨hxy, Or.inl ⟨y', h⟩⟩

theorem splitNetwork_reachable_of_adj (hn : 0 < n) {u w : N.V} (h : N.underlyingGraph.Adj u w) :
    (splitNetwork N k n).underlyingGraph.Reachable (Sum.inl u) (Sum.inl w) := by
  rw [underlyingGraph, SimpleGraph.fromRel_adj] at h
  have key : ∀ e : N.E, (splitNetwork N k n).underlyingGraph.Reachable
      (Sum.inl (N.ends e).1) (Sum.inl (N.ends e).2) := by
    intro e
    have h1 := splitNetwork_adj (k := k) (x := Sum.inl (N.ends e).1)
      (y := Sum.inr (Sum.inl (e, ⟨0, hn⟩))) (by simp) (Sum.inl (e, ⟨0, hn⟩, true)) rfl
    have h2 := splitNetwork_adj (k := k) (x := Sum.inr (Sum.inl (e, ⟨0, hn⟩)))
      (y := Sum.inl (N.ends e).2) (by simp) (Sum.inl (e, ⟨0, hn⟩, false)) rfl
    exact h1.reachable.trans h2.reachable
  rcases h.2 with ⟨e, he⟩ | ⟨e, he⟩
  · have := key e
    rwa [he] at this
  · have := key e
    rw [he] at this
    exact this.symm

theorem splitNetwork_reachable (hn : 0 < n) {u w : N.V} (h : N.underlyingGraph.Reachable u w) :
    (splitNetwork N k n).underlyingGraph.Reachable (Sum.inl u) (Sum.inl w) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | cons hadj _ ih => exact (splitNetwork_reachable_of_adj hn hadj).trans ih

theorem splitNetwork_exists_reachable_inl (x : (splitNetwork N k n).V) :
    ∃ v : N.V, (splitNetwork N k n).underlyingGraph.Reachable (Sum.inl v) x := by
  rcases x with v | ⟨e, j⟩ | ⟨i, a, _ | _⟩
  · exact ⟨v, SimpleGraph.Reachable.refl _⟩
  · exact ⟨(N.ends e).1, (splitNetwork_adj (by simp) (Sum.inl (e, j, true)) rfl).reachable⟩
  · exact ⟨N.snk i, (splitNetwork_adj (by simp) (Sum.inr (i, a, false)) rfl).reachable⟩
  · exact ⟨N.src i, (splitNetwork_adj (by simp) (Sum.inr (i, a, true)) rfl).reachable.symm⟩

theorem splitNetwork_connected (hn : 0 < n) (hc : N.underlyingGraph.Connected) :
    (splitNetwork N k n).underlyingGraph.Connected := by
  rw [SimpleGraph.connected_iff]
  obtain ⟨v₀⟩ := hc.nonempty
  refine ⟨fun x y => ?_, ⟨Sum.inl v₀⟩⟩
  obtain ⟨u, hu⟩ := splitNetwork_exists_reachable_inl x
  obtain ⟨w, hw⟩ := splitNetwork_exists_reachable_inl y
  exact hu.symm.trans ((splitNetwork_reachable hn (hc.preconnected u w)).trans hw)

end Network

end B0126
