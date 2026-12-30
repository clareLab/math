module

public import B0192.Tree.Subtree

public section

namespace B0192

open SimpleGraph

variable {V : Type*} {Γ D : SimpleGraph V} {u v : V}

theorem split_walk_at_edge (p : Γ.Walk u v) (e : Sym2 V) (he : e ∈ p.edges) :
    ∃ (y x : V) (a : Γ.Walk u y) (h : Γ.Adj y x) (b : Γ.Walk x v),
      p = a.append (Walk.cons h b) ∧ s(y, x) = e := by
  induction p with
  | nil => simp at he
  | @cons u z v h q ih =>
    rw [Walk.edges_cons, List.mem_cons] at he
    rcases he with he | he
    · exact ⟨u, z, .nil, h, q, rfl, he.symm⟩
    obtain ⟨y, x, a, h', b, heq, hh⟩ := ih he
    exact ⟨y, x, .cons h a, h', b, by rw [heq, Walk.cons_append], hh⟩

theorem edges_subset_of_reachable (ht : Γ.IsTree) (hd : D ≤ Γ)
    {p : Γ.Walk u v} (hp : p.IsPath) (h : D.Reachable u v) :
    ∀ e ∈ p.edges, e ∈ D.edgeSet := by
  classical
  obtain ⟨q⟩ := h
  have he : p = q.bypass.mapLe hd := (ht.existsUnique_path u v).unique hp
    ((Walk.isPath_mapLe hd).mpr q.bypass_isPath)
  rw [he, Walk.edges_mapLe_eq_edges]
  exact fun _ hm => q.bypass.edges_subset_edgeSet hm

theorem reachable_delete_edge (p : Γ.Walk u v) (e : Sym2 V)
    (hp : ∀ t ∈ p.edges, t ∈ D.edgeSet) (hn : e ∉ p.edges) :
    (D.deleteEdges {e}).Reachable u v := by
  refine ⟨p.transfer _ ?_⟩
  intro t ht
  rw [edgeSet_deleteEdges]
  exact ⟨hp t ht, fun h => hn (Set.mem_singleton_iff.mp h ▸ ht)⟩

end B0192
