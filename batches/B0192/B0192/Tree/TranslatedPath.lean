module

public import B0192.Tree.PeriodWalk

public section

namespace B0192.TreeAction

open SimpleGraph

universe u

variable {P : Type u} [Group P] {T : TreeAction P}

theorem translated_path {w : P} {o : T.V} (p : T.graph.Walk o (w • o))
    (h : (p.append (T.smulWalk w p)).IsPath) (b : P) :
    ∃ q : T.graph.Walk (b • o) ((b * w * b⁻¹) • b • o),
      (q.append (T.smulWalk (b * w * b⁻¹) q)).IsPath ∧
      q.edges = p.edges.map (Sym2.map (T.smulHom b)) := by
  let g := b * w * b⁻¹
  have he (v : T.V) : b • w • v = g • b • v := by
    unfold g
    rw [mul_smul, inv_smul_smul, mul_smul]
  let q := (T.smulWalk b p).copy rfl (he o)
  have hq : q.edges = p.edges.map (Sym2.map (T.smulHom b)) := by
    unfold q
    rw [Walk.edges_copy, edges_smulWalk]
  refine ⟨q, ?_, hq⟩
  have hs : (q.append (T.smulWalk g q)).edges =
      (T.smulWalk b (p.append (T.smulWalk w p))).edges := by
    rw [Walk.edges_append, edges_smulWalk, hq, edges_smulWalk, Walk.edges_append,
      edges_smulWalk, List.map_append, List.map_map, List.map_map]
    congr 1
    apply List.map_congr_left
    intro t _
    induction t using Sym2.inductionOn with
    | _ v z =>
      change s(g • b • v, g • b • z) = s(b • w • v, b • w • z)
      rw [he, he]
  apply (T.isTree.isAcyclic.isPath_iff_isChain _).mpr
  rw [hs]
  exact (T.isTree.isAcyclic.isPath_iff_isChain _).mp (T.smulWalk_isPath b h)

theorem EdgeEmbedding.period_of_path (e : T.EdgeEmbedding) {w : P} {o : T.V}
    (p : T.graph.Walk o (w • o)) (h : (p.append (T.smulWalk w p)).IsPath)
    (ht : ∃ t, e.edge t ∈ p.edges) : ∃ S : Finset P, S.Nonempty ∧ e.IsPeriod w S := by
  classical
  have hi : Function.Injective e.edge := e.injective
  have hf : {t : P | e.edge t ∈ p.edges}.Finite :=
    (List.finite_toSet p.edges).preimage hi.injOn
  obtain ⟨t, ht⟩ := ht
  refine ⟨hf.toFinset, ⟨t, hf.mem_toFinset.mpr ht⟩, e.isPeriod_of_orbit _ _ ?_⟩
  intro b
  obtain ⟨q, hq, he⟩ := translated_path (T := T) p h b
  refine ⟨b • o, q, hq, ?_, ?_⟩
  · intro s hs
    rw [he] at hs
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hs
    by_cases hm : v ∈ Set.range e.edge
    · obtain ⟨a, rfl⟩ := hm
      exact Or.inr ⟨a, hf.mem_toFinset.mpr hv, e.edge_map a b⟩
    apply Or.inl
    apply e.map_mem_complement
    rw [EdgeEmbedding.complement, edgeSet_deleteEdges]
    exact ⟨p.edges_subset_edgeSet hv, hm⟩
  intro z hz
  rw [he, ← e.edge_map]
  exact List.mem_map_of_mem (hf.mem_toFinset.mp hz)

end B0192.TreeAction
