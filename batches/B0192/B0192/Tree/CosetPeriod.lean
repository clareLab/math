module

public import B0192.Tree.CosetWalk

public section

namespace B0192.IsAmalgam

open SimpleGraph

universe u

variable {A B P : Type u} [Group A] [Group B] [Group P]
  {l : A →* P} {r : B →* P} (h : IsAmalgam l r 1 1)

theorem exists_coset_period (L : List (A × B)) (hn : L ≠ [])
    (hl : ∀ x ∈ L, l x.1 ≠ 1 ∧ r x.2 ≠ 1) :
    ∃ S : Finset P, S.Nonempty ∧ h.edgeEmbedding.IsPeriod (alternatingProduct l r L) S := by
  classical
  let e := h.edgeEmbedding
  let w := alternatingProduct l r L
  let S := (alternatingPrefixes l r 1 L).toFinset
  have hs : S.Nonempty := by
    obtain ⟨x, M, rfl⟩ := List.exists_cons_of_ne_nil hn
    exact ⟨1 * l x.1, List.mem_toFinset.mpr (by rw [alternatingPrefixes_cons]; simp)⟩
  refine ⟨S, hs, e.isPeriod_of_walk w S ?_⟩
  intro b
  let g := b * w * b⁻¹
  have hg : g * b = b * w := inv_mul_cancel_right _ _
  have ho : e.l (b * w) = g • e.l b := by rw [← hg, e.left]
  obtain ⟨p, hp⟩ := h.exists_coset_walk b L
  let q : h.tree.graph.Walk (e.l b) (g • e.l b) := p.copy rfl ho
  have hq : q.edges = (alternatingPrefixes l r b L).map e.edge := by
    unfold q
    rw [Walk.edges_copy]
    exact hp
  refine ⟨e.l b, q, ?_, ?_⟩
  · have hh : (h.tree.smulWalk g q).edges =
        (alternatingPrefixes l r (b * w) L).map e.edge := by
      rw [h.tree.edges_smulWalk, hq, ← hg, alternatingPrefixes_translate, List.map_map,
        List.map_map]
      exact List.map_congr_left fun a _ => e.edge_map a g
    have hc := alternatingPrefixes_chain l r e.edge e.injective b (L ++ L)
      (fun x hx => hl x ((List.mem_append.mp hx).elim id id))
    apply (h.tree.isTree.isAcyclic.isPath_iff_isChain _).mpr
    change List.IsChain (· ≠ ·) (q.append (h.tree.smulWalk g q)).edges
    rw [Walk.edges_append, hq, hh]
    rw [alternatingPrefixes_append, List.map_append] at hc
    exact hc.tail
  intro t
  change t ∈ q.edges ↔ _
  have ht := alternatingPrefixes_translate l r b 1 L
  rw [mul_one] at ht
  rw [hq, ht, List.map_map, List.mem_map]
  exact ⟨fun ⟨z, hz, he⟩ => ⟨z, List.mem_toFinset.mpr hz, he.symm⟩,
    fun ⟨z, hz, he⟩ => ⟨z, List.mem_toFinset.mp hz, he.symm⟩⟩

end B0192.IsAmalgam
