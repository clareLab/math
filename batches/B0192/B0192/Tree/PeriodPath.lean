module

public import B0192.Tree.PathEdges

public section

namespace B0192.TreeAction

open SimpleGraph

universe u

variable {G : Type u} [Group G] {T : TreeAction G} {g : G} {x y o : T.V}

theorem edges_smulWalk (T : TreeAction G) (g : G) {u v : T.V} (p : T.graph.Walk u v) :
    (T.smulWalk g p).edges = p.edges.map (Sym2.map (T.smulHom g)) :=
  Walk.edges_map _ _

theorem rotate_path_at_edge (a : T.graph.Walk o y) (h : T.graph.Adj y x)
    (b : T.graph.Walk x (g • o))
    (p : T.graph.Walk o (g • o)) (hp : p = a.append (.cons h b))
    (ht : (p.append (T.smulWalk g p)).IsPath) :
    ∃ q : T.graph.Walk x (g • x), q.IsPath ∧ s(x, y) ∉ q.edges ∧
      (∀ t ∈ p.edges, t ∈ q.edges ∨ Sym2.map (T.smulHom g) t ∈ q.edges) ∧
      (∀ t ∈ q.edges, t ∈ p.edges ∨ t ∈ (T.smulWalk g p).edges) := by
  let c := a.concat h
  have he : p = c.append b := by
    rw [hp, show c = a.append h.toWalk from rfl, ← Walk.append_assoc]
    rfl
  let q := b.append (T.smulWalk g c)
  have he' : T.smulWalk g p = (T.smulWalk g c).append (T.smulWalk g b) := by
    rw [he]
    exact Walk.map_append _ _ _
  have hh : (Walk.cons h (q.append (T.smulWalk g b))).IsPath := by
    have hu := ht
    rw [he', hp, ← Walk.append_assoc, Walk.cons_append, Walk.append_assoc b] at hu
    exact hu.of_append_right
  have hm := Walk.isTrail_cons _ _ |>.mp hh.isTrail
  refine ⟨q, (T.isTree.isAcyclic.isPath_iff_isTrail _).mpr hm.1.of_append_left, ?_, ?_, ?_⟩
  · rw [Sym2.eq_swap]
    exact fun hq => hm.2 (by rw [Walk.edges_append]; exact List.mem_append_left _ hq)
  · intro t hq
    rw [he, Walk.edges_append, List.mem_append] at hq
    unfold q
    rw [Walk.edges_append, edges_smulWalk]
    rcases hq with hq | hq
    · exact Or.inr (List.mem_append_right _ (List.mem_map_of_mem hq))
    exact Or.inl (List.mem_append_left _ hq)
  intro t hq
  unfold q at hq
  rw [Walk.edges_append, List.mem_append] at hq
  rcases hq with hq | hq
  · exact Or.inl (by rw [he, Walk.edges_append]; exact List.mem_append_right _ hq)
  exact Or.inr (by rw [he', Walk.edges_append]; exact List.mem_append_left _ hq)

theorem reverse_path_at_edge (a : T.graph.Walk o y) (h : T.graph.Adj y x)
    (b : T.graph.Walk x (g • o))
    (p : T.graph.Walk o (g • o)) (hp : p = a.append (.cons h b))
    (ht : (p.append (T.smulWalk g p)).IsPath)
    (D : SimpleGraph T.V) (hd : ∀ t ∈ p.edges, t ∈ D.edgeSet)
    (hi : ∀ t ∈ (T.smulWalk g⁻¹ p).edges, t ∈ D.edgeSet) :
    (D.deleteEdges {s(y, x)}).Reachable y (g⁻¹ • y) := by
  have hu := (Walk.isTrail_append _ _).mp ht.isTrail
  have ha := (Walk.isTrail_append _ _).mp (show (a.append (.cons h b)).IsTrail from hp ▸ hu.1)
  have hv : s(y, x) ∈ (Walk.cons h b).edges := by simp
  have hl : (D.deleteEdges {s(y, x)}).Reachable o y := by
    apply reachable_delete_edge a
    · intro t ht
      exact hd t (by rw [hp, Walk.edges_append]; exact List.mem_append_left _ ht)
    exact fun he => ha.2.2 he hv
  let q := T.smulWalk g⁻¹ (.cons h b)
  have hr : (D.deleteEdges {s(y, x)}).Reachable (g⁻¹ • y) (g⁻¹ • g • o) := by
    apply reachable_delete_edge q
    · intro t ht
      apply hi
      rw [hp, edges_smulWalk, Walk.edges_append, List.map_append]
      rw [show q = T.smulWalk g⁻¹ (.cons h b) from rfl, edges_smulWalk] at ht
      exact List.mem_append_right _ ht
    unfold q
    rw [edges_smulWalk]
    intro hn
    obtain ⟨t, hm, he⟩ := List.mem_map.mp hn
    have hh : t ∈ p.edges := by rw [hp, Walk.edges_append]; exact List.mem_append_right _ hm
    have hf : Sym2.map (T.smulHom g) (Sym2.map (T.smulHom g⁻¹) t) = t := by
      induction t using Sym2.inductionOn with
      | _ v z =>
        change s(g • g⁻¹ • v, g • g⁻¹ • z) = s(v, z)
        rw [smul_inv_smul, smul_inv_smul]
    rw [he] at hf
    apply hu.2.2 hh
    rw [edges_smulWalk, ← hf]
    apply List.mem_map_of_mem
    rw [hp, Walk.edges_append]
    exact List.mem_append_right _ hv
  rw [inv_smul_smul] at hr
  exact hl.symm.trans hr.symm

end B0192.TreeAction
