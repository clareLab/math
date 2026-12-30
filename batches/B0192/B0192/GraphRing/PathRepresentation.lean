module

public import B0192.GraphRing.PathAction

@[expose] public section

noncomputable section

namespace B0192.CrossedProduct.VertexDiagram

open MulAction InvolutiveGraph Finsupp

universe u

variable {K G : Type u} [DivisionRing K] [Group G] {T : TreeAction G}
  {X : CrossedProduct K G} {i : ∀ v : T.V, DivRep (X.sub (stabilizer G v))}
  (P : VertexDiagram T X i) (o : T.V)

theorem shift_symm_translate (a : T.OrientedEdge) :
    (P.action o).IsTranslate T.source (fun b => T.source (T.reverse b))
      (P.shift o) (P.shift o a).symm := by
  have he (b : T.OrientedEdge) (h : T.reverse a = b) (k : T.reverse b = a)
      (m : P.Fiber o (T.source (T.reverse a))) (n : P.Fiber o (T.source b)) (hm : HEq m n) :
      HEq ((P.shift o a).symm m) (P.shift o b n) := by
    exact (P.shift_symm o a b h k n ((P.shift o a).symm m)
      ((heq_of_eq ((P.shift o a).apply_symm_apply m)).trans hm)).symm
  rcases a with ⟨e, _ | _⟩
  · refine ⟨(e, true), 1, ?_, ?_, fun m => ?_⟩
    · simp [TreeAction.source]
    · simp [TreeAction.source]
    rw [TreeAction.FiberAction.one, TreeAction.FiberAction.one]
    exact eq_of_heq (he _ rfl rfl m m HEq.rfl)
  · refine ⟨(e, false), 1, ?_, ?_, fun m => ?_⟩
    · simp [TreeAction.source]
    · simp [TreeAction.source]
    rw [TreeAction.FiberAction.one, TreeAction.FiberAction.one]
    exact eq_of_heq (he _ rfl rfl m m HEq.rfl)

structure Representation where
  transport : ∀ x, P.Fiber o o ≃+ P.Fiber o x
  map : X.treeRing T i →+* AddMonoid.End (P.Fiber o o)
  root : transport o = AddEquiv.refl _
  shift : ∀ a m, P.shift o a (transport (T.source a) m) = transport (T.source (T.reverse a)) m
  unit : ∀ (u : X.homogeneousUnits ⊤) {x y} (h : X.totalDegree u • x = y) m,
    transport y (map (X.treeRingOf T i (X.homogeneousValue u)) m) =
      (P.action o).act u h (transport x m)
  vertex : ∀ v c m, transport v (map (X.vertexMap T i v c) m) =
    P.vertexAction o v c (transport v m)

theorem nonempty_representation (hi : ∀ v, (i v).IsEpic) : Nonempty (P.Representation o) := by
  have ht (x y) (h : T.graph.Adj x y) :
      ∃ (a : T.OrientedEdge) (u : X.homogeneousUnits ⊤),
        X.totalDegree u • T.source a = x ∧ X.totalDegree u • T.source (T.reverse a) = y := by
    obtain ⟨a, g, hg, hk⟩ := T.exists_orientedEdge x y h
    obtain ⟨u, hu⟩ := X.degree_surjective ⊤ ⟨g, Subgroup.mem_top g⟩
    have hh : X.totalDegree u = g := congrArg Subtype.val hu
    exact ⟨a, u, by rw [hh, hg], by rw [hh, hk]⟩
  obtain ⟨R, hR, hr, he⟩ := (P.action o).exists_equivariant_transport T.source
    (fun a => T.source (T.reverse a)) (P.shift o) T.orientedEdge_unique ht
    (P.shift_symm_translate o) (P.shift_action o)
  obtain ⟨k, q, ko, hk, hu, hv⟩ := X.exists_treeRingHom_of_fiberAction hi (P.action o)
    (P.vertexAction o) (P.action_fixed o) o R hr he
  exact ⟨k, q, ko, fun a m => (DFunLike.congr_fun (hR a (T.source_adj a))
    (k _ m)).symm.trans (hk _ _ (T.source_adj a) m), hu, hv⟩

end B0192.CrossedProduct.VertexDiagram

namespace B0192.CrossedProduct

open MulAction

universe u

theorem nontrivial_treeRing_of_isLinnell {K G : Type u} [DivisionRing K] [Group G]
    {T : TreeAction G} {X : CrossedProduct K G} {i : ∀ v : T.V, DivRep (X.sub (stabilizer G v))}
    {N : Subgroup G} [N.FiniteIndex] (hN : IsLocallyIndicable N)
    (hi : ∀ v, X.IsLinnell _ (i v)) : Nontrivial (X.treeRing T i) := by
  obtain ⟨o⟩ := T.isTree.connected.nonempty
  obtain ⟨P⟩ := nonempty_vertexDiagram hN hi
  obtain ⟨q⟩ := P.nonempty_representation o (fun v => (hi v).2.1)
  let p := T.orbitGraph.emptyPath (fun a => (P.basis a).B) (orbitRep G o)
  let m : P.Fiber o o := Finsupp.single p 1
  refine ⟨0, 1, fun h => ?_⟩
  have hh := congrArg q.map h
  rw [map_zero, map_one] at hh
  have hm : (0 : P.Fiber o o) = m := DFunLike.congr_fun hh m
  have hp := congrArg (fun z => z p) hm
  simp [m] at hp

end B0192.CrossedProduct

end
