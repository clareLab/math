module

public import B0192.GraphRing.ColumnElimination
public import B0192.GraphRing.PathNullity

@[expose] public section

namespace B0192.CrossedProduct

open MulAction Matrix VertexDiagram

universe u

variable {K G : Type u} [DivisionRing K] [Group G] {T : TreeAction G}
  {X : CrossedProduct K G} {i : ∀ v : T.V, DivRep (X.sub (stabilizer G v))}

theorem IsIncidenceEntry.isVertexEntry {x y : T.V} {s : X.subgroupRing ⊤}
    (h : X.IsIncidenceEntry ⊤ x y s) :
    IsVertexEntry T X i x y (X.subgroupRingMap T i ⊤ s) := by
  induction h with
  | zero => rw [map_zero]; exact .zero
  | add _ _ h k => rw [map_add]; exact h.add k
  | unit u _ hu a ha =>
    change IsVertexEntry T X i x y (X.treeRingOf T i a.val)
    rw [ha]
    exact IsVertexEntry.unit u hu

theorem exists_column_unit {μ : Type} {x : μ → T.V} {y z : T.V}
    (h : y = z ∨ T.graph.Adj y z) (v : μ → X.subgroupRing ⊤)
    (hv : ∀ s, X.IsSupportedOnEdge ⊤ (x s) y z (v s)) :
    ∃ u : (X.treeRing T i)ˣ, IsIncidenceColumn T X i x
      (fun s => X.subgroupRingMap T i ⊤ (v s) * u) := by
  choose p r hp hr he using hv
  rcases h with rfl | h
  · refine ⟨1, Or.inl ⟨y, fun s => ?_⟩⟩
    change IsVertexEntry T X i _ _ (_ * ((1 : (X.treeRing T i)ˣ) : X.treeRing T i))
    rw [Units.val_one, mul_one, ← he s, map_add]
    exact (hp s).isVertexEntry.add (hr s).isVertexEntry
  obtain ⟨a, g, hg, hk⟩ := T.exists_orientedEdge y z h
  let u := Units.map (X.treeRingOf T i).toMonoidHom (X.unit g)
  let f (s) := X.subgroupRingMap T i ⊤ s * (u : X.treeRing T i)
  have hl (b c : T.V) (h : g • b = c) : IsVertexEntry T X i c b (u : X.treeRing T i) := by
    apply IsVertexEntry.unit (X.lift ⊤ ⟨g, Subgroup.mem_top _⟩)
    change (X.degree ⊤ (X.lift ⊤ _) : G) • b = c
    rw [X.degree_lift]
    exact h
  have hf (s) : f (v s) = f (p s) + f (r s) := by
    unfold f
    rw [← he s, map_add, add_mul]
  have h₁ (s) : IsVertexEntry T X i (x s) (T.source a) (f (p s)) :=
    (hp s).isVertexEntry.mul (hl _ _ hg)
  have h₂ (s) : IsVertexEntry T X i (x s) (T.source (T.reverse a)) (f (r s)) :=
    (hr s).isVertexEntry.mul (hl _ _ hk)
  refine ⟨u, Or.inr ?_⟩
  rcases a with ⟨e, _ | _⟩
  · exact ⟨e, _, _, h₁, h₂, hf⟩
  · exact ⟨e, _, _, h₂, h₁, fun s => (hf s).trans (add_comm _ _)⟩

theorem isSylvesterDomain_treeRing_of_finiteQuotient {N : Subgroup G} [N.FiniteIndex]
    (hN : IsLocallyIndicable N) (hi : ∀ v, X.IsLinnell _ (i v)) (ht : T.HasFiniteQuotient) :
    IsSylvesterDomain (X.treeRing T i) := by
  have : Finite T.EdgeOrbit := T.finite_edgeOrbit ht
  have : Nontrivial (X.treeRing T i) := nontrivial_treeRing_of_isLinnell hN hi
  obtain ⟨P⟩ := nonempty_vertexDiagram hN hi
  have he (v) := (hi v).2.1
  apply (isSylvesterDomain_treeRing_iff he).mpr
  intro μ κ _ _ _ _ x y z hy A ha
  choose u hu using fun j => exists_column_unit (i := i) (hy j)
    (fun s => A s j) (fun s => ha s j)
  let U := Matrix.diagonal fun j => (u j : X.treeRing T i)
  let V := Matrix.diagonal fun j => (↑(u j)⁻¹ : X.treeRing T i)
  have hv : U * V = 1 := by
    ext a b
    unfold V
    rw [Matrix.mul_diagonal]
    by_cases h : a = b <;> simp [U, Matrix.one_apply, h]
  let B := A.map (X.subgroupRingMap T i ⊤)
  have h : SatisfiesNullity (B * U) := by
    apply P.satisfiesNullity_incidenceColumns (x := x) he
    intro j
    simp only [U, B, Matrix.mul_diagonal, Matrix.map_apply]
    exact hu j
  exact h.of_equivalent 1 V 1 U (one_mul _) hv
    (by rw [Matrix.one_mul, Matrix.mul_assoc, hv, Matrix.mul_one]) rfl rfl

end B0192.CrossedProduct
