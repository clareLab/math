module

public import B0192.GraphRing.PathCoordinate

@[expose] public section

noncomputable section

namespace B0192.CrossedProduct.VertexDiagram

open MulAction InvolutiveGraph Finsupp

universe u

variable {K G : Type u} [DivisionRing K] [Group G] {T : TreeAction G}
  {X : CrossedProduct K G} {i : ∀ v : T.V, DivRep (X.sub (stabilizer G v))}
  {P : VertexDiagram T X i} {o : T.V}

namespace Representation

variable (q : P.Representation o)


theorem component_flag (a : T.OrientedEdge) (w : P.Word) (m) (c : (P.edge a.1).D)
    (h : pathCoefficient (Γ := T.orbitGraph) (D := fun v => (i v).D) (E := P.E)
      (f := P.flag) P.basis (orbitRep G o) (q.transport (T.source a) m) w = P.flag a c) :
    q.component w (T.source a) m * frame T X i (T.source a) =
      X.vertexMap T i (T.source (T.reverse a)) (P.inclusion (T.reverse a) c) := by
  change (↑(frame T X i (T.source a))⁻¹ : X.treeRing T i) *
    P.coordinate o w _ (q.transport (T.source a) m) * _ = _
  rw [P.coordinate_apply, h, ← P.vertexMap_inclusion a]
  change (↑(frame T X i (T.source a))⁻¹ : X.treeRing T i) *
    X.vertexMap T i _ (P.vertex _ (P.inclusion a c)) * _ = _
  rw [P.vertex_eq]
  simp [mul_assoc]

theorem exists_incoming_coefficient [Finite T.EdgeOrbit] {κ : Type} [Fintype κ]
    (e : κ → T.EdgeOrbit) (m : κ → P.Fiber o o) (hm : ∃ j, m j ≠ 0) :
    ∃ (w : P.Word) (a : T.OrientedEdge) (b : κ → X.treeRing T i), w ≠ [] ∧
      (∃ j, IsUnit (b j)) ∧ (∀ j, b j ≠ 0 → e j = a.1) ∧
      (∀ j, IsVertexEntry T X i (T.source (T.reverse a)) (T.source (T.reverse a)) (b j)) ∧
      ∀ (d : T.OrientedEdge) (j : κ), e j = d.1 →
        (d = a → q.component w (T.source d) (m j) * frame T X i (T.source a) = b j) ∧
        (d ≠ a → q.component w (T.source d) (m j) = 0) := by
  classical
  let : Fintype T.orbitGraph.A := Fintype.ofFinite _
  let J (a : T.orbitGraph.A) := {j // e j = a.1}
  let Y (a : T.orbitGraph.A) (j : J a) := q.transport (T.source a) (m j)
  have hn : ∃ a j, Y a j ≠ 0 := by
    obtain ⟨j, hj⟩ := hm
    exact ⟨(e j, false), ⟨j, rfl⟩, fun h => hj ((map_eq_zero_iff _ (q.transport _).injective).mp h)⟩
  obtain ⟨a, p, c, hp, hc, he, hz⟩ := exists_incoming_edge (Γ := T.orbitGraph)
    (D := fun v => (i v).D) (E := P.E) (f := P.flag) P.basis (orbitRep G o)
    (κ := J) (fun _ => RingEquiv.refl _) Y (fun a j => ⟨j, q.shift a _⟩) hn
  let f := (X.vertexMap T i (T.source (T.reverse a))).comp (P.inclusion (T.reverse a))
  let b (j : κ) := if h : e j = a.1 then f (c ⟨j, h⟩) else 0
  refine ⟨p.val, a, b, hp, ?_, ?_, ?_, ?_⟩
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp hc
    refine ⟨j.val, ?_⟩
    unfold b
    rw [dite_eq_left j.2]
    exact (isUnit_iff_ne_zero.mpr hj).map f
  · intro j hj
    by_contra hn
    exact hj (dite_eq_right hn)
  · intro j
    unfold b
    split
    · exact IsVertexEntry.vertex P _ _
    · exact IsVertexEntry.zero
  intro d j hj
  constructor
  · intro hd
    subst d
    unfold b
    rw [dite_eq_left hj]
    apply q.component_flag a p.val _ (c ⟨j, hj⟩)
    rw [pathCoefficient, dite_eq_left p.2]
    exact he ⟨j, hj⟩
  · intro hd
    change (↑(frame T X i (T.source d))⁻¹ : X.treeRing T i) *
      P.coordinate o p.val _ (q.transport (T.source d) (m j)) = 0
    rw [P.coordinate_apply]
    unfold pathCoefficient
    split
    · next h =>
      have hh : q.transport (T.source d) (m j) ⟨p.val, h⟩ = 0 :=
        hz d hd ⟨j, hj⟩ ⟨_, h⟩ rfl
      rw [hh, map_zero, mul_zero]
    · rw [map_zero, mul_zero]

end Representation

end B0192.CrossedProduct.VertexDiagram

end
