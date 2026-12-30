module

public import B0192.GraphRing.PathEvaluation

@[expose] public section

noncomputable section

namespace B0192.CrossedProduct.VertexDiagram

open MulAction InvolutiveGraph Finsupp

universe u

variable {K G : Type u} [DivisionRing K] [Group G] {T : TreeAction G}
  {X : CrossedProduct K G} {i : ∀ v : T.V, DivRep (X.sub (stabilizer G v))}
  (P : VertexDiagram T X i) (o : T.V)

theorem evaluate_move {x y : T.V} (h : x = y) (u : X.homogeneousUnits ⊤)
    (hu : X.totalDegree u • x = y) (m) :
    P.evaluate o y ((X.stabilizerAction (i := i) (W := P.Space o)
      (P.leftAction o)).move h u hu m) =
        X.treeRingOf T i (X.homogeneousValue u) * P.evaluate o x m := by
  subst y
  have he := P.evaluate_leftAction o x ((i x).map (X.stabilizerElement T x u hu)) m
  rw [X.vertexMap_apply] at he
  exact he

theorem evaluate_action {x y : T.V} (u : X.homogeneousUnits ⊤)
    (hu : X.totalDegree u • x = y) (m) :
    P.evaluate o _ ((P.action o).act u hu m) =
      (frame T X i y : X.treeRing T i) * X.treeRingOf T i (X.homogeneousValue u) *
        ↑(frame T X i x)⁻¹ * P.evaluate o _ m := by
  let v := X.vertexLift T y * u * (X.vertexLift T x)⁻¹
  have h : orbitRep G x = orbitRep G y := by rw [← hu, orbitRep_smul]
  have hv : X.totalDegree v • orbitRep G x = orbitRep G y := by
    unfold v
    rw [map_mul, map_mul, map_inv, mul_smul, ← X.vertexLift_smul T x, inv_smul_smul,
      mul_smul, hu, X.vertexLift_smul]
  have he := P.evaluate_move o h v hv m
  unfold v at he
  rw [X.homogeneousValue_mul, X.homogeneousValue_mul, map_mul, map_mul] at he
  exact he

namespace Representation

variable {P o} (q : P.Representation o)

def value (x : T.V) : P.Fiber o o →+ X.treeRing T i :=
  (AddMonoidHom.mulLeft (↑(frame T X i x)⁻¹ : X.treeRing T i)).comp
    ((P.evaluate o (orbitRep G x)).comp (q.transport x).toAddMonoidHom)

theorem value_unit {x y : T.V} (u : X.homogeneousUnits ⊤) (hu : X.totalDegree u • x = y)
    (m) : q.value y (q.map (X.treeRingOf T i (X.homogeneousValue u)) m) =
      X.treeRingOf T i (X.homogeneousValue u) * q.value x m := by
  change (↑(frame T X i y)⁻¹ : X.treeRing T i) * P.evaluate o _ (q.transport y _) =
    _ * ((↑(frame T X i x)⁻¹ : X.treeRing T i) * P.evaluate o _ (q.transport x m))
  rw [q.unit u hu, P.evaluate_action]
  simp [mul_assoc]

theorem value_vertex (x : T.V) (c : (i x).D) (m) :
    q.value x (q.map (X.vertexMap T i x c) m) = X.vertexMap T i x c * q.value x m := by
  change (↑(frame T X i x)⁻¹ : X.treeRing T i) * P.evaluate o _ (q.transport x _) =
    _ * ((↑(frame T X i x)⁻¹ : X.treeRing T i) * P.evaluate o _ (q.transport x m))
  rw [q.vertex]
  change (↑(frame T X i x)⁻¹ : X.treeRing T i) *
    P.evaluate o _ (P.leftAction o _ (P.vertex x c) _) = _
  rw [P.evaluate_leftAction, P.vertex_eq]
  simp [mul_assoc]

theorem value_shift (a : T.OrientedEdge) (m) :
    q.value (T.source (T.reverse a)) m = q.value (T.source a) m := by
  change (↑(frame T X i (T.source (T.reverse a)))⁻¹ : X.treeRing T i) *
    P.evaluate o _ (q.transport (T.source (T.reverse a)) m) =
      (↑(frame T X i (T.source a))⁻¹ : X.treeRing T i) *
        P.evaluate o _ (q.transport (T.source a) m)
  rw [← q.shift, P.evaluate_shift]
  simp [letterValue, mul_assoc]

theorem value_eq (x y : T.V) : q.value x = q.value y := by
  obtain ⟨p⟩ := T.isTree.connected.preconnected x y
  induction p with
  | nil => rfl
  | @cons x y z h p ih =>
    refine Eq.trans ?_ ih
    obtain ⟨a, g, hg, hk⟩ := T.exists_orientedEdge x y h
    obtain ⟨u, hu⟩ := X.degree_surjective ⊤ ⟨g, Subgroup.mem_top g⟩
    have hh : X.totalDegree u = g := congrArg Subtype.val hu
    rw [← hh] at hg hk
    apply AddMonoidHom.ext
    intro m
    let n := q.map (X.treeRingOf T i (X.homogeneousValue u⁻¹)) m
    have hn : q.map (X.treeRingOf T i (X.homogeneousValue u)) n = m := by
      change (q.map (X.treeRingOf T i (X.homogeneousValue u)) *
        q.map (X.treeRingOf T i (X.homogeneousValue u⁻¹))) m = m
      rw [← map_mul, ← map_mul, ← X.homogeneousValue_mul, mul_inv_cancel,
        X.homogeneousValue_one, map_one, map_one]
      rfl
    rw [← hn, q.value_unit u hg, q.value_unit u hk, q.value_shift]

end Representation

end B0192.CrossedProduct.VertexDiagram

end
