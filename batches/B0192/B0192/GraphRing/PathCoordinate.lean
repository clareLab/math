module

public import B0192.GraphRing.VertexEntry
public import B0192.GraphRing.PathIndependence

@[expose] public section

noncomputable section

namespace B0192.CrossedProduct.VertexDiagram

open MulAction InvolutiveGraph Finsupp

universe u

variable {K G : Type u} [DivisionRing K] [Group G] {T : TreeAction G}
  {X : CrossedProduct K G} {i : ∀ v : T.V, DivRep (X.sub (stabilizer G v))}
  (P : VertexDiagram T X i) (o : T.V)

abbrev Word := List (T.orbitGraph.Letter (fun a => (P.basis a).B))

variable (l : P.Word)

def coordinate (x : T.V) : P.Space o x →+ X.treeRing T i := by
  classical
  exact if h : T.orbitGraph.IsReduced (fun a => (P.basis a).B) (orbitRep G o) x l then
    (X.vertexMap T i x).toAddMonoidHom.comp (Finsupp.applyAddHom ⟨l, h⟩) else 0

theorem coordinate_apply (x : T.V) (m : P.Space o x) :
    P.coordinate o l x m = X.vertexMap T i x
      (pathCoefficient (Γ := T.orbitGraph) (D := fun v => (i v).D) (E := P.E)
        (f := P.flag) P.basis (orbitRep G o) m l) := by
  classical
  unfold coordinate pathCoefficient
  split
  · rfl
  · exact (map_zero _).symm

theorem coordinate_leftAction (x : T.V) (c : (i x).D) (m) :
    P.coordinate o l x (P.leftAction o x c m) = X.vertexMap T i x c * P.coordinate o l x m := by
  classical
  unfold coordinate
  split
  · exact map_mul (X.vertexMap T i x) c _
  · exact (mul_zero _).symm

theorem coordinate_move {x y : T.V} (h : x = y) (u : X.homogeneousUnits ⊤)
    (hu : X.totalDegree u • x = y) (m) :
    P.coordinate o l y ((X.stabilizerAction (i := i) (W := P.Space o)
      (P.leftAction o)).move h u hu m) =
        X.treeRingOf T i (X.homogeneousValue u) * P.coordinate o l x m := by
  subst y
  have he := P.coordinate_leftAction o l x ((i x).map (X.stabilizerElement T x u hu)) m
  rw [X.vertexMap_apply] at he
  exact he

theorem coordinate_action {x y : T.V} (u : X.homogeneousUnits ⊤)
    (hu : X.totalDegree u • x = y) (m) :
    P.coordinate o l _ ((P.action o).act u hu m) =
      (frame T X i y : X.treeRing T i) * X.treeRingOf T i (X.homogeneousValue u) *
        ↑(frame T X i x)⁻¹ * P.coordinate o l _ m := by
  let v := X.vertexLift T y * u * (X.vertexLift T x)⁻¹
  have h : orbitRep G x = orbitRep G y := by rw [← hu, orbitRep_smul]
  have hv : X.totalDegree v • orbitRep G x = orbitRep G y := by
    unfold v
    rw [map_mul, map_mul, map_inv, mul_smul, ← X.vertexLift_smul T x, inv_smul_smul,
      mul_smul, hu, X.vertexLift_smul]
  have he := P.coordinate_move o l h v hv m
  unfold v at he
  rw [X.homogeneousValue_mul, X.homogeneousValue_mul, map_mul, map_mul] at he
  exact he

namespace Representation

variable {P o} (q : P.Representation o) (w : P.Word)

def component (x : T.V) : P.Fiber o o →+ X.treeRing T i :=
  (AddMonoidHom.mulLeft (↑(frame T X i x)⁻¹ : X.treeRing T i)).comp
    ((P.coordinate o w (orbitRep G x)).comp (q.transport x).toAddMonoidHom)

theorem component_unit {x y : T.V} (u : X.homogeneousUnits ⊤) (hu : X.totalDegree u • x = y)
    (m) : q.component w y (q.map (X.treeRingOf T i (X.homogeneousValue u)) m) =
      X.treeRingOf T i (X.homogeneousValue u) * q.component w x m := by
  change (↑(frame T X i y)⁻¹ : X.treeRing T i) * P.coordinate o w _ (q.transport y _) =
    _ * ((↑(frame T X i x)⁻¹ : X.treeRing T i) * P.coordinate o w _ (q.transport x m))
  rw [q.unit u hu, P.coordinate_action]
  simp [mul_assoc]

theorem component_vertex (x : T.V) (c : (i x).D) (m) :
    q.component w x (q.map (X.vertexMap T i x c) m) = X.vertexMap T i x c * q.component w x m := by
  change (↑(frame T X i x)⁻¹ : X.treeRing T i) * P.coordinate o w _ (q.transport x _) =
    _ * ((↑(frame T X i x)⁻¹ : X.treeRing T i) * P.coordinate o w _ (q.transport x m))
  rw [q.vertex]
  change (↑(frame T X i x)⁻¹ : X.treeRing T i) *
    P.coordinate o w _ (P.leftAction o _ (P.vertex x c) _) = _
  rw [P.coordinate_leftAction, P.vertex_eq]
  simp [mul_assoc]

theorem component_mul {x y : T.V} {a : X.treeRing T i}
    (ha : IsVertexEntry T X i x y a) (m) :
    q.component w x (q.map a m) = a * q.component w y m := by
  by_cases hn : a = 0
  · rw [hn, map_zero, zero_mul]
    exact map_zero _
  obtain ⟨u, c, hu, rfl⟩ := ha.factor P hn
  rw [map_mul, mul_assoc]
  exact (q.component_unit w u hu _).trans (congrArg (_ * ·) (q.component_vertex w y c m))

theorem component_emptyVector (hw : w ≠ []) : q.component w o (P.emptyVector o) = 0 := by
  classical
  change (↑(frame T X i o)⁻¹ : X.treeRing T i) *
    P.coordinate o w _ (q.transport o (P.emptyVector o)) = 0
  rw [q.root, AddEquiv.refl_apply, P.coordinate_apply]
  unfold pathCoefficient
  split
  · next h =>
    have hn : T.orbitGraph.emptyPath (fun a => (P.basis a).B) (orbitRep G o) ≠ ⟨w, h⟩ :=
      fun he => hw (congrArg Subtype.val he.symm)
    rw [emptyVector, Finsupp.single_eq_of_ne (Ne.symm hn), map_zero, mul_zero]
  · rw [map_zero, mul_zero]

end Representation

end B0192.CrossedProduct.VertexDiagram

end
