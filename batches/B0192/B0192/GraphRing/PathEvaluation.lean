module

public import B0192.GraphRing.PathRepresentation

@[expose] public section

noncomputable section

namespace B0192.CrossedProduct.VertexDiagram

open MulAction InvolutiveGraph Finsupp

universe u

variable {K G : Type u} [DivisionRing K] [Group G] {T : TreeAction G}
  {X : CrossedProduct K G} {i : ∀ v : T.V, DivRep (X.sub (stabilizer G v))}
  (P : VertexDiagram T X i) (o : T.V)

def frame (T : TreeAction G) (X : CrossedProduct K G)
    (i : ∀ v : T.V, DivRep (X.sub (stabilizer G v))) (x : T.V) : (X.treeRing T i)ˣ :=
  Units.map (X.treeRingOf T i).toMonoidHom (X.unit (transporter G x)⁻¹)

theorem vertex_conj {x y : T.V} {g : G} (h : g • x = y)
    (e : (i x).D ≃+* (i y).D)
    (he : ∀ s, e ((i x).map s) = (i y).map (X.stabilizerConjugation T h s))
    (c : (i x).D) :
    X.vertexMap T i y (e c) = X.treeRingOf T i (X.unit g) * X.vertexMap T i x c *
      X.treeRingOf T i ((X.unit g)⁻¹ : X.Rˣ) := by
  subst y
  have hh (s : X.sub (stabilizer G x)) (t : X.sub (stabilizer G (g • x)))
      (ht : t.val = X.unit g * s * (X.unit g)⁻¹) : e ((i x).map s) = (i _).map t :=
    (he s).trans (congrArg (i _).map (Subtype.ext ht.symm))
  exact (RingQuot.mkRingHom_rel (TreeRel.conj g x e hh c)).symm.trans (by
    simp only [map_mul]
    rfl)

theorem vertex_eq (x : T.V) (c : (i x).D) :
    X.vertexMap T i (orbitRep G x) (P.vertex x c) =
      (frame T X i x : X.treeRing T i) * X.vertexMap T i x c * ↑(frame T X i x)⁻¹ :=
  vertex_conj (inv_transporter_smul T x) _ (P.vertex_map x) c

def letterValue (T : TreeAction G) (X : CrossedProduct K G)
    (i : ∀ v : T.V, DivRep (X.sub (stabilizer G v))) (a : T.orbitGraph.A) :
    X.treeRing T i :=
  (frame T X i (T.source (T.reverse a)) : X.treeRing T i) * ↑(frame T X i (T.source a))⁻¹

theorem letterValue_mul (a : T.OrientedEdge) :
    letterValue T X i a * letterValue T X i (T.reverse a) = 1 := by
  unfold letterValue
  rw [T.reverse_reverse]
  simp [mul_assoc]

theorem letterValue_flag (a : T.OrientedEdge) (c : (P.edge a.1).D) :
    letterValue T X i a * X.vertexMap T i (T.orbitGraph.src a) (P.flag a c) =
      X.vertexMap T i (T.orbitGraph.src (T.reverse a)) (P.flag (T.reverse a) c) *
        letterValue T X i a := by
  change letterValue T X i a * X.vertexMap T i (orbitRep G (T.source a))
    (P.vertex _ (P.inclusion a c)) = X.vertexMap T i (orbitRep G (T.source (T.reverse a)))
      (P.vertex _ (P.inclusion (T.reverse a) c)) * letterValue T X i a
  rw [P.vertex_eq, P.vertex_eq, P.vertexMap_inclusion a c]
  simp [letterValue, mul_assoc]

def evaluate (x : T.V) : P.Space o x →+ X.treeRing T i :=
  AddMonoidHom.mk' (pathSum (Γ := T.orbitGraph) (D := fun v => (i v).D) (E := P.E)
    (f := P.flag) P.basis (X.vertexMap T i) (letterValue T X i))
    (pathSum_add (Γ := T.orbitGraph) (D := fun v => (i v).D) (E := P.E)
      (f := P.flag) P.basis (X.vertexMap T i) (letterValue T X i))

theorem evaluate_shift (a : T.OrientedEdge) (m) :
    P.evaluate o _ (P.shift o a m) = letterValue T X i a * P.evaluate o _ m :=
  pathSum_shift (Γ := T.orbitGraph) (D := fun v => (i v).D) (E := P.E)
    (f := P.flag) P.basis (X.vertexMap T i) (letterValue T X i) (a := a)
    rfl (RingEquiv.refl _) (letterValue_mul a) (P.letterValue_flag a) m

theorem evaluate_leftAction (x : T.V) (c : (i x).D) (m) :
    P.evaluate o x (P.leftAction o x c m) = X.vertexMap T i x c * P.evaluate o x m :=
  pathSum_mapRange (Γ := T.orbitGraph) (D := fun v => (i v).D) (E := P.E)
    (f := P.flag) P.basis (X.vertexMap T i) (letterValue T X i) c m

end B0192.CrossedProduct.VertexDiagram

end
