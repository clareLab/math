module

public import B0192.GraphRing.EdgeDivisionRing
public import B0192.GraphRing.PathProduct

@[expose] public section

noncomputable section

namespace B0192.CrossedProduct.VertexDiagram

open MulAction InvolutiveGraph Finsupp

universe u

variable {K G : Type u} [DivisionRing K] [Group G] {T : TreeAction G}
  {X : CrossedProduct K G} {i : ∀ v : T.V, DivRep (X.sub (stabilizer G v))}
  (P : VertexDiagram T X i) (o : T.V)

def basis (a : T.orbitGraph.A) : LeftBasis (P.flag a) :=
  (nonempty_leftBasis (P.flag a)).some

abbrev Space (x : T.V) := PathSpace (Γ := T.orbitGraph) (D := fun v => (i v).D)
  (E := P.E) (f := P.flag) P.basis (orbitRep G o) x

abbrev Fiber (x : T.V) := P.Space o (orbitRep G x)

def shift (a : T.OrientedEdge) :
    P.Fiber o (T.source a) ≃+ P.Fiber o (T.source (T.reverse a)) :=
  pathShift (Γ := T.orbitGraph) (D := fun v => (i v).D) (E := P.E) (f := P.flag)
    P.basis (orbitRep G o) (a := a) rfl (RingEquiv.refl _)

theorem shift_symm (a b : T.OrientedEdge) (h : T.reverse a = b) (k : T.reverse b = a)
    (m : P.Fiber o (T.source b)) (n : P.Fiber o (T.source a))
    (hm : HEq (P.shift o a n) m) : HEq (P.shift o b m) n := by
  subst b
  have he := pathShift_symm (Γ := T.orbitGraph) (D := fun v => (i v).D)
    (E := P.E) (f := P.flag) P.basis (orbitRep G o) (a := a) rfl k (RingEquiv.refl _)
  have hn := (P.shift o a).symm_apply_apply n
  have hm' := eq_of_heq hm
  rw [← hm']
  rcases a with ⟨e, _ | _⟩ <;> unfold shift at * <;> rw [he] at hn <;> exact heq_of_eq hn

def leftAction (x : T.V) : (i x).D →+* AddMonoid.End (P.Space o x) where
  toFun c := Finsupp.mapRange.addMonoidHom (AddMonoidHom.mulLeft c)
  map_one' := AddMonoidHom.ext fun _ => Finsupp.ext fun _ => one_mul _
  map_zero' := AddMonoidHom.ext fun _ => Finsupp.ext fun _ => zero_mul _
  map_mul' _ _ := AddMonoidHom.ext fun _ => Finsupp.ext fun _ => mul_assoc _ _ _
  map_add' _ _ := AddMonoidHom.ext fun _ => Finsupp.ext fun _ => add_mul _ _ _

def action : T.FiberAction X.totalDegree (P.Fiber o) :=
  X.vertexAction (i := i) (W := P.Space o) (P.leftAction o)

def vertexAction (x : T.V) : (i x).D →+* AddMonoid.End (P.Fiber o x) :=
  (P.leftAction o (orbitRep G x)).comp (P.vertex x).toRingHom

theorem action_fixed (x : T.V) (u : X.homogeneousUnits ⊤) (h : X.totalDegree u • x = x)
    (s : X.sub (stabilizer G x)) (hs : s.val = X.homogeneousValue u) (m) :
    P.vertexAction o x ((i x).map s) m = (P.action o).act u h m := by
  change P.leftAction o _ (P.vertex x ((i x).map s)) m = _
  rw [P.vertex_map]
  exact (X.vertexAction_fixed (i := i) (W := P.Space o) (P.leftAction o) x u h s hs m).symm

theorem shift_inclusion (a : T.OrientedEdge) (c : (P.edge a.1).D) (m) :
    P.shift o a (P.vertexAction o (T.source a) (P.inclusion a c) m) =
      P.vertexAction o (T.source (T.reverse a)) (P.inclusion (T.reverse a) c) (P.shift o a m) :=
  pathShift_smul (Γ := T.orbitGraph) (D := fun v => (i v).D) (E := P.E)
    (f := P.flag) P.basis (orbitRep G o) (a := a) rfl (RingEquiv.refl _) c m

theorem shift_action (a : T.OrientedEdge) (u : X.homogeneousUnits ⊤)
    (h : X.totalDegree u • T.source a = T.source a)
    (k : X.totalDegree u • T.source (T.reverse a) = T.source (T.reverse a)) (m) :
    P.shift o a ((P.action o).act u h m) = (P.action o).act u k (P.shift o a m) := by
  have hm : X.homogeneousValue u ∈ X.sub (T.edgeGroup a.1) := by
    rw [X.homogeneousValue_eq]
    exact mul_mem (X.coeff_mem_sub _ _) (X.unit_mem_sub (T.mem_edgeGroup a _ h k))
  let s : X.sub (T.edgeGroup a.1) := ⟨_, hm⟩
  have he (b : T.OrientedEdge) (hb : X.totalDegree u • T.source b = T.source b)
      (z : X.sub (T.edgeGroup b.1)) (hz : z.val = X.homogeneousValue u) (w) :
      P.vertexAction o (T.source b) (P.inclusion b ((P.edge b.1).map z)) w =
        (P.action o).act u hb w := by
    rw [P.inclusion_map]
    exact P.action_fixed o _ _ hb _ hz w
  exact (congrArg (P.shift o a) (he a h s rfl m).symm).trans
    ((P.shift_inclusion o a ((P.edge a.1).map s) m).trans (he (T.reverse a) k s rfl _))

end B0192.CrossedProduct.VertexDiagram

end
