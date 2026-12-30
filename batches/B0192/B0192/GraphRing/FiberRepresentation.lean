module

public import B0192.Tree.FiberRepresentation
public import B0192.CrossedProduct.HomogeneousRepresentation
public import B0192.GraphRing.UniversalProperty

@[expose] public section

namespace B0192

universe u

def transportEnd {M N : Type*} [AddCommGroup M] [AddCommGroup N] (k : M ≃+ N) :
    AddMonoid.End N →+* AddMonoid.End M where
  toFun f := k.symm.toAddMonoidHom.comp (f.comp k.toAddMonoidHom)
  map_one' := AddMonoidHom.ext fun x => k.symm_apply_apply x
  map_mul' f g := AddMonoidHom.ext fun x => by
    change k.symm (f (g (k x))) = k.symm (f (k (k.symm (g (k x)))))
    rw [AddEquiv.apply_symm_apply]
  map_zero' := AddMonoidHom.ext fun _ => map_zero k.symm
  map_add' f g := AddMonoidHom.ext fun x => map_add k.symm (f (k x)) (g (k x))

namespace CrossedProduct

open MulAction

variable {K G : Type u} [DivisionRing K] [Group G] (X : CrossedProduct K G)
  {T : TreeAction G} {i : ∀ v : T.V, DivRep (X.sub (stabilizer G v))}
  {W : T.V → Type*} [∀ x, AddCommGroup (W x)]

noncomputable def totalDegree : X.homogeneousUnits ⊤ →* G :=
  (⊤ : Subgroup G).subtype.comp (X.degree ⊤)

theorem exists_treeRingHom_of_fiberAction (hi : ∀ v, (i v).IsEpic)
    (L : T.FiberAction X.totalDegree W)
    (p : ∀ v, (i v).D →+* AddMonoid.End (W v))
    (hp : ∀ (v : T.V) (u : X.homogeneousUnits ⊤) (h : X.totalDegree u • v = v)
      (s : X.sub (stabilizer G v)), s.val = X.homogeneousValue u →
        ∀ m, p v ((i v).map s) m = L.act u h m)
    (o : T.V) (R : ∀ {x y}, T.graph.Adj x y → W x ≃+ W y)
    (hr : ∀ {x y} (h : T.graph.Adj x y), R h.symm = (R h).symm)
    (he : ∀ {x y x' y'} (h : T.graph.Adj x y) (h' : T.graph.Adj x' y')
      (u : X.homogeneousUnits ⊤) (j : X.totalDegree u • x = x')
      (k : X.totalDegree u • y = y') m, R h' (L.act u j m) = L.act u k (R h m)) :
    ∃ (k : ∀ x, W o ≃+ W x) (q : X.treeRing T i →+* AddMonoid.End (W o)),
      k o = AddEquiv.refl (W o) ∧
      (∀ x y (h : T.graph.Adj x y) m, R h (k x m) = k y m) ∧
      (∀ (u : X.homogeneousUnits ⊤) {x y} (h : X.totalDegree u • x = y) m,
        k y (q (X.treeRingOf T i (X.homogeneousValue u)) m) = L.act u h (k x m)) ∧
      ∀ v a m, k v (q (X.vertexMap T i v a) m) = p v a (k v m) := by
  obtain ⟨k, f, ko, hk, hf⟩ := L.exists_representation o R hr he
  let P (v) := (transportEnd (k v)).comp (p v)
  have hh (v : T.V) (u : X.homogeneousUnits ⊤) (h : X.totalDegree u • v = v)
      (s : X.sub (stabilizer G v)) (hs : s.val = X.homogeneousValue u) :
      f u = P v ((i v).map s) := by
    apply AddMonoidHom.ext
    intro m
    change f u m = (k v).symm (p v ((i v).map s) (k v m))
    rw [hp v u h s hs, ← hf u h, AddEquiv.symm_apply_apply]
  let c := (P o).comp ((i o).map.comp (X.restrictCoeff _))
  have hc (u : X.homogeneousUnits ⊤) (a : K) (ha : X.homogeneousValue u = X.coeff a) :
      f u = c a := by
    obtain ⟨b, hb, heq⟩ := X.exists_unit_one
    have hu : X.totalDegree u = 1 := X.degreeFun_eq (a := a * b⁻¹) (by
      rw [ha, heq, ← map_mul, mul_assoc, inv_mul_cancel₀ hb, mul_one])
    exact hh o u (by rw [hu, one_smul]) (X.restrictCoeff _ a) ha.symm
  obtain ⟨φ, hφ, -⟩ := X.exists_ringHom_of_homogeneous f c hc
  have hP (v) (s : X.sub (stabilizer G v)) : P v ((i v).map s) = φ s.val := by
    refine X.eq_on_sub_of_homogeneous ((P v).comp (i v).map) φ ?_ s
    intro u hu a ha
    rw [ha, hφ]
    exact (hh v u hu a ha).symm
  obtain ⟨q, hq, -⟩ := X.existsUnique_treeRingHom φ P hP hi
  refine ⟨k, q, ko, hk, ?_, ?_⟩
  · intro u x y h m
    rw [hq, hφ, hf u h]
  · intro v a m
    have hv : q.comp (X.vertexMap T i v) = P v :=
      (hi v).ringHom_ext fun s => by rw [RingHom.comp_apply, X.vertexMap_apply, hq, hP]
    have ha : q (X.vertexMap T i v a) = P v a := DFunLike.congr_fun hv a
    rw [ha]
    exact (k v).apply_symm_apply _

end CrossedProduct

end B0192
