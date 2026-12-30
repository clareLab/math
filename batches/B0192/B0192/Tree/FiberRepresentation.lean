module

public import B0192.Tree.EquivariantTransport

@[expose] public section

namespace B0192.TreeAction.FiberAction

universe u

variable {G : Type u} [Group G] {T : TreeAction G} {U : Type*} [Group U]
  {d : U →* G} {W : T.V → Type*} [∀ x, AddCommGroup (W x)]

theorem exists_representation (L : FiberAction T d W) (o : T.V)
    (R : ∀ {x y}, T.graph.Adj x y → W x ≃+ W y)
    (hr : ∀ {x y} (h : T.graph.Adj x y), R h.symm = (R h).symm)
    (he : ∀ {x y x' y'} (h : T.graph.Adj x y) (h' : T.graph.Adj x' y')
      (u : U) (j : d u • x = x') (k : d u • y = y') m,
      R h' (L.act u j m) = L.act u k (R h m)) :
    ∃ (k : ∀ x, W o ≃+ W x) (f : U →* AddMonoid.End (W o)),
      k o = AddEquiv.refl (W o) ∧
      (∀ x y (h : T.graph.Adj x y) m, R h (k x m) = k y m) ∧
      ∀ (u : U) {x y} (h : d u • x = y) m, k y (f u m) = L.act u h (k x m) := by
  obtain ⟨k, ko, hk⟩ := exists_treeTransport R T.isTree o hr
  have ht (x y) (h : T.graph.Adj x y) (m) : R h (k x m) = k y m :=
    DFunLike.congr_fun (hk x y h) m
  let F (u : U) : AddMonoid.End (W o) :=
    ((k o).trans ((L.act u (x := o) rfl).trans (k (d u • o)).symm)).toAddMonoidHom
  have hf (u : U) (x : T.V) (m) :
      k (d u • x) (F u m) = L.act u rfl (k x m) := by
    obtain ⟨p⟩ := T.isTree.connected.preconnected x o
    have hh (a b : T.V) (p : T.graph.Walk a b)
        (hb : k (d u • b) (F u m) = L.act u rfl (k b m)) :
        k (d u • a) (F u m) = L.act u rfl (k a m) := by
      induction p with
      | nil => exact hb
      | cons h p ih =>
        rw [← ht _ _ (T.map_adj (d u) h.symm), ih hb, he h.symm _ u rfl rfl, ht _ _ h.symm]
    apply hh x o p
    change k _ ((k (d u • o)).symm (L.act u rfl (k o m))) = _
    rw [AddEquiv.apply_symm_apply]
  have ha (u : U) {x y} (h : d u • x = y) (m) : k y (F u m) = L.act u h (k x m) := by
    subst y
    exact hf u x m
  have h1 : F 1 = 1 := by
    apply AddMonoidHom.ext
    intro m
    apply (k o).injective
    exact (ha 1 (x := o) (y := o) (by simp) m).trans (L.one _ _ _)
  have hm (v u : U) : F (v * u) = F v * F u := by
    apply AddMonoidHom.ext
    intro m
    apply (k (d v • d u • o)).injective
    change k _ (F (v * u) m) = k _ (F v (F u m))
    rw [ha (v * u) (x := o) (by rw [map_mul, mul_smul]), hf v, hf u]
    exact L.mul u v rfl rfl _ _
  exact ⟨k, ⟨⟨F, h1⟩, hm⟩, ko, ht, ha⟩

end B0192.TreeAction.FiberAction
