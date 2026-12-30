module

public import B0192.Descent.Uniqueness
public import B0192.GraphRing.UniversalProperty

@[expose] public section

namespace B0192

universe u

open MulAction

theorem treeRingExtension : TreeRingExtension.{u} := by
  intro G K _ _ T X i hi S _ f
  constructor
  · rintro ⟨q, hq, -⟩ v
    refine ⟨q.comp (X.vertexMap T i v), fun s => ?_⟩
    rw [RingHom.comp_apply, X.vertexMap_apply, hq]
  · intro h
    choose p hp using h
    exact X.existsUnique_treeRingHom f p hp hi

namespace CrossedProduct

variable {G K : Type u} [Group G] [DivisionRing K] (X : CrossedProduct K G)
  {T : TreeAction G} {N : Subgroup G} {L : Subgroup G}

theorem existsUnique_ringEquiv_of_isLinnell [N.FiniteIndex] (hN : IsLocallyIndicable N)
    {i j : DivRep (X.sub L)} (hi : X.IsLinnell L i) (hj : X.IsLinnell L j) :
    ∃! e : i.D ≃+* j.D, ∀ s, e (i.map s) = j.map s := by
  have hf : Finite (L ⧸ (N ⊓ L).subgroupOf L) := by
    rw [Subgroup.inf_subgroupOf_right]
    infer_instance
  exact virtuallyLocallyIndicableUniqueness G K X L (N ⊓ L) i j inf_le_right
    (isLocallyIndicable_of_le inf_le_left hN) hi hj

theorem exists_treeRingHom_of_isLinnell [N.FiniteIndex] (hN : IsLocallyIndicable N)
    {i j : ∀ v : T.V, DivRep (X.sub (stabilizer G v))}
    (hi : ∀ v, X.IsLinnell _ (i v)) (hj : ∀ v, X.IsLinnell _ (j v)) :
    ∃! q : X.treeRing T i →+* X.treeRing T j,
      ∀ x, q (X.treeRingOf T i x) = X.treeRingOf T j x := by
  apply (treeRingExtension G K T X i (fun v => (hi v).2.1) _ (X.treeRingOf T j)).2
  intro v
  obtain ⟨e, he, -⟩ := X.existsUnique_ringEquiv_of_isLinnell hN (hi v) (hj v)
  refine ⟨(X.vertexMap T j v).comp e.toRingHom, fun s => ?_⟩
  change X.vertexMap T j v (e ((i v).map s)) = _
  rw [he, X.vertexMap_apply]

end CrossedProduct

theorem treeRingUniqueness : TreeRingUniqueness.{u} := by
  intro G K _ _ T N _ X i j hN hi hj
  obtain ⟨q, hq, hu⟩ := X.exists_treeRingHom_of_isLinnell (T := T) (i := i) (j := j) hN hi hj
  obtain ⟨p, hp, -⟩ := X.exists_treeRingHom_of_isLinnell (T := T) (i := j) (j := i) hN hj hi
  have hpq : p.comp q = RingHom.id _ := X.treeRing_ext T i (fun v => (hi v).2.1) fun x => by
    rw [RingHom.comp_apply, hq, hp, RingHom.id_apply]
  have hqp : q.comp p = RingHom.id _ := X.treeRing_ext T j (fun v => (hj v).2.1) fun x => by
    rw [RingHom.comp_apply, hp, hq, RingHom.id_apply]
  refine ⟨RingEquiv.ofRingHom q p hqp hpq, hq, fun e he => ?_⟩
  exact RingEquiv.ext fun x => DFunLike.congr_fun (hu e.toRingHom he) x

end B0192
