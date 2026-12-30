module

public import B0192.GraphRing.LocallyElliptic

@[expose] public section

namespace B0192

universe u

theorem DivRep.IsUniversal.comp_equiv {R S : Type u} [Ring R] [Ring S] {U : DivRep S}
    (hu : U.IsUniversal) (e : R ≃+* S) : (U.comp e.toRingHom).IsUniversal := by
  refine ⟨hu.1.comp e.injective, ?_, fun D m n A => ?_⟩
  · change Subfield.closure (Set.range (U.map.comp e.toRingHom)) = ⊤
    rw [RingHom.coe_comp, (show Function.Surjective e.toRingHom from e.surjective).range_comp]
    exact hu.2.1
  have he : (A.map e.toRingHom).map (D.comp e.symm.toRingHom).map = A.map D.map := by
    ext a b
    exact congrArg D.map (e.symm_apply_apply _)
  rw [← he]
  exact hu.2.2 (D.comp e.symm.toRingHom) m n (A.map e.toRingHom)

namespace CrossedProduct

open MulAction

variable {G K : Type u} [Group G] [DivisionRing K] (X : CrossedProduct K G)
  {T S : TreeAction G} {N : Subgroup G} [N.FiniteIndex] (hN : IsLocallyIndicable N)
  {i : ∀ v : T.V, DivRep (X.sub (stabilizer G v))}
  {j : ∀ w : S.V, DivRep (X.sub (stabilizer G w))}
  (hi : ∀ v, X.IsLinnell _ (i v)) (hj : ∀ w, X.IsLinnell _ (j w))

include hN hi hj

theorem exists_treeRingHom_of_domination
    (h : ∀ v : T.V, ∃ w : S.V, stabilizer G v ≤ stabilizer G w) :
    ∃! q : X.treeRing T i →+* X.treeRing S j,
      ∀ x, q (X.treeRingOf T i x) = X.treeRingOf S j x := by
  apply (treeRingExtension G K T X i (fun v => (hi v).2.1) _ (X.treeRingOf S j)).2
  intro v
  obtain ⟨w, hw⟩ := h v
  obtain ⟨e, he, -⟩ := X.existsUnique_ringEquiv_of_isLinnell hN (hi v)
    (X.isLinnell_coefficientRep hw (hj w))
  let p := (X.coefficientField (j w) (stabilizer G v)).subtype
  refine ⟨(X.vertexMap S j w).comp (p.comp e.toRingHom), fun s => ?_⟩
  change X.vertexMap S j w (p (e ((i v).map s))) = _
  rw [he]
  exact X.vertexMap_apply S j w (Subring.inclusion (X.sub_mono hw) s)

theorem exists_treeRingEquiv_of_domination
    (h : ∀ v : T.V, ∃ w : S.V, stabilizer G v ≤ stabilizer G w)
    (h' : ∀ w : S.V, ∃ v : T.V, stabilizer G w ≤ stabilizer G v) :
    ∃! e : X.treeRing T i ≃+* X.treeRing S j,
      ∀ x, e (X.treeRingOf T i x) = X.treeRingOf S j x := by
  obtain ⟨q, hq, hu⟩ := X.exists_treeRingHom_of_domination hN hi hj h
  obtain ⟨p, hp, -⟩ := X.exists_treeRingHom_of_domination hN hj hi h'
  have hpq : p.comp q = RingHom.id _ := X.treeRing_ext T i (fun v => (hi v).2.1) fun x => by
    rw [RingHom.comp_apply, hq, hp, RingHom.id_apply]
  have hqp : q.comp p = RingHom.id _ := X.treeRing_ext S j (fun w => (hj w).2.1) fun x => by
    rw [RingHom.comp_apply, hp, hq, RingHom.id_apply]
  exact ⟨RingEquiv.ofRingHom q p hqp hpq, hq, fun e he =>
    RingEquiv.ext fun x => DFunLike.congr_fun (hu e.toRingHom he) x⟩

theorem exists_universal_of_domination
    (h : ∀ v : T.V, ∃ w : S.V, stabilizer G v ≤ stabilizer G w)
    (h' : ∀ w : S.V, ∃ v : T.V, stabilizer G w ≤ stabilizer G v)
    (hs : IsSylvesterDomain (X.treeRing S j))
    (hu : ∃ U : DivRep (X.treeRing S j), U.IsUniversal ∧ X.IsLinnell ⊤ (X.treeRep S j U)) :
    IsSylvesterDomain (X.treeRing T i) ∧
      ∃ V : DivRep (X.treeRing T i), V.IsUniversal ∧ X.IsLinnell ⊤ (X.treeRep T i V) := by
  obtain ⟨e, he, -⟩ := X.exists_treeRingEquiv_of_domination hN hi hj h h'
  obtain ⟨U, hU, hl⟩ := hu
  refine ⟨isSylvesterDomain_of_equiv e hs, _, hU.comp_equiv e,
    X.isLinnell_of_ringEquiv hl (RingEquiv.refl U.D) ?_⟩
  exact fun s => congrArg U.map (he s).symm

end CrossedProduct

end B0192
