module

public import B0192.GraphRing.Representation
public import B0192.Descent.Section

@[expose] public section

namespace B0192

universe u

theorem DivRep.isUniversal_of_bijective {R : Type u} [Ring R] (i : DivRep R)
    (hi : Function.Bijective i.map) : i.IsUniversal := by
  refine ⟨hi.1, ?_, fun j m n A => ?_⟩
  · apply eq_top_iff.2
    exact fun x _ => Subfield.subset_closure (hi.2 x)
  let e := RingEquiv.ofBijective i.map hi
  let f := j.map.comp e.symm.toRingHom
  have he : A.map j.map = (A.map i.map).map f := by
    ext a b
    exact congrArg j.map (e.symm_apply_apply (A a b)).symm
  rw [he, rightRank_eq_columnRank, rightRank_eq_columnRank, columnRank_map]

namespace CrossedProduct

open MulAction

variable {G K : Type u} [Group G] [DivisionRing K] (X : CrossedProduct K G)
  {T : TreeAction G} {N : Subgroup G} {i : ∀ v : T.V, DivRep (X.sub (stabilizer G v))}

theorem exists_equiv_of_stabilizer_eq_top [N.FiniteIndex] (hN : IsLocallyIndicable N)
    (hi : ∀ v, X.IsLinnell _ (i v)) {v : T.V} (hv : stabilizer G v = ⊤)
    {j : DivRep (X.sub ⊤)} (hj : X.IsLinnell ⊤ j) :
    ∃ e : X.treeRing T i ≃+* j.D, ∀ x, e (X.treeRingOf T i x) = j.map (X.topInclusion x) := by
  obtain ⟨q, hq, -⟩ := X.existsUnique_treeRingHom_of_isLinnell (T := T) (i := i) hN hi hj
  have h : ∃ p : j.D →+* X.treeRing T i, ∀ x, p (j.map x) = X.treeRingOf T i x := by
    have hh : ∀ (L : Subgroup G), L = ⊤ → ∀ k : DivRep (X.sub L), X.IsLinnell L k →
        ∀ f : k.D →+* X.treeRing T i, (∀ s, f (k.map s) = X.treeRingOf T i s) →
        ∃ p : j.D →+* X.treeRing T i, ∀ x, p (j.map x) = X.treeRingOf T i x := by
      rintro _ rfl k hk f hf
      obtain ⟨φ, hφ, -⟩ := X.existsUnique_ringEquiv_of_isLinnell hN hj hk
      refine ⟨f.comp φ.toRingHom, fun x => ?_⟩
      change f (φ (j.map x)) = _
      rw [hφ, hf]
    exact hh _ hv (i v) (hi v) (X.vertexMap T i v) (X.vertexMap_apply T i v)
  obtain ⟨p, hp⟩ := h
  have hpq : p.comp q = RingHom.id _ := X.treeRing_ext T i (fun w => (hi w).2.1) fun x => by
    rw [RingHom.comp_apply, hq, hp]
    rfl
  have hqp : q.comp p = RingHom.id _ := hj.2.1.ringHom_ext fun x => by
    rw [RingHom.comp_apply, hp, hq]
    rfl
  exact ⟨RingEquiv.ofRingHom q p hqp hpq, hq⟩

theorem graphCombination_of_stabilizer_eq_top (hi : ∀ v, X.IsHughesFree _ (i v))
    {v : T.V} (hv : stabilizer G v = ⊤) :
    (∃ U : DivRep (X.treeRing T i), U.IsUniversal) ∧
      ∀ U : DivRep (X.treeRing T i), U.IsUniversal → X.IsHughesFree ⊤ (X.treeRep T i U) := by
  have hj : X.HasHughesFree ⊤ := by rw [← hv]; exact ⟨_, hi v⟩
  obtain ⟨j, hj⟩ := hj
  obtain ⟨e, he⟩ := X.exists_equiv_of_stabilizer_eq_top (T := T) (i := i) hj.1
    (fun w => X.isLinnell_of_isHughesFree (hi w)) hv (X.isLinnell_of_isHughesFree hj)
  let U : DivRep (X.treeRing T i) := ⟨j.D, e.toRingHom⟩
  have hU : U.IsUniversal := U.isUniversal_of_bijective e.bijective
  refine ⟨⟨U, hU⟩, fun V hV => X.isHughesFree_comp_of_isUniversal _ hU hV ?_⟩
  exact X.isHughesFree_of_ringEquiv hj (RingEquiv.refl j.D) (fun x => (he x).symm)

theorem graphDescent_of_stabilizer_eq_top [N.FiniteIndex] (hN : IsLocallyIndicable N)
    (hi : ∀ v, X.IsLinnell _ (i v)) {v : T.V} (hv : stabilizer G v = ⊤) :
    X.HasUniqueLinnell ∧ (∃ U : DivRep (X.treeRing T i), U.IsUniversal) ∧
      ∀ U : DivRep (X.treeRing T i), U.IsUniversal → X.IsLinnell ⊤ (X.treeRep T i U) := by
  have hj : ∃ j : DivRep (X.sub ⊤), X.IsLinnell ⊤ j := by rw [← hv]; exact ⟨_, hi v⟩
  obtain ⟨j, hj⟩ := hj
  obtain ⟨e, he⟩ := X.exists_equiv_of_stabilizer_eq_top (T := T) (i := i) hN hi hv hj
  let U : DivRep (X.treeRing T i) := ⟨j.D, e.toRingHom⟩
  have hU : U.IsUniversal := U.isUniversal_of_bijective e.bijective
  refine ⟨X.hasUniqueLinnell_of_finiteIndex hN hj, ⟨U, hU⟩, fun V hV => ?_⟩
  obtain ⟨φ, hφ, -⟩ := hU.existsUnique_ringEquiv hV
  refine X.isLinnell_of_ringEquiv hj φ fun x => ?_
  exact (congrArg φ (he x).symm).trans (hφ (X.treeRingOf T i x))

end CrossedProduct

end B0192
