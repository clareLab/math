module

public import B0193.Arithmetic.AbsoluteTransport
public import B0193.Algebra.AbelianProPMap

public section

namespace B0193

private theorem abelian_pro_p_equiv (p : ℕ) [Fact p.Prime] {G D : Type} [Group G]
    [Group D] [TopologicalSpace G] [TopologicalSpace D] (S : Set G) (T : Set D)
    (e : G ≃* D) (ce : Continuous e) (ci : Continuous e.symm)
    (he : ∀ x, e x ∈ T ↔ x ∈ S) :
    ∃ a : Additive (G ⧸ abelianProPKernel p S) ≃+ Additive (D ⧸ abelianProPKernel p T),
      Continuous a ∧ Continuous a.symm ∧ ∀ x : G,
        a (.ofMul (QuotientGroup.mk x)) = .ofMul (QuotientGroup.mk (e x)) := by
  obtain ⟨f, ⟨cf, hf⟩, _⟩ := (abelian_pro_p_map p G D S T e.toMonoidHom ce
    (fun x hx => (he x).mpr hx)).2
  obtain ⟨g, ⟨cg, hg⟩, _⟩ := (abelian_pro_p_map p D G T S e.symm.toMonoidHom ci
    (fun x hx => (he (e.symm x)).mp (by rwa [e.apply_symm_apply]))).2
  let a : G ⧸ abelianProPKernel p S ≃* D ⧸ abelianProPKernel p T :=
    { f with
      invFun := g
      left_inv := by
        intro x
        obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
        change g (f (QuotientGroup.mk y)) = _
        rw [hf, hg]
        exact congrArg QuotientGroup.mk (e.symm_apply_apply y)
      right_inv := by
        intro x
        obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
        change f (g (QuotientGroup.mk y)) = _
        rw [hg, hf]
        exact congrArg QuotientGroup.mk (e.apply_symm_apply y) }
  exact ⟨a.toAdditive, cf, cg, fun x => congrArg Additive.ofMul (hf x)⟩

theorem ordinary_base_change : Statements.OrdinaryBaseChange := by
  intro p hp K Ω _ _ _ _ _ E H hH f J
  let : IsAlgClosure E Ω :=
    ⟨IsAlgClosure.isAlgClosed K, ⟨fun x =>
      IsAlgebraic.tower_top E (Algebra.IsAlgebraic.isAlgebraic x : IsAlgebraic K x)⟩⟩
  obtain ⟨cf, hi, hr⟩ := absolute_transport E K Ω (RingEquiv.refl Ω) f (fun _ _ => rfl)
  let a := E.fixingSubgroupEquiv
  have ca : Continuous a :=
    Continuous.continuous_symm_of_equiv_compact_to_t2 (f := a.symm.toEquiv)
      (cf.subtype_mk _)
  let e : J ≃* H :=
    { toFun := fun x => ⟨f x.val, x.property⟩
      invFun := fun y => ⟨a (Subgroup.inclusion hH y), y.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }
  have ce : Continuous e := (cf.comp continuous_subtype_val).subtype_mk _
  have ci : Continuous e.symm :=
    (ca.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _
  exact abelian_pro_p_equiv p (J.subtype ⁻¹' ordinaryRelations E Ω)
    (H.subtype ⁻¹' ordinaryRelations K Ω) e ce ci fun x => or_congr (hi x.val) (hr x.val)

end B0193
