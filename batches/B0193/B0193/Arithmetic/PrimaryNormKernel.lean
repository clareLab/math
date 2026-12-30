module

public import B0193.Arithmetic.ArtinNormSurjectivity
import all B0193.Arithmetic.OrdinaryBaseChange
import Mathlib.GroupTheory.QuotientGroup.Basic

public section

open NumberField

namespace B0193

theorem layer_kernel_iff {p : ℕ} [Fact p.Prime] {K Ω : Type}
    [Field K] [Field Ω] [Algebra K Ω] {H L : Subgroup (Ω ≃ₐ[K] Ω)}
    (h : H ≤ L) (x : H) :
    Additive.ofMul (QuotientGroup.mk x) ∈ layerKernel p H L ↔
      Subgroup.inclusion h x ∈ unramifiedKernel K Ω p L := by
  let i := Subgroup.inclusion h
  have ci : Continuous i := continuous_subtype_val.subtype_mk _
  obtain ⟨f, ⟨_, hf⟩, _⟩ := (abelian_pro_p_map p H L
    (H.subtype ⁻¹' ordinaryRelations K Ω) (L.subtype ⁻¹' ordinaryRelations K Ω)
    i ci (fun _ hx => hx)).2
  constructor
  · rintro ⟨y, ⟨z, hz, he⟩, hy⟩
    have e : z = i y := Subtype.ext he
    change QuotientGroup.mk y = (QuotientGroup.mk x : H ⧸ unramifiedKernel K Ω p H) at hy
    change i x ∈ unramifiedKernel K Ω p L
    rw [← QuotientGroup.eq_one_iff, ← hf, ← hy, hf, ← e]
    exact (QuotientGroup.eq_one_iff _).mpr hz
  · exact fun hx => ⟨x, ⟨i x, hx, rfl⟩, rfl⟩

private theorem primary_projection {p : ℕ} [Fact p.Prime] {K Ω : Type}
    [Field K] [Field Ω] [Algebra K Ω] [NumberField K] [IsAlgClosure K Ω]
    (E : IntermediateField K Ω) [NumberField E] [IsAlgClosure E Ω]
    {H : Subgroup (Ω ≃ₐ[K] Ω)} (h : H ≤ E.fixingSubgroup)
    (e : OrdinaryQuotient p E Ω ≃* PrimaryClasses p E) :
    let j := fun x : H => (Additive.ofMul (QuotientGroup.mk x) : unramifiedModule K Ω p H)
    ∃ F : unramifiedModule K Ω p H →+ Additive (PrimaryClasses p E),
      F.ker = layerKernel p H E.fixingSubgroup ∧
      (∀ x, F (j x) = .ofMul (e (QuotientGroup.mk
        (E.fixingSubgroupEquiv (Subgroup.inclusion h x))))) ∧
      ((∀ z : E.fixingSubgroup, ∃ x : H, ∃ t : E.fixingSubgroup,
        t.val ∈ ordinaryRelations K Ω ∧ z = Subgroup.inclusion h x * t) →
        Function.Surjective F) := by
  intro j
  let L := E.fixingSubgroup
  let a := E.fixingSubgroupEquiv.symm
  let f := L.subtype.comp a.toMonoidHom
  obtain ⟨cf, hi, hr⟩ := absolute_transport E K Ω (RingEquiv.refl Ω) f (fun _ _ => rfl)
  have ca : Continuous a := cf.subtype_mk _
  have ci : Continuous a.symm :=
    Continuous.continuous_symm_of_equiv_compact_to_t2 (f := a.toEquiv) ca
  obtain ⟨b, _, _, hb⟩ := abelian_pro_p_equiv p (ordinaryRelations E Ω)
    (L.subtype ⁻¹' ordinaryRelations K Ω) a ca ci (fun g => or_congr (hi g) (hr g))
  let w := b.symm.trans e.toAdditive
  let i := Subgroup.inclusion h
  have c : Continuous i := continuous_subtype_val.subtype_mk _
  obtain ⟨r, ⟨_, hr'⟩, _⟩ := (abelian_pro_p_map p H L
    (H.subtype ⁻¹' ordinaryRelations K Ω) (L.subtype ⁻¹' ordinaryRelations K Ω)
    i c (fun _ hx => hx)).2
  let F := w.toAddMonoidHom.comp r.toAdditive
  have hf (x : H) : F (j x) = w (.ofMul (QuotientGroup.mk (i x))) :=
    congrArg w (congrArg Additive.ofMul (hr' x))
  refine ⟨F, ?_, ?_, ?_⟩
  · apply SetLike.ext
    intro y
    obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective y.toMul
    rw [← show j x = y from congrArg Additive.ofMul hx, AddMonoidHom.mem_ker, hf,
      map_eq_zero_iff w w.injective, layer_kernel_iff h]
    exact QuotientGroup.eq_one_iff _
  · intro x
    rw [hf]
    have Hx := hb (a.symm (i x))
    rw [a.apply_symm_apply] at Hx
    exact congrArg e.toAdditive (b.symm_apply_eq.mpr Hx.symm)
  · intro ht y
    obtain ⟨z, hz⟩ := w.surjective y
    obtain ⟨v, hv⟩ := QuotientGroup.mk_surjective z.toMul
    obtain ⟨x, t, tr, rfl⟩ := ht v
    refine ⟨j x, ?_⟩
    rw [hf, ← hz]
    apply congrArg w
    let q := QuotientGroup.mk' (unramifiedKernel K Ω p L)
    have ht' : q t = 1 := (QuotientGroup.eq_one_iff _).mpr
      (Subgroup.mem_iInf.mpr fun b => b.property.2.2.1 tr)
    change q (i x * t) = _ at hv
    rw [map_mul, ht', mul_one] at hv
    exact congrArg Additive.ofMul hv

private theorem kernel_quotient {Y A B : Type} [AddCommGroup Y] [CommGroup A] [CommGroup B]
    (u : Y →+ Additive A) (v : Y →+ Additive B) (f : A →* B)
    (hu : Function.Surjective u) (hf : ∀ y, f (u y).toMul = (v y).toMul) :
    u.ker ≤ v.ker ∧ Nonempty ((v.ker ⧸ u.ker.comap v.ker.subtype) ≃+ Additive f.ker) := by
  have iff' (y : Y) : (u y).toMul ∈ f.ker ↔ y ∈ v.ker := by
    rw [MonoidHom.mem_ker, hf]
    rfl
  have le : u.ker ≤ v.ker := by
    intro y hy
    apply (iff' y).mp
    rw [show u y = 0 from hy]
    exact f.ker.one_mem
  let r : v.ker →+ Additive f.ker :=
    { toFun := fun y => .ofMul ⟨_, (iff' y.val).mpr y.property⟩
      map_zero' := by
        apply Additive.toMul.injective
        exact Subtype.ext (congrArg Additive.toMul (map_zero u))
      map_add' := fun x y => by
        apply Additive.toMul.injective
        exact Subtype.ext (congrArg Additive.toMul (map_add u x.val y.val)) }
  have sr : Function.Surjective r := by
    intro x
    obtain ⟨y, hy⟩ := hu (.ofMul x.toMul.val)
    have h : (u y).toMul ∈ f.ker := by rw [hy]; exact x.toMul.property
    refine ⟨⟨y, (iff' y).mp h⟩, Additive.toMul.injective ?_⟩
    exact Subtype.ext (congrArg Additive.toMul hy)
  have kr : r.ker = u.ker.comap v.ker.subtype := by
    apply SetLike.ext
    intro x
    constructor
    · intro hx
      exact congrArg (fun z : Additive f.ker => Additive.ofMul z.toMul.val)
        (show r x = 0 from hx)
    · intro hx
      apply Additive.toMul.injective
      exact Subtype.ext (congrArg Additive.toMul (show u x.val = 0 from hx))
  rw [← kr]
  exact ⟨le, ⟨QuotientAddGroup.quotientKerEquivOfSurjective r sr⟩⟩

theorem primary_norm_kernel : Statements.PrimaryNormKernel := by
  intro p hp K Ω _ _ _ _ _ E L _ _ h H u ht
  let : NumberField E := NumberField.of_module_finite K E
  let : NumberField L := NumberField.of_module_finite K L
  let : Algebra E L := (IntermediateField.inclusion h).toRingHom.toAlgebra
  let : IsScalarTower E L Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : IsAlgClosure E Ω :=
    ⟨IsAlgClosure.isAlgClosed K, ⟨fun x =>
      IsAlgebraic.tower_top E (Algebra.IsAlgebraic.isAlgebraic x : IsAlgebraic K x)⟩⟩
  let : IsAlgClosure L Ω :=
    ⟨IsAlgClosure.isAlgClosed K, ⟨fun x =>
      IsAlgebraic.tower_top L (Algebra.IsAlgebraic.isAlgebraic x : IsAlgebraic K x)⟩⟩
  have v := u.trans (IntermediateField.fixingSubgroup_le h)
  obtain ⟨e, he, _⟩ := unique_primary_artin p E Ω
  obtain ⟨a, ha, _⟩ := unique_primary_artin p L Ω
  obtain ⟨F, kF, hF, sF⟩ := primary_projection L u a
  obtain ⟨G, kG, hG, _⟩ := primary_projection E v e
  let f := primaryNorm p E L
  have hn := normOnClasses_spec (𝓞 E) (𝓞 L)
  have hf : IsPrimaryNorm f := by
    intro I J hij x hx
    change normOnClasses (𝓞 E) (𝓞 L) x.val = _
    rw [hx]
    exact hn I J hij
  have heq (y) : f (F y).toMul = (G y).toMul := by
    obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective y.toMul
    rw [← show Additive.ofMul (QuotientGroup.mk x) = y from congrArg Additive.ofMul hx,
      hF, hG]
    exact Subtype.ext (artin_norm p E L Ω e a he ha _ hn
      (L.fixingSubgroupEquiv (Subgroup.inclusion u x)))
  have eq := kernel_quotient F G f (sF ht) heq
  rw [kF, kG] at eq
  exact ⟨eq.1, f, ⟨hf, eq.2⟩, fun g hg => (primary_class_norm p E L).1.unique hg.1 hf⟩

end B0193
