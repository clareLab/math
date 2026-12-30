module

public import B0193.Algebra.AbelianProPMap

public section

namespace B0193

theorem unramified_surjection : Statements.UnramifiedSurjection := by
  intro p hp K Ω _ _ _ H J h ht
  let U := unramifiedKernel K Ω p H
  let V := unramifiedKernel K Ω p J
  let f := Subgroup.inclusion h
  have hf : Continuous f := continuous_subtype_val.subtype_mk _
  obtain ⟨hl, hg⟩ := abelian_pro_p_map p H J (H.subtype ⁻¹' ordinaryRelations K Ω)
    (J.subtype ⁻¹' ordinaryRelations K Ω) f hf (fun _ hx => hx)
  let g := QuotientGroup.map U V f hl
  have cg : Continuous g := (QuotientGroup.isQuotientMap_mk U).continuous_iff.mpr
    (QuotientGroup.continuous_mk.comp hf)
  refine ⟨g, ⟨cg, fun _ => rfl, ?_, QuotientGroup.ker_map U V f hl⟩, ?_⟩
  · intro y
    obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨x, t, htr, rfl⟩ := ht z
    have hv : t ∈ V := Subgroup.mem_iInf.mpr fun i => i.property.2.2.1 htr
    refine ⟨QuotientGroup.mk x, ?_⟩
    change QuotientGroup.mk' V (f x) = QuotientGroup.mk' V (f x * t)
    rw [map_mul, show QuotientGroup.mk' V t = 1 from (QuotientGroup.eq_one_iff _).mpr hv, mul_one]
  · rintro u ⟨cu, hu, _⟩
    exact hg.unique ⟨cu, hu⟩ ⟨cg, fun _ => rfl⟩

end B0193
