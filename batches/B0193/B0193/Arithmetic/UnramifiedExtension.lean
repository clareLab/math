module

public import B0193.Arithmetic.UnramifiedRestriction

public section

namespace B0193

theorem unramified_extension : Statements.UnramifiedExtension := by
  intro p hp K Ω D _ _ _ _ _ _ _ _ π hπ hs
  let H := π.ker
  let U := unramifiedKernel K Ω p H
  let N := U.map H.subtype
  have hc : IsClosed (H : Set (Ω ≃ₐ[K] Ω)) :=
    (isClosed_singleton (x := (1 : D))).preimage hπ
  let : CompactSpace H := isCompact_iff_compactSpace.mp hc.isCompact
  obtain ⟨hn, hN, _⟩ := unramified_restriction p K Ω H hc
  have : N.Normal := hn
  have : IsClosed (N : Set (Ω ≃ₐ[K] Ω)) := hN
  have hle : N ≤ π.ker := by
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  let q := QuotientGroup.lift N π hle
  have cq : Continuous q := (QuotientGroup.isQuotientMap_mk N).continuous_iff.mpr hπ
  have sq : Function.Surjective q := QuotientGroup.lift_surjective_of_surjective N π hs hle
  refine ⟨hn, hN, q, cq, sq, rfl, ?_, ?_⟩
  · let f := ((QuotientGroup.mk' N).comp H.subtype).codRestrict q.ker
      (fun x => show π x.val = 1 from x.property)
    have cf : Continuous f :=
      (QuotientGroup.continuous_mk.comp continuous_subtype_val).subtype_mk _
    have sf : Function.Surjective f := by
      rintro ⟨x, hx⟩
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
      exact ⟨⟨a, hx⟩, rfl⟩
    have hk : U = f.ker := by
      ext x
      change x ∈ U ↔ f x = 1
      rw [← Subtype.val_inj]
      change x ∈ U ↔ (x.val : (Ω ≃ₐ[K] Ω) ⧸ N) = 1
      rw [QuotientGroup.eq_one_iff]
      exact ⟨fun h => ⟨x, h, rfl⟩, fun ⟨y, hy, he⟩ => (Subtype.ext he : y = x) ▸ hy⟩
    let e := QuotientGroup.liftEquiv U sf hk
    have ce : Continuous e := (QuotientGroup.isQuotientMap_mk U).continuous_iff.mpr cf
    exact ⟨e, ce, (e.toEquiv.toHomeomorphOfContinuousClosed ce ce.isClosedMap).continuous_symm,
      fun _ => rfl⟩
  · intro I hi
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    change π x = π y at hxy
    have hz : x⁻¹ * y ∈ H := by
      change π (x⁻¹ * y) = 1
      rw [map_mul, map_inv, hxy, inv_mul_cancel]
    apply QuotientGroup.eq.mpr
    refine ⟨⟨_, hz⟩, ?_, rfl⟩
    exact Subgroup.mem_iInf.mpr fun i => i.property.2.2.1 (hi (I.mul_mem (I.inv_mem hx) hy))

end B0193
