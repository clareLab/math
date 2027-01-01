module

public import B0198.Cohomology.FixedCoordinates

public section

namespace B0198.Cohomology

open IntermediateField

theorem finiteNormDetection : Statements.FiniteNormDetection := by
  intro K _ _ c hc n hn hb
  obtain ⟨H, oh, a, b, na, nb, ha, hbb, ng, loc⟩ :=
    normDetection K (AlgebraicClosure K) two_ne_zero c hc n hn hb
  let E := fixedField H
  have he : E.fixingSubgroup = H :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨H, H.isClosed_of_isOpen oh⟩
  have fe : FiniteDimensional K E := by
    apply (InfiniteGalois.isOpen_iff_finite E).mp
    rw [he]
    exact oh
  let A : Eˣ := Units.mk0 ⟨a, ha⟩ (fun e => na (congrArg Subtype.val e))
  let B : Eˣ := Units.mk0 ⟨b, hbb⟩ (fun e => nb (congrArg Subtype.val e))
  refine ⟨E, fe, A, B, ?_, ?_⟩
  · rintro ⟨x, y, e⟩
    exact ng ⟨x, y, x.property, y.property, congrArg Subtype.val e⟩
  · intro k _ i h
    let : CharZero k := by
      apply charZero_of_inj_zero
      intro m hm
      apply (Nat.cast_eq_zero (R := E)).mp
      apply i.injective
      rwa [map_natCast, map_zero]
    obtain ⟨f, hf, ef⟩ := extend_intermediate E i
    obtain ⟨r, hr, _⟩ := fieldLocalization K k _ f hf
    have hs := embeddingIndependence K k _ c hc h f r hf hr
    have e := loc k (AlgebraicClosure k) two_ne_zero r f
      (restriction_mem H oh i hr ef) hr.2 hs
    apply normForm_top
    rw [← ef A.val, ← ef B.val]
    exact e

end B0198.Cohomology
