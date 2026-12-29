module

public import B0183.ProP.ScalarExtension

@[expose] public section

open B0176

noncomputable section

namespace B0183

open MonoidAlgebra IsLocalRing

universe u v

variable {R : Type u} [CommRing R] [IsLocalRing R] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {s : R} (hs : ∀ a ∈ maximalIdeal R, s ∣ a)

theorem finite_residue_surjective (H : Type v) [Group H] [Finite H] :
    Function.Surjective (mapRingHom H (residue R)) := by
  classical
  let _ := Fintype.ofFinite H
  intro x
  choose z hz using fun g => residue_surjective (R := R) (x.coeff g)
  refine ⟨ofCoeff (Finsupp.equivFunOnFinite.symm z), coeff_injective ?_⟩
  ext g
  rw [coeff_mapRingHom]
  exact hz g

include hs in
theorem finite_residue_kernel {H : Type v} [Group H] [Finite H] (x : MonoidAlgebra R H)
    (hx : mapRingHom H (residue R) x = 0) : ∃ y, x = s • y := by
  classical
  let _ := Fintype.ofFinite H
  have he : ∀ g, s ∣ x.coeff g := by
    intro g
    apply hs
    rw [← residue_eq_zero_iff, ← coeff_mapRingHom]
    rw [hx]
    rfl
  choose z hz using he
  refine ⟨ofCoeff (Finsupp.equivFunOnFinite.symm z), coeff_injective ?_⟩
  ext g
  rw [coeff_smul_apply]
  exact hz g

omit [IsTopologicalGroup G] [CompactSpace G] [IsLocalRing R] in
theorem quotientAlgebraMap_comp {U V W : OpenNormalSubgroup G} (h : U ≤ V) (h' : V ≤ W)
    (x : MonoidAlgebra R (GroupQuotient U)) :
    quotientAlgebraMap R h' (quotientAlgebraMap R h x) =
      quotientAlgebraMap R (h.trans h') x := by
  rw [← sum_coeff_single x]
  simp [Finsupp.sum, quotientAlgebraMap]
  refine Finset.sum_congr rfl fun g _ => ?_
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective U.toSubgroup g
  rfl

omit [IsTopologicalGroup G] [CompactSpace G] [IsLocalRing R] in
theorem quotientAlgebraMap_self (U : OpenNormalSubgroup G)
    (x : MonoidAlgebra R (GroupQuotient U)) : quotientAlgebraMap R (le_refl U) x = x := by
  rw [← sum_coeff_single x]
  simp [Finsupp.sum, quotientAlgebraMap]
  refine Finset.sum_congr rfl fun g _ => ?_
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective U.toSubgroup g
  rfl

omit [IsTopologicalGroup G] [CompactSpace G] [IsLocalRing R] in
theorem quotientAlgebraMap_surjective {U V : OpenNormalSubgroup G} (h : U ≤ V) :
    Function.Surjective (quotientAlgebraMap R h) := by
  intro y
  let f := quotientAlgebraMap R h
  change y ∈ f.range
  rw [← sum_coeff_single y, Finsupp.sum]
  refine Subalgebra.sum_mem _ fun g _ => ?_
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective V.toSubgroup g
  refine ⟨single (QuotientGroup.mk' U.toSubgroup x)
    (y.coeff (QuotientGroup.mk' V.toSubgroup x)), ?_⟩
  simp [f, quotientAlgebraMap, quotientHom]
  rfl

include hs in
theorem lift_compatible_residue (hs' : s ∈ maximalIdeal R)
    {U V : OpenNormalSubgroup G} (h : U ≤ V)
    (x : MonoidAlgebra (ResidueField R) (GroupQuotient U))
    (y : MonoidAlgebra R (GroupQuotient V))
    (he : quotientAlgebraMap _ h x = mapRingHom _ (residue R) y) :
    ∃ z, mapRingHom _ (residue R) z = x ∧ quotientAlgebraMap R h z = y := by
  obtain ⟨w, hw⟩ := finite_residue_surjective _ x
  have hz : mapRingHom _ (residue R) (quotientAlgebraMap R h w - y) = 0 := by
    rw [map_sub, ← quotientAlgebraMap_mapRingHom, hw, he, sub_self]
  obtain ⟨d, hd⟩ := finite_residue_kernel hs _ hz
  obtain ⟨a, ha⟩ := quotientAlgebraMap_surjective h d
  refine ⟨w - s • a, ?_, ?_⟩
  · rw [map_sub, hw, sub_eq_self]
    apply coeff_injective
    ext g
    rw [coeff_mapRingHom, coeff_smul_apply, smul_eq_mul, map_mul,
      show residue R s = 0 by rwa [residue_eq_zero_iff], zero_mul]
    rfl
  · rw [map_sub, map_smul, ha, ← hd, sub_sub_cancel]

variable [IsDomain R]

include hs in
theorem mapCoefficients_kernel (hs0 : s ≠ 0) (x : completedGroupAlgebra G R)
    (hx : mapCoefficients G (residue R) x = 0) :
    algebraMap R (completedGroupAlgebra G R) s ∣ x := by
  choose y hy using fun U => finite_residue_kernel hs (x.val U)
    (congrArg (fun z : completedGroupAlgebra G (ResidueField R) => z.val U) hx)
  have he (U V : OpenNormalSubgroup G) (h : U ≤ V) : quotientAlgebraMap R h (y U) = y V := by
    have hh := x.property U V h
    rw [hy, hy V, map_smul] at hh
    apply coeff_injective
    ext g
    have h' := congrArg (fun z => z.coeff g) hh
    rw [coeff_smul_apply, coeff_smul_apply] at h'
    exact mul_left_cancel₀ hs0 h'
  refine ⟨⟨y, he⟩, ?_⟩
  rw [← Algebra.smul_def]
  exact Subtype.ext (funext hy)

end B0183
