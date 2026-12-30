module

public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.GroupTheory.QuotientGroup.Basic

@[expose] public section

namespace B0192

open MonoidAlgebra

variable {G k : Type*} [Group G] [Ring k] (H : Subgroup G)

noncomputable def cosetComponent (g : G) : MonoidAlgebra k G →+ MonoidAlgebra k H :=
  comapDomainAddMonoidHom (fun h : H => g * h.val)
    (fun _ _ h => Subtype.ext (mul_left_cancel h))

theorem cosetComponent_coeff (g : G) (x : MonoidAlgebra k G) (h : H) :
    (cosetComponent H g x).coeff h = x.coeff (g * h.val) := rfl

theorem cosetComponent_one (x : MonoidAlgebra k H) :
    cosetComponent H 1 (mapDomainRingHom k H.subtype x) = x := by
  ext h
  rw [cosetComponent_coeff, one_mul]
  exact Finsupp.mapDomain_apply_of_injective H.subtype_injective x.coeff h

theorem cosetComponent_mul (g : G) (x : MonoidAlgebra k G) (a : MonoidAlgebra k H) :
    cosetComponent H g (x * mapDomainRingHom k H.subtype a) = cosetComponent H g x * a := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add y z hy hz => rw [map_add, mul_add, map_add, hy, hz, mul_add]
  | single h b =>
    change cosetComponent H g (x * mapDomain H.subtype (single h b)) = _
    rw [mapDomain_single]
    ext t
    rw [cosetComponent_coeff, coeff_mul_single_apply, coeff_mul_single_apply,
      cosetComponent_coeff, Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc]
    rfl

theorem coeff_cosetComponent_sum [DecidableEq (G ⧸ H)] (i : G ⧸ H)
    (x : MonoidAlgebra k G) (g : G) :
    (single i.out 1 * mapDomainRingHom k H.subtype (cosetComponent H i.out x)).coeff g =
      if (↑g : G ⧸ H) = i then x.coeff g else 0 := by
  classical
  rw [coeff_single_mul_apply, one_mul]
  split
  · next hi =>
    have hh : i.out⁻¹ * g ∈ H := QuotientGroup.eq.mp ((QuotientGroup.out_eq' i).trans hi.symm)
    let h : H := ⟨_, hh⟩
    refine (Finsupp.mapDomain_apply_of_injective H.subtype_injective
      (cosetComponent H i.out x).coeff h).trans ?_
    rw [cosetComponent_coeff]
    exact congrArg x.coeff (mul_inv_cancel_left _ _)
  · next hi =>
    apply Finsupp.mapDomain_of_notMem_range (f := H.subtype)
    rintro ⟨h, hh⟩
    exact hi ((QuotientGroup.eq.mpr (show i.out⁻¹ * g ∈ H from hh ▸ h.2)).symm.trans
      (QuotientGroup.out_eq' i))

theorem exists_coset_decomposition {ι : Type*} [Fintype ι] (x : ι → MonoidAlgebra k G) :
    ∃ s : Finset (G ⧸ H), ∀ j, ∑ i ∈ s,
      single i.out 1 * mapDomainRingHom k H.subtype (cosetComponent H i.out (x j)) = x j := by
  classical
  let s := (Finset.univ.biUnion fun j => (x j).coeff.support).image
    (QuotientGroup.mk : G → G ⧸ H)
  refine ⟨s, fun j => ?_⟩
  ext g
  rw [coeff_sum]
  simp only [Finsupp.finsetSum_apply, coeff_cosetComponent_sum]
  by_cases hg : (x j).coeff g = 0
  · simp [hg]
  · have hm : (↑g : G ⧸ H) ∈ s := Finset.mem_image_of_mem _
      (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finsupp.mem_support_iff.mpr hg⟩)
    simp [hm]

end B0192
