module

public import B0193.Statements.Main
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Different

public section

open NumberField Module

namespace B0193

attribute [local instance] FractionRing.liftAlgebra in
theorem unramified_discriminant (K L : Type) [Field K] [Field L] [NumberField K]
    [NumberField L] [Algebra K L] [Algebra.FormallyUnramified (𝓞 K) (𝓞 L)] :
    (discr L).natAbs = (discr K).natAbs ^ finrank K L := by
  have ht : differentIdeal (𝓞 K) (𝓞 L) = ⊤ := by
    by_contra hn
    obtain ⟨P, hm, hp⟩ := Ideal.exists_le_maximal _ hn
    have hu : Algebra.IsUnramifiedAt (𝓞 K) P := inferInstance
    exact (not_dvd_differentIdeal_iff.mpr hu) (Ideal.dvd_iff_le.mpr hp)
  have he := natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow K (𝓞 K) L (𝓞 L)
  rwa [ht, ← Ideal.one_eq_top, map_one, one_mul] at he

theorem bounded_unramified_extensions : Statements.BoundedUnramifiedExtensions := by
  intro K Ω _ _ _ _ _ n
  let : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  let N := (discr K).natAbs ^ n
  have hf := (finite_of_discr_bdd Ω N).image Subtype.val
  refine (hf.preimage (IntermediateField.restrictScalars_injective ℚ).injOn).subset ?_
  rintro E ⟨hE, hd, hu⟩
  let : NumberField E := NumberField.of_module_finite K E
  let F := E.restrictScalars ℚ
  have hF : FiniteDimensional ℚ F := inferInstanceAs (FiniteDimensional ℚ E)
  refine ⟨⟨F, hF⟩, ?_, rfl⟩
  change |discr E| ≤ (N : ℤ)
  rw [← Int.natCast_natAbs, Nat.cast_le, unramified_discriminant K E]
  exact Nat.pow_le_pow_right (Int.natAbs_pos.mpr (discr_ne_zero K)) hd

end B0193
