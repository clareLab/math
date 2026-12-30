module

public import B0193.Arithmetic.DiscriminantBound
import Mathlib.NumberTheory.NumberField.Discriminant.Different

public section

open NumberField Module

namespace B0193

attribute [local instance] FractionRing.liftAlgebra in
theorem unramified_degree : Statements.UnramifiedDegree := by
  intro K L _ _ _ _ _ hk hd hu
  have ht : differentIdeal (𝓞 K) (𝓞 L) = ⊤ := by
    by_contra hn
    obtain ⟨P, hm, hp⟩ := Ideal.exists_le_maximal _ hn
    have hu' : Algebra.IsUnramifiedAt (𝓞 K) P := inferInstance
    exact (not_dvd_differentIdeal_iff.mpr hu') (Ideal.dvd_iff_le.mpr hp)
  have he := natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow K (𝓞 K) L (𝓞 L)
  rw [ht, ← Ideal.one_eq_top, map_one, one_mul] at he
  by_contra hn
  have ha := finrank_mul_finrank ℚ K L
  have hr : 2 ≤ finrank K L := by
    have : 0 < finrank K L := finrank_pos
    omega
  have hb : 4 ≤ finrank ℚ L := ha ▸ Nat.mul_le_mul hk hr
  have h := discriminant_bound L hb
  rw [he, ← ha, pow_mul] at h
  exact h.not_ge (Nat.pow_le_pow_left hd _)

end B0193
