module

public import B0193.Algebra.SmallNormCokernel
import Mathlib.NumberTheory.Padics.RingHoms

public section

namespace B0193

open Submodule MvPowerSeries

theorem norm_difference (p n : ℕ) [hp : Fact p.Prime] :
    Ideal.span {normElement p n - (X 0 : Series p 1) ^ ((p - 1) * p ^ n)} =
      Ideal.span {(p : Series p 1)} := by
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp (norm_sub_power_mem p n)
  rw [ha]
  apply Ideal.span_singleton_mul_right_unit
  rw [isUnit_iff_constantCoeff]
  have h := congrArg constantCoeff ha
  have hd : (p - 1) * p ^ n ≠ 0 :=
    (Nat.mul_pos (Nat.sub_pos_of_lt hp.out.one_lt) (pow_pos hp.out.pos n)).ne'
  simp [normElement, hd] at h
  have he : constantCoeff a = 1 := mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
    (h.symm.trans (mul_one _).symm)
  rw [he]
  exact isUnit_one

theorem norm_image_of_rank (p n : ℕ) [Fact p.Prime] (M : Type) [AddCommGroup M]
    [Module (Series p 1) M] [Module.Finite (Series p 1) M]
    [Finite (M ⧸ multiples p (Series p 1) M)]
    (ht : quotientRank p (⊥ : Submodule (Series p 1) M) < (p - 1) * p ^ n) :
    Ideal.span {normElement p n} • (⊤ : Submodule (Series p 1) M) =
      multiples p (Series p 1) M := by
  let R := Series p 1
  let T : R := X 0
  let A := (⊤ : Submodule R M)
  let V := multiples p R M
  let U := Ideal.span {normElement p n}
  let D := (p - 1) * p ^ n
  let L := Ideal.span {T ^ D}
  let I := Ideal.span {(p : R)}
  have hT : T ∈ Ring.jacobson R := by
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal, IsLocalRing.mem_maximalIdeal]
    change ¬ IsUnit (X (0 : Fin 1) : Series p 1)
    rw [isUnit_iff_constantCoeff, constantCoeff_X]
    exact not_isUnit_zero
  have hL : L • A ≤ Ideal.span {T} • V := by
    have hpos : 0 < D := Nat.zero_lt_of_lt ht
    have hpow : T ^ D = T * T ^ (D - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
    unfold L
    rw [hpow, ← Ideal.span_singleton_mul_span_singleton, Submodule.mul_smul]
    exact smul_mono_right _ (power_le_multiples p _ hT _ (Nat.le_sub_one_of_lt ht))
  have hd : Ideal.span {normElement p n - T ^ D} = I := norm_difference p n
  have hU : U ≤ I ⊔ L := by
    rw [← hd, Ideal.span_singleton_le_iff_mem]
    exact Submodule.mem_sup.mpr ⟨_, Ideal.mem_span_singleton_self _, _,
      Ideal.mem_span_singleton_self _, sub_add_cancel _ _⟩
  have hI : I ≤ U ⊔ L := by
    rw [← hd, Ideal.span_singleton_le_iff_mem]
    exact (U ⊔ L).sub_mem (mem_sup_left (Ideal.mem_span_singleton_self _))
      (mem_sup_right (Ideal.mem_span_singleton_self _))
  apply le_antisymm
  · have h := Submodule.smul_mono hU (le_refl A)
    rw [Submodule.sup_smul] at h
    exact h.trans (sup_le le_rfl (hL.trans smul_le_right))
  · apply le_of_le_smul_of_le_jacobson (IsNoetherian.noetherian _)
      ((Ring.jacobson R).span_singleton_le_iff_mem.mpr hT)
    have h := Submodule.smul_mono hI (le_refl A)
    rw [Submodule.sup_smul] at h
    exact h.trans (sup_le_sup le_rfl hL)

end B0193
