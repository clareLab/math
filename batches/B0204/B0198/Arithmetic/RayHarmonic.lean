module

public import B0198.Arithmetic.HarmonicBound

public section

namespace B0198.Arithmetic

open Finset NumberField
open scoped Classical

theorem harmonicSum_ray (K : Type*) [Field K] [NumberField K] :
    ∃ C : ℝ, 0 < C ∧ ∀ χ : RayCharacter K, χ.Nonprincipal → ∀ X : ℝ,
      ‖harmonicSum (fun I => χ.value I.val) X‖ ≤ C * (1 + Real.log (idealNorm χ.modulus)) := by
  obtain ⟨A, ha, hA⟩ := sharpRaySumFixedField K
  obtain ⟨B, hb, hB⟩ := idealCount_linear_bound K
  obtain ⟨b, hb', hb''⟩ := harmonic_upper K
  let C := max A B
  have hc : 0 < C := ha.trans_le (le_max_left _ _)
  let d := 1 / (Module.finrank ℚ K : ℝ)
  let δ := d / 2
  have hd : 0 < δ := half_pos (one_div_pos.mpr (Nat.cast_pos.mpr Module.finrank_pos))
  let R := C + C * (∑' i : ℕ, (i : ℝ) ^ (-δ - 1)) + C
  have hr : 0 < R := by
    have hn : 0 ≤ ∑' i : ℕ, (i : ℝ) ^ (-δ - 1) :=
      tsum_nonneg fun _ => Real.rpow_nonneg (by positivity) _
    unfold R
    positivity
  refine ⟨b * (1 + δ⁻¹) + R, by positivity, fun χ hχ X => ?_⟩
  let f (I : IntegralIdeal K) := χ.value I.val
  let M := idealNorm χ.modulus
  let T := M ^ δ⁻¹
  have hm : 1 ≤ M := one_le_idealNorm _
  have hm' := one_pos.trans_le hm
  have ht : 1 ≤ T := Real.one_le_rpow hm (by positivity)
  have hi (n : ℕ) (hn : (n : ℝ) ≤ T) : ‖harmonicSum f n‖ ≤ b * (1 + Real.log T) := by
    refine (norm_sum_le _ _).trans (le_trans ?_ (hb'' _ ht))
    have h : idealsUpTo K n ⊆ idealSublevel (fun _ => True) ⌊T⌋₊ := by
      intro I hi
      exact (mem_idealSublevel _ _ _).mpr ⟨(Nat.le_floor_iff (zero_le_one.trans ht)).mpr
        (((mem_idealsUpTo (Nat.cast_nonneg _) _).mp hi).trans hn), trivial⟩
    refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg h
      (f := fun I => (idealNorm I)⁻¹) fun I _ _ => (inv_pos.mpr (idealNorm_pos I)).le)
    intro I _
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (idealNorm_pos _), ← one_div]
    exact div_le_div_of_nonneg_right (χ.norm_le_one I) (idealNorm_pos I).le
  have hu (n : ℕ) : ‖partialSum f n‖ ≤ C * n := by
    refine (norm_sum_le _ _).trans ((sum_le_sum fun I _ => χ.norm_le_one I).trans ?_)
    rw [sum_const, nsmul_eq_mul, mul_one]
    exact (hB _ (Nat.cast_nonneg n)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _))
  have hl (n : ℕ) (hn : T < (n : ℝ)) : ‖partialSum f n‖ ≤ C * (n : ℝ) ^ (1 - δ) := by
    have hn' := ht.trans hn.le
    have he : M ≤ (n : ℝ) ^ δ :=
      (Real.rpow_inv_rpow hm'.le hd.ne').symm.trans_le
        (Real.rpow_le_rpow (zero_le_one.trans ht) hn.le hd.le)
    refine (hA χ hχ _ hn').trans ?_
    have h := mul_le_mul (show A ≤ C from le_max_left _ _) he hm'.le hc.le
    refine (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg (Nat.cast_nonneg n) (1 - d))).trans_eq ?_
    rw [mul_assoc, ← Real.rpow_add (one_pos.trans_le hn'), show δ + (1 - d) = 1 - δ by
      unfold δ; ring]
  refine (harmonicSum_le_of_partialSum f ht hc hd hi hu hl X).trans ?_
  have hlog := Real.log_nonneg hm
  have he : Real.log T = δ⁻¹ * Real.log M := Real.log_rpow hm' _
  rw [he]
  change _ ≤ (b * (1 + δ⁻¹) + R) * (1 + Real.log M)
  unfold R at hr ⊢
  linarith only [mul_nonneg hr.le hlog, mul_nonneg hb'.le hlog, mul_pos hb' (inv_pos.mpr hd)]

end B0198.Arithmetic
