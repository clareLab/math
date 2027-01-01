module

public import B0198.Arithmetic.SplitReciprocals

public section

namespace B0198.Arithmetic

open NumberField Finset
open scoped Classical

variable {F K : Type*} [Field F] [NumberField F] [Field K] [NumberField K]

theorem reciprocalSum_nonneg (P : PrimeIdeal K → Prop) (Y : ℝ) : 0 ≤ reciprocalSum P Y :=
  sum_nonneg fun p _ => (inv_pos.mpr (primeNorm_pos p)).le

theorem reciprocalSum_le (P : PrimeIdeal K → Prop) (Y : ℝ) :
    reciprocalSum P Y ≤ reciprocalSum (fun _ : PrimeIdeal K => True) Y := by
  simp only [reciprocalSum, filter_true]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p _ _ =>
    (inv_pos.mpr (primeNorm_pos p)).le

theorem excludedReciprocals_le (m : IntegralIdeal K) {T : ℝ} (ht : 0 < T) :
    excludedReciprocals m ≤ reciprocalSum (fun _ : PrimeIdeal K => True) (Real.exp T) +
      Real.log (idealNorm m) / T := by
  let s := primesUpTo K (idealNorm m)
  let t := s.filter fun p => p.asIdeal ∣ m.val
  have he : t = s.filter (fun p => integralPrime p ∣ m) := by
    ext p
    simp [t, nonZeroDivisors_dvd_iff_dvd_coe, integralPrime]
  have hl : ∑ p ∈ t, Real.log (primeNorm p) ≤ Real.log (idealNorm m) := by
    rw [he]
    exact log_prime_divisors_le s m
  have hu : ∑ p ∈ t with primeNorm p ≤ Real.exp T, (primeNorm p)⁻¹ ≤
      reciprocalSum (fun _ : PrimeIdeal K => True) (Real.exp T) := by
    simp only [reciprocalSum, filter_true]
    exact sum_le_sum_of_subset_of_nonneg
      (fun p h => (mem_primesUpTo (Real.exp_pos T).le p).mpr (mem_filter.mp h).2)
      fun p _ _ => (inv_pos.mpr (primeNorm_pos p)).le
  refine le_trans ?_ (add_le_add hu (div_le_div_of_nonneg_right hl ht.le))
  rw [sum_filter, sum_div, ← sum_add_distrib]
  apply sum_le_sum
  intro p _
  split_ifs with h
  · exact le_add_of_nonneg_right (div_nonneg (primeLog_nonneg p) ht.le)
  · rw [zero_add]
    refine (inv_le_one_of_one_le₀ (one_le_idealNorm (integralPrime p))).trans ?_
    exact (one_le_div ht).mpr (Real.lt_log_iff_exp_lt (primeNorm_pos p) |>.mpr (not_le.mp h)).le

theorem negative_projection (F K : Type*) [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] [FiniteDimensional F K] [IsGalois F K] :
    ∃ B : ℝ, 0 < B ∧ ∀ χ : RayCharacter K, ∀ Y : ℝ, 0 ≤ Y →
      reciprocalSum (fun p : PrimeIdeal K => χ.value p.asIdeal = -1) Y ≤
        Module.finrank F K * reciprocalSum (detects (F := F) χ) Y + B := by
  obtain ⟨B, hb, hB⟩ := nonsplit_prime_sum_bound F K
  refine ⟨B, hb, fun χ Y hy => ?_⟩
  let s := (primesUpTo K Y).filter fun q => χ.value q.asIdeal = -1
  let g (p : PrimeIdeal F) := ∑ q ∈ s with primeBelow F q = p, (primeNorm q)⁻¹
  have hh (p : PrimeIdeal F) : g p ≤ primeFiberSum K p Y :=
    sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (filter_subset _ _))
      fun q _ _ => (inv_pos.mpr (primeNorm_pos q)).le
  have he : reciprocalSum (fun q : PrimeIdeal K => χ.value q.asIdeal = -1) Y =
      ∑ p ∈ primesUpTo F Y, g p :=
    (sum_fiberwise_of_maps_to (s := s) (t := primesUpTo F Y) (g := primeBelow F)
      (fun q h => (mem_primesUpTo hy _).mpr ((primeNorm_below q).trans
        ((mem_primesUpTo hy q).mp (mem_filter.mp h).1))) _).symm
  rw [he]
  refine le_trans ?_ (add_le_add le_rfl (hB Y hy))
  rw [reciprocalSum, sum_filter, mul_sum, sum_filter, ← sum_add_distrib]
  apply sum_le_sum
  intro p hp
  by_cases hs : splitsCompletely K p
  · rw [ite_eq_right (not_not.mpr hs), add_zero]
    split_ifs with h
    · exact (hh p).trans_eq (primeFiberSum_split K hy hp hs)
    · rw [mul_zero]
      exact le_of_eq (sum_eq_zero fun q hq => False.elim
        (h ⟨hs, q, (primeBelow_eq_iff p q).mp (mem_filter.mp hq).2,
          (mem_filter.mp (mem_filter.mp hq).1).2⟩))
  · rw [ite_eq_left hs, ite_eq_right (show ¬ detects χ p from fun h => hs h.1),
      mul_zero, zero_add]
    exact hh p

end B0198.Arithmetic
