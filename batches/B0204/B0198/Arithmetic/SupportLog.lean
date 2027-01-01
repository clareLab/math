module

public import B0198.Arithmetic.PrimeIdealChebyshev

@[expose] public section

namespace B0198.Arithmetic

open Finset NumberField
open scoped Classical

variable {K : Type*} [Field K] [NumberField K]

noncomputable def supportNorm (s : Finset (PrimeIdeal K)) := idealNorm (supportIdeal s)

theorem supportNorm_pos (s : Finset (PrimeIdeal K)) : 0 < supportNorm s :=
  idealNorm_pos _

theorem supportNorm_erase {p : PrimeIdeal K} {s : Finset (PrimeIdeal K)} (hp : p ∈ s) :
    supportNorm s = primeNorm p * supportNorm (s.erase p) := by
  simp only [supportNorm, norm_supportIdeal, mul_prod_erase _ _ hp]

theorem support_log_sum_le (P : Finset (PrimeIdeal K)) (T : Finset (Finset (PrimeIdeal K)))
    (hs : T ⊆ P.powerset) {Y : ℝ} (hy : 0 < Y) (ht : ∀ s ∈ T, supportNorm s ≤ Y) :
    ∑ s ∈ T, Real.log (supportNorm s) ≤
      Module.finrank ℚ K * Real.log 4 * Y * primeProduct P := by
  let f (p : PrimeIdeal K) (s : Finset (PrimeIdeal K)) :=
    if primeNorm p ≤ Y / supportNorm s then Real.log (primeNorm p) else 0
  have hf (p s) : 0 ≤ f p s := by unfold f; split; exact primeLog_nonneg _; exact le_rfl
  have he (s) (h : s ∈ T) : Real.log (supportNorm s) =
      ∑ p ∈ P, if p ∈ s then Real.log (primeNorm p) else 0 := by
    rw [supportNorm, norm_supportIdeal, Real.log_prod (fun p _ => (primeNorm_pos p).ne'),
      ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (mem_powerset.mp (hs h))]
  have hp (p : PrimeIdeal K) :
      ∑ s ∈ T, (if p ∈ s then Real.log (primeNorm p) else 0) ≤
        ∑ s ∈ P.powerset, f p s := by
    let A := T.filter (p ∈ ·)
    let e := fun s : Finset (PrimeIdeal K) => s.erase p
    have hu : A.image e ⊆ P.powerset := by
      intro s h
      obtain ⟨t, h', rfl⟩ := mem_image.mp h
      exact mem_powerset.mpr ((erase_subset _ _).trans
        (mem_powerset.mp (hs (mem_filter.mp h').1)))
    have hi : Set.InjOn e A := by
      intro s hs t ht he
      simpa only [e, insert_erase (mem_filter.mp hs).2, insert_erase (mem_filter.mp ht).2]
        using congrArg (insert p) he
    have hb := sum_le_sum_of_subset_of_nonneg hu (f := f p) (fun s _ _ => hf p s)
    rw [sum_image hi] at hb
    rw [← sum_filter]
    refine le_trans (le_of_eq (sum_congr rfl ?_)) hb
    intro s h
    obtain ⟨hs, hp⟩ := mem_filter.mp h
    have hl := ht s hs
    rw [supportNorm_erase hp] at hl
    exact (ite_eq_left ((le_div_iff₀ (supportNorm_pos _)).mpr hl)).symm
  rw [sum_congr rfl he, sum_comm]
  refine (sum_le_sum (fun p _ => hp p)).trans ?_
  rw [sum_comm, primeProduct_eq, mul_sum]
  apply sum_le_sum
  intro s _
  have hx := (div_pos hy (supportNorm_pos s)).le
  have hb : P.filter (fun p => primeNorm p ≤ Y / supportNorm s) ⊆
      primesUpTo K (Y / supportNorm s) := fun p h =>
    (mem_primesUpTo hx p).mpr (mem_filter.mp h).2
  unfold f
  rw [← sum_filter]
  refine (sum_le_sum_of_subset_of_nonneg hb (fun p _ _ => primeLog_nonneg p)).trans
    ((primeIdeal_chebyshev K _ hx).trans_eq ?_)
  rw [← mul_div_assoc, div_eq_mul_inv]
  rfl

theorem support_count_log_le (P : Finset (PrimeIdeal K)) (T : Finset (Finset (PrimeIdeal K)))
    (hs : T ⊆ P.powerset) {Y : ℝ} (hy : 0 < Y) (ht : ∀ s ∈ T, supportNorm s ≤ Y) :
    T.card * Real.log Y ≤ (1 + Module.finrank ℚ K * Real.log 4) * Y * primeProduct P := by
  have h : (T.card : ℝ) * Real.log Y ≤
      ∑ s ∈ T, (Y * (supportNorm s)⁻¹ + Real.log (supportNorm s)) := by
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro s _
    have hl := Real.log_le_sub_one_of_pos (div_pos hy (supportNorm_pos s))
    rw [Real.log_div hy.ne' (supportNorm_pos s).ne', div_eq_mul_inv] at hl
    linarith
  rw [sum_add_distrib, ← mul_sum] at h
  rw [add_mul, one_mul, add_mul]
  refine h.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ hy.le)
    (support_log_sum_le P T hs hy ht))
  rw [primeProduct_eq]
  exact sum_le_sum_of_subset_of_nonneg hs (fun s _ _ => (inv_pos.mpr (supportNorm_pos s)).le)

end B0198.Arithmetic
