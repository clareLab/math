module

public import B0198.Arithmetic.PrimeProductDegree

@[expose] public section

namespace B0198.Arithmetic

open NumberField Finset
open scoped Classical nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

noncomputable def coprimeHarmonic (s : Finset (PrimeIdeal K)) (Y : ℝ) :=
  ∑ I ∈ idealsUpTo K Y with ∀ p ∈ s, ¬ integralPrime p ∣ I, (idealNorm I)⁻¹

theorem coprimeHarmonic_insert (s : Finset (PrimeIdeal K)) (p : PrimeIdeal K)
    {Y : ℝ} (hy : 0 ≤ Y) : coprimeHarmonic s Y ≤
      (1 + (primeNorm p)⁻¹) ^ 2 * coprimeHarmonic (insert p s) Y := by
  let T := (idealsUpTo K Y).filter fun I => ∀ q ∈ s, ¬ integralPrime q ∣ I
  let A := T.filter (integralPrime p ∣ ·)
  have he : A ⊆ T.image (integralPrime p * ·) := by
    intro I h
    obtain ⟨hi, J, rfl⟩ := mem_filter.mp h
    obtain ⟨hj, hh⟩ := mem_filter.mp hi
    refine mem_image.mpr ⟨J, mem_filter.mpr ⟨(mem_idealsUpTo hy _).mpr ?_, ?_⟩, rfl⟩
    · exact (norm_le_of_dvd (dvd_mul_left _ _)).trans ((mem_idealsUpTo hy _).mp hj)
    exact fun q hq hd => hh q hq (hd.trans (dvd_mul_left _ _))
  have hl := sum_le_sum_of_subset_of_nonneg he (f := fun I => (idealNorm I)⁻¹)
    (fun I _ _ => (inv_pos.mpr (idealNorm_pos I)).le)
  rw [sum_image (mul_right_injective _).injOn] at hl
  simp only [idealNorm_mul, mul_inv, ← mul_sum] at hl
  have hh : coprimeHarmonic s Y ≤ (primeNorm p)⁻¹ * coprimeHarmonic s Y +
      coprimeHarmonic (insert p s) Y := by
    refine le_trans (le_of_eq ?_) (add_le_add hl le_rfl)
    have h := sum_filter_add_sum_filter_not T (integralPrime p ∣ ·) (fun I => (idealNorm I)⁻¹)
    refine h.symm.trans (congrArg (_ + ·) ?_)
    unfold T coprimeHarmonic
    rw [filter_filter]
    simp only [forall_mem_insert, and_comm]
  have hq := primeNorm_two_le p
  have hq' := primeNorm_pos p
  have hu : 0 ≤ coprimeHarmonic s Y := sum_nonneg fun I _ => (inv_pos.mpr (idealNorm_pos I)).le
  have ht : 1 ≤ (1 + (primeNorm p)⁻¹) ^ 2 * (1 - (primeNorm p)⁻¹) := by
    field_simp
    nlinarith
  refine (le_mul_of_one_le_left hu ht).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  linarith

theorem coprimeHarmonic_bound (s t : Finset (PrimeIdeal K)) {Y : ℝ} (hy : 0 ≤ Y) :
    coprimeHarmonic t Y ≤ primeProduct s ^ 2 * coprimeHarmonic (s ∪ t) Y := by
  induction s using Finset.induction_on generalizing t with
  | empty => simp [primeProduct]
  | @insert p s hp ih =>
    refine (coprimeHarmonic_insert t p hy).trans
      ((mul_le_mul_of_nonneg_left (ih (insert p t)) (sq_nonneg _)).trans_eq ?_)
    rw [← mul_assoc, ← mul_pow, primeProduct, primeProduct, prod_insert hp,
      union_insert, insert_union]

end B0198.Arithmetic
