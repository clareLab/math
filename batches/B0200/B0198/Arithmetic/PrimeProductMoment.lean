module

public import B0198.Arithmetic.PrimeLogSum
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

@[expose] public section

namespace B0198.Arithmetic

open Finset NumberField
open scoped Classical

variable {K : Type*} [Field K] [NumberField K]

noncomputable def primeLogMoment (s : Finset (PrimeIdeal K)) :=
  ∑ t ∈ s.powerset, (idealNorm (supportIdeal t))⁻¹ * Real.log (idealNorm (supportIdeal t))

theorem primeLogMoment_insert {p : PrimeIdeal K} {s : Finset (PrimeIdeal K)} (hp : p ∉ s) :
    primeLogMoment (insert p s) = (1 + (primeNorm p)⁻¹) * primeLogMoment s +
      Real.log (primeNorm p) / primeNorm p * primeProduct s := by
  let f (t : Finset (PrimeIdeal K)) := idealNorm (supportIdeal t)
  have he (t) (ht : t ∈ s.powerset) :
      (f (insert p t))⁻¹ * Real.log (f (insert p t)) =
        (primeNorm p)⁻¹ * ((f t)⁻¹ * Real.log (f t)) +
        Real.log (primeNorm p) / primeNorm p * (f t)⁻¹ := by
    have hn : p ∉ t := fun h => hp (mem_powerset.mp ht h)
    have h : f (insert p t) = primeNorm p * f t := by
      simp only [f, norm_supportIdeal, prod_insert hn]
    rw [h, Real.log_mul (primeNorm_pos p).ne' (idealNorm_pos (supportIdeal t)).ne', mul_inv]
    ring
  rw [primeLogMoment, sum_powerset_insert hp, sum_congr rfl he, sum_add_distrib,
    ← mul_sum, ← mul_sum, primeProduct_eq, add_mul, one_mul, add_assoc]
  rfl

theorem primeProduct_pos (s : Finset (PrimeIdeal K)) : 0 < primeProduct s :=
  prod_pos fun p _ => add_pos one_pos (inv_pos.mpr (primeNorm_pos p))

theorem primeLogMoment_le (s : Finset (PrimeIdeal K)) :
    primeLogMoment s ≤ primeProduct s * ∑ p ∈ s, Real.log (primeNorm p) / primeNorm p := by
  induction s using Finset.induction_on with
  | empty => simp [primeLogMoment, norm_supportIdeal]
  | @insert p s hp ih =>
    rw [primeLogMoment_insert hp, sum_insert hp, mul_add, add_comm (_ * (_ / _)),
      show primeProduct (insert p s) = (1 + (primeNorm p)⁻¹) * primeProduct s
        from prod_insert hp, mul_assoc]
    have hn := primeNorm_pos p
    have hl := primeLog_nonneg p
    have hs := primeProduct_pos s
    apply add_le_add (mul_le_mul_of_nonneg_left ih (by positivity))
    rw [mul_comm (Real.log _ / _)]
    gcongr
    exact le_mul_of_one_le_left hs.le (le_add_of_nonneg_right (by positivity))

theorem small_product_sum_le (s : Finset (PrimeIdeal K)) (X : ℝ) (hx : 1 ≤ X) :
    ∑ t ∈ s.powerset with idealNorm (supportIdeal t) ≤ X, (idealNorm (supportIdeal t))⁻¹ ≤
      idealHarmonic (fun _ : IntegralIdeal K => True) ⌊X⌋₊ := by
  let t := s.powerset.filter fun u => idealNorm (supportIdeal u) ≤ X
  have he : t.image supportIdeal ⊆ idealSublevel (fun _ => True) ⌊X⌋₊ := by
    intro I hi
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hi
    exact (mem_idealSublevel _ _ _).mpr ⟨(Nat.le_floor_iff
      (zero_le_one.trans hx)).mpr (mem_filter.mp hu).2, trivial⟩
  have h := sum_le_sum_of_subset_of_nonneg (f := fun I => (idealNorm I)⁻¹) he
    (fun I _ _ => (inv_pos.mpr (idealNorm_pos I)).le)
  rw [sum_image supportIdeal_injective.injOn] at h
  exact h

end B0198.Arithmetic
