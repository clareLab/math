module

public import B0198.Arithmetic.SmoothSum

public section

namespace B0198.Arithmetic

open scoped Classical
open RayCharacter

variable {K : Type*} [Field K] [NumberField K]

theorem negative_sum_le (χ ψ : RayCharacter K) (P : PrimeIdeal K → Prop)
    (hχ : ∀ p : PrimeIdeal K, χ.value p.asIdeal = -1 → P p)
    (hψ : ∀ p : PrimeIdeal K, ψ.value p.asIdeal = -1 → P p)
    (hprod : ∀ p : PrimeIdeal K, (χ.product ψ).value p.asIdeal = -1 → P p) (Y : ℝ) :
    reciprocalSum (fun p : PrimeIdeal K => χ.value p.asIdeal = -1) Y +
      reciprocalSum (fun p : PrimeIdeal K => ψ.value p.asIdeal = -1) Y +
      reciprocalSum (fun p : PrimeIdeal K => (χ.product ψ).value p.asIdeal = -1) Y ≤
        2 * reciprocalSum P Y := by
  simp only [reciprocalSum, Finset.sum_filter, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p _
  have hn : 0 ≤ (primeNorm p)⁻¹ := by unfold primeNorm; positivity
  by_cases hp : P p
  · rw [ite_eq_left hp]
    by_cases h : χ.value p.asIdeal = -1
    · rw [ite_eq_left h]
      by_cases h' : ψ.value p.asIdeal = -1
      · have he : (χ.product ψ).value p.asIdeal ≠ -1 := by
          change χ.value p.asIdeal * ψ.value p.asIdeal ≠ -1
          rw [h, h']
          norm_num
        rw [ite_eq_left h', ite_eq_right he, add_zero, two_mul]
      · rw [ite_eq_right h', add_zero, two_mul]
        exact add_le_add le_rfl (by split <;> first | exact le_rfl | exact hn)
    · rw [ite_eq_right h, zero_add, two_mul]
      exact add_le_add (by split <;> first | exact le_rfl | exact hn)
        (by split <;> first | exact le_rfl | exact hn)
  · rw [ite_eq_right hp, ite_eq_right (mt (hχ p) hp), ite_eq_right (mt (hψ p) hp),
      ite_eq_right (mt (hprod p) hp)]
    simp

theorem not_distinct_of_negative_sum (χ ψ : RayCharacter K)
    (hχ : χ.Nonprincipal) (hψ : ψ.Nonprincipal) (qχ : χ.Quadratic) (qψ : ψ.Quadratic)
    (P : PrimeIdeal K → Prop) (Y : ℝ)
    (h : ∀ p : PrimeIdeal K, ¬ P p →
      χ.value p.asIdeal ≠ -1 ∧ ψ.value p.asIdeal ≠ -1 ∧
        (χ.product ψ).value p.asIdeal ≠ -1)
    (lower : ∀ θ ∈ ({χ, ψ, χ.product ψ} : Finset (RayCharacter K)),
      θ.Nonprincipal → θ.Quadratic →
        2 * reciprocalSum P Y <
          3 * reciprocalSum (fun p : PrimeIdeal K => θ.value p.asIdeal = -1) Y) :
    ¬ χ.Distinct ψ := by
  intro hne
  have he := negative_sum_le χ ψ P
    (fun p hp => Classical.byContradiction fun hn => (h p hn).1 hp)
    (fun p hp => Classical.byContradiction fun hn => (h p hn).2.1 hp)
    (fun p hp => Classical.byContradiction fun hn => (h p hn).2.2 hp) Y
  have ha := lower χ (by simp) hχ qχ
  have hb := lower ψ (by simp) hψ qψ
  have hc := lower (χ.product ψ) (by simp) (product_nonprincipal hne qψ)
    (product_quadratic qχ qψ)
  linarith

end B0198.Arithmetic
