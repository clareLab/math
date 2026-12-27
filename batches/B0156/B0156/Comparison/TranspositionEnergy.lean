module

public import B0156.Comparison.KronStep

@[expose] public section

namespace B0156

open Matrix Equiv Finset
open scoped MatrixOrder ComplexOrder

variable {n : ℕ}

section Norm

variable {α : Type*} [Fintype α]

noncomputable def euclideanNorm (f : α → ℂ) : ℝ := Real.sqrt (∑ a, Complex.normSq (f a))

lemma euclideanNorm_nonneg (f : α → ℂ) : 0 ≤ euclideanNorm f := Real.sqrt_nonneg _

lemma euclideanNorm_sq (f : α → ℂ) :
    euclideanNorm f ^ 2 = ∑ a, Complex.normSq (f a) :=
  Real.sq_sqrt (sum_nonneg fun _ _ => Complex.normSq_nonneg _)

lemma sum_norm_mul_norm_le (f g : α → ℂ) :
    ∑ a, ‖f a‖ * ‖g a‖ ≤ euclideanNorm f * euclideanNorm g := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt univ (fun a => ‖f a‖) (fun a => ‖g a‖)
  have e : ∀ h : α → ℂ, ∑ a, ‖h a‖ ^ 2 = ∑ a, Complex.normSq (h a) := fun h =>
    sum_congr rfl fun a _ => (Complex.normSq_eq_norm_sq (h a)).symm
  rw [e, e] at h
  exact h

lemma euclideanNorm_add_le (f g : α → ℂ) :
    euclideanNorm (f + g) ≤ euclideanNorm f + euclideanNorm g := by
  have hpq : 0 ≤ euclideanNorm f + euclideanNorm g :=
    add_nonneg (euclideanNorm_nonneg f) (euclideanNorm_nonneg g)
  refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq hpq)
  rw [add_sq, euclideanNorm_sq, euclideanNorm_sq]
  have h1 : ∀ a, Complex.normSq ((f + g) a) ≤
      Complex.normSq (f a) + Complex.normSq (g a) + 2 * (‖f a‖ * ‖g a‖) := by
    intro a
    rw [Pi.add_apply, Complex.normSq_add]
    have : (f a * (starRingEnd ℂ) (g a)).re ≤ ‖f a‖ * ‖g a‖ := by
      refine (Complex.re_le_norm _).trans (le_of_eq ?_)
      rw [norm_mul, Complex.norm_conj]
    linarith
  have h2 := sum_norm_mul_norm_le f g
  calc ∑ a, Complex.normSq ((f + g) a) ≤
        ∑ a, (Complex.normSq (f a) + Complex.normSq (g a) + 2 * (‖f a‖ * ‖g a‖)) :=
          sum_le_sum fun a _ => h1 a
    _ = ∑ a, Complex.normSq (f a) + 2 * ∑ a, ‖f a‖ * ‖g a‖ + ∑ a, Complex.normSq (g a) := by
          rw [sum_add_distrib, sum_add_distrib, ← mul_sum]
          ring
    _ ≤ _ := by linarith

lemma euclideanNorm_comp_equiv (f : α → ℂ) (e : α ≃ α) :
    euclideanNorm (fun a => f (e a)) = euclideanNorm f := by
  unfold euclideanNorm
  rw [Equiv.sum_comp e (fun a => Complex.normSq (f a))]

end Norm

lemma permOperator_mulVec (σ : Perm (Fin n)) (ψ : Config n → ℂ) (U : Config n) :
    (permOperator σ *ᵥ ψ) U = ψ (σ⁻¹.finsetCongr U) := by
  have hU : U = σ.finsetCongr (σ⁻¹.finsetCongr U) := by
    rw [← finsetCongr_mul, mul_inv_cancel, finsetCongr_one]
  simp only [mulVec, dotProduct]
  rw [Finset.sum_eq_single (σ⁻¹.finsetCongr U)]
  · rw [permOperator_apply, ite_eq_left hU, one_mul]
  · intro V _ hV
    have h : ¬ U = σ.finsetCongr V := by
      intro h
      apply hV
      rw [h, ← finsetCongr_mul, inv_mul_cancel, finsetCongr_one]
    rw [permOperator_apply, ite_eq_right h, zero_mul]
  · intro h
    exact absurd (mem_univ _) h

noncomputable def transpositionEnergy (ψ : Config n → ℂ) (x y : Fin n) : ℝ :=
  expectation (1 - permOperator (swap x y)) ψ

noncomputable def swapDifference (ψ : Config n → ℂ) (x y : Fin n) : Config n → ℂ :=
  fun U => ψ U - ψ ((swap x y).finsetCongr U)

lemma re_star_mul_self (a : ℂ) : (star a * a).re = Complex.normSq a := by
  rw [Complex.normSq_apply, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

lemma transpositionEnergy_eq (ψ : Config n → ℂ) (x y : Fin n) :
    transpositionEnergy ψ x y = euclideanNorm (swapDifference ψ x y) ^ 2 / 2 := by
  rw [euclideanNorm_sq]
  have e1 : transpositionEnergy ψ x y = ∑ U, (Complex.normSq (ψ U) -
      (star (ψ U) * ψ ((swap x y).finsetCongr U)).re) := by
    unfold transpositionEnergy expectation
    rw [sub_mulVec, one_mulVec, dotProduct_sub, Complex.sub_re]
    simp only [dotProduct, Pi.star_apply, permOperator_mulVec, swap_inv, Complex.re_sum]
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun U _ => ?_
    rw [re_star_mul_self]
  have e2 : ∑ U, Complex.normSq (ψ ((swap x y).finsetCongr U)) = ∑ U, Complex.normSq (ψ U) :=
    Equiv.sum_comp (swap x y).finsetCongr (fun U => Complex.normSq (ψ U))
  have e3 : ∀ U, Complex.normSq (swapDifference ψ x y U) = Complex.normSq (ψ U) +
      Complex.normSq (ψ ((swap x y).finsetCongr U)) -
        2 * (star (ψ U) * ψ ((swap x y).finsetCongr U)).re := by
    intro U
    simp only [swapDifference]
    rw [Complex.normSq_sub]
    simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  rw [e1, sum_congr rfl fun U _ => e3 U]
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, e2]
  ring

lemma transpositionEnergy_nonneg (ψ : Config n → ℂ) (x y : Fin n) :
    0 ≤ transpositionEnergy ψ x y := by
  rw [transpositionEnergy_eq]
  positivity

lemma transpositionEnergy_self (ψ : Config n → ℂ) (x : Fin n) :
    transpositionEnergy ψ x x = 0 := by
  rw [transpositionEnergy, permOperator_swap_self, sub_self, expectation_zero]

lemma transpositionEnergy_comm (ψ : Config n → ℂ) (x y : Fin n) :
    transpositionEnergy ψ x y = transpositionEnergy ψ y x := by
  rw [transpositionEnergy, transpositionEnergy, swap_comm]

lemma swap_eq_conj {x y z : Fin n} (hxy : x ≠ y) (hyz : y ≠ z) :
    swap x y = swap x z * swap z y * swap x z := by
  rw [swap_comm x z, swap_comm z y, swap_mul_swap_mul_swap hyz hxy.symm]

lemma euclideanNorm_swapDifference_le {x y z : Fin n} (hxy : x ≠ y) (hyz : y ≠ z)
    (ψ : Config n → ℂ) :
    euclideanNorm (swapDifference ψ x y) ≤
      2 * euclideanNorm (swapDifference ψ x z) + euclideanNorm (swapDifference ψ z y) := by
  have hcomp : ∀ U, (swap x y).finsetCongr U =
      (swap x z).finsetCongr ((swap z y).finsetCongr ((swap x z).finsetCongr U)) := by
    intro U
    rw [swap_eq_conj hxy hyz, finsetCongr_mul, finsetCongr_mul]
  have e : swapDifference ψ x y = swapDifference ψ x z +
      ((fun U => swapDifference ψ z y ((swap x z).finsetCongr U)) +
        fun U => swapDifference ψ x z ((swap z y).finsetCongr ((swap x z).finsetCongr U))) := by
    funext U
    simp only [swapDifference, Pi.add_apply, hcomp U]
    ring
  rw [e]
  refine (euclideanNorm_add_le _ _).trans ?_
  have h2 := euclideanNorm_add_le (fun U => swapDifference ψ z y ((swap x z).finsetCongr U))
    (fun U => swapDifference ψ x z ((swap z y).finsetCongr ((swap x z).finsetCongr U)))
  have h3 : euclideanNorm
      (fun U => swapDifference ψ x z ((swap z y).finsetCongr ((swap x z).finsetCongr U))) =
      euclideanNorm (swapDifference ψ x z) :=
    euclideanNorm_comp_equiv (swapDifference ψ x z)
      ((swap x z).finsetCongr.trans (swap z y).finsetCongr)
  rw [euclideanNorm_comp_equiv (swapDifference ψ z y) (swap x z).finsetCongr, h3] at h2
  linarith

noncomputable def transpositionDistance (ψ : Config n → ℂ) (x y : Fin n) : ℝ :=
  Real.sqrt (transpositionEnergy ψ x y)

lemma transpositionDistance_eq (ψ : Config n → ℂ) (x y : Fin n) :
    transpositionDistance ψ x y = euclideanNorm (swapDifference ψ x y) / Real.sqrt 2 := by
  rw [transpositionDistance, transpositionEnergy_eq,
    Real.sqrt_div (sq_nonneg (euclideanNorm (swapDifference ψ x y))) 2,
    Real.sqrt_sq (euclideanNorm_nonneg _)]

lemma transpositionDistance_nonneg (ψ : Config n → ℂ) (x y : Fin n) :
    0 ≤ transpositionDistance ψ x y :=
  Real.sqrt_nonneg _

lemma transpositionDistance_comm (ψ : Config n → ℂ) (x y : Fin n) :
    transpositionDistance ψ x y = transpositionDistance ψ y x := by
  rw [transpositionDistance, transpositionDistance, transpositionEnergy_comm]

lemma transpositionDistance_self (ψ : Config n → ℂ) (x : Fin n) :
    transpositionDistance ψ x x = 0 := by
  rw [transpositionDistance, transpositionEnergy_self, Real.sqrt_zero]

lemma transpositionDistance_sq (ψ : Config n → ℂ) (x y : Fin n) :
    transpositionDistance ψ x y ^ 2 = transpositionEnergy ψ x y :=
  Real.sq_sqrt (transpositionEnergy_nonneg ψ x y)

lemma transpositionDistance_le (ψ : Config n → ℂ) (x y z : Fin n) :
    transpositionDistance ψ x y ≤
      2 * transpositionDistance ψ x z + transpositionDistance ψ y z := by
  have hs : (0 : ℝ) < Real.sqrt 2 := by positivity
  by_cases hxy : x = y
  · rw [hxy, transpositionDistance_self]
    linarith [transpositionDistance_nonneg ψ y z]
  by_cases hxz : x = z
  · rw [hxz, transpositionDistance_self, transpositionDistance_comm ψ z y]
    linarith
  by_cases hyz : y = z
  · rw [hyz, transpositionDistance_self]
    linarith [transpositionDistance_nonneg ψ x z]
  have h := euclideanNorm_swapDifference_le hxy hyz ψ
  have h' : euclideanNorm (swapDifference ψ x y) / Real.sqrt 2 ≤
      (2 * euclideanNorm (swapDifference ψ x z) + euclideanNorm (swapDifference ψ z y)) /
        Real.sqrt 2 :=
    (div_le_div_iff_of_pos_right hs).mpr h
  rw [transpositionDistance_eq, transpositionDistance_eq, transpositionDistance_comm ψ y z,
    transpositionDistance_eq]
  rw [add_div, mul_div_assoc] at h'
  exact h'

end B0156
