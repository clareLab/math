module

public import B0123.VanDerCorput
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

noncomputable section

namespace B0123

open Complex Set MeasureTheory intervalIntegral Finset
open scoped Nat

variable {v v' v'' : ℝ → ℝ} {a b r : ℝ}

theorem norm_integral_exp_chirp_le (ξ : ℝ) (hab : a ≤ b) (hr : 0 < r)
    (hv : ∀ x, HasDerivAt v (v' x) x) (hv' : ∀ x, HasDerivAt v' (v'' x) x) (hc : Continuous v'')
    (hr' : ∀ x ∈ Icc a b, r ≤ 2 * v'' x) :
    ‖∫ x in a..b, cexp ((ξ * x : ℝ) * I) * cexp ((2 * v x : ℝ) * I)‖ ≤ 6 / √r := by
  have h := norm_integral_exp_le_of_deriv2_ge (f := fun x => ξ * x + 2 * v x)
    (f' := fun x => ξ + 2 * v' x) (f'' := fun x => 2 * v'' x) hab hr
    (fun x => by
      have h1 := ((hasDerivAt_id x).const_mul ξ).add ((hv x).const_mul 2)
      rw [mul_one] at h1
      exact h1)
    (fun x => ((hv' x).const_mul 2).const_add ξ)
    (continuous_const.mul hc) hr'
  have he : (fun x : ℝ => cexp ((ξ * x : ℝ) * I) * cexp ((2 * v x : ℝ) * I)) =
      fun x => cexp (((ξ * x + 2 * v x : ℝ) : ℂ) * I) := by
    funext x
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [he]
  exact h

theorem norm_integral_sum_mul_le {ι : Type*} (s : Finset ι) (β : ι → ℂ) (ξ : ι → ℝ)
    (hab : a ≤ b) (hr : 0 < r) (hv : ∀ x, HasDerivAt v (v' x) x)
    (hv' : ∀ x, HasDerivAt v' (v'' x) x) (hc : Continuous v'')
    (hr' : ∀ x ∈ Icc a b, r ≤ 2 * v'' x) :
    ‖∫ x in a..b, (∑ i ∈ s, β i * cexp ((ξ i * x : ℝ) * I)) * cexp ((2 * v x : ℝ) * I)‖ ≤
      (∑ i ∈ s, ‖β i‖) * (6 / √r) := by
  have hcv : Continuous v := continuous_iff_continuousAt.mpr fun x => (hv x).continuousAt
  simp_rw [Finset.sum_mul]
  rw [intervalIntegral.integral_finsetSum (fun i _ => by
    apply Continuous.intervalIntegrable
    fun_prop)]
  refine (norm_sum_le _ _).trans ?_
  gcongr with i
  simp_rw [mul_assoc]
  rw [intervalIntegral.integral_const_mul, norm_mul]
  gcongr
  exact norm_integral_exp_chirp_le (ξ i) hab hr hv hv' hc hr'

theorem norm_integral_pow_mul_le {ι : Type*} (s : Finset ι) (β : ι → ℂ) (ξ : ι → ℝ)
    (hab : a ≤ b) (hr : 0 < r) (hv : ∀ x, HasDerivAt v (v' x) x)
    (hv' : ∀ x, HasDerivAt v' (v'' x) x) (hc : Continuous v'')
    (hr' : ∀ x ∈ Icc a b, r ≤ 2 * v'' x) (j : ℕ) :
    ‖∫ x in a..b, (∑ i ∈ s, β i * cexp ((ξ i * x : ℝ) * I)) ^ j * cexp ((2 * v x : ℝ) * I)‖ ≤
      (∑ i ∈ s, ‖β i‖) ^ j * (6 / √r) := by
  have hpow : ∀ x : ℝ, (∑ i ∈ s, β i * cexp ((ξ i * x : ℝ) * I)) ^ j =
      ∑ p ∈ Fintype.piFinset fun _ : Fin j => s,
        (∏ k, β (p k)) * cexp (((∑ k, ξ (p k)) * x : ℝ) * I) := by
    intro x
    rw [Finset.sum_pow']
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.prod_mul_distrib, ← Complex.exp_sum]
    congr 2
    push_cast
    simp [Finset.sum_mul]
  have hn : (∑ i ∈ s, ‖β i‖) ^ j =
      ∑ p ∈ Fintype.piFinset fun _ : Fin j => s, ‖∏ k, β (p k)‖ := by
    rw [Finset.sum_pow']
    simp [norm_prod]
  simp_rw [hpow]
  rw [hn]
  exact norm_integral_sum_mul_le _ _ _ hab hr hv hv' hc hr'

theorem norm_integral_exp_sum_mul_le {ι : Type*} (s : Finset ι) (β : ι → ℂ) (ξ : ι → ℝ)
    (hab : a ≤ b) (hr : 0 < r) (hv : ∀ x, HasDerivAt v (v' x) x)
    (hv' : ∀ x, HasDerivAt v' (v'' x) x) (hc : Continuous v'')
    (hr' : ∀ x ∈ Icc a b, r ≤ 2 * v'' x) :
    ‖∫ x in a..b, cexp (∑ i ∈ s, β i * cexp ((ξ i * x : ℝ) * I)) * cexp ((2 * v x : ℝ) * I)‖ ≤
      Real.exp (∑ i ∈ s, ‖β i‖) * (6 / √r) := by
  set W := ∑ i ∈ s, ‖β i‖ with hW
  set Q : ℝ → ℂ := fun x => ∑ i ∈ s, β i * cexp ((ξ i * x : ℝ) * I) with hQ
  set E : ℝ → ℂ := fun x => cexp ((2 * v x : ℝ) * I) with hE
  have hcv : Continuous v := continuous_iff_continuousAt.mpr fun x => (hv x).continuousAt
  have hQc : Continuous Q := by
    rw [hQ]
    fun_prop
  have hEc : Continuous E := by
    rw [hE]
    fun_prop
  have hQn : ∀ x, ‖Q x‖ ≤ W := fun x => (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl
    fun i _ => by rw [norm_mul, norm_exp_ofReal_mul_I, mul_one]))
  have hEn : ∀ x, ‖E x‖ = 1 := fun x => norm_exp_ofReal_mul_I _
  have hW0 : HasSum (fun j : ℕ => W ^ j / j !) (Real.exp W) := by
    have := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) W
    rwa [← Real.exp_eq_exp_ℝ] at this
  have hsum := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
    (a := a) (b := b) (F := fun j x => Q x ^ j / (j ! : ℂ) * E x)
    (f := fun x => cexp (Q x) * E x) (fun j _ => W ^ j / j !)
    (fun j => (by fun_prop : Continuous fun x => Q x ^ j / (j ! : ℂ) * E x).aestronglyMeasurable)
    (fun j => Filter.Eventually.of_forall fun x _ => by
      rw [norm_mul, norm_div, norm_pow, hEn x, mul_one, Complex.norm_natCast]
      gcongr
      exact hQn x)
    (Filter.Eventually.of_forall fun x _ => hW0.summable)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun x _ => by
      have := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℂ) (Q x)
      rw [← Complex.exp_eq_exp_ℂ] at this
      exact this.mul_right (E x))
  have hg : HasSum (fun j : ℕ => W ^ j / j ! * (6 / √r)) (Real.exp W * (6 / √r)) :=
    hW0.mul_right _
  refine hsum.norm_le_of_bounded hg fun j => ?_
  have h := norm_integral_pow_mul_le s β ξ hab hr hv hv' hc hr' j
  have hj : (0 : ℝ) < j ! := by exact_mod_cast Nat.factorial_pos j
  calc ‖∫ x in a..b, Q x ^ j / (j ! : ℂ) * E x‖ = ‖∫ x in a..b, Q x ^ j * E x‖ / j ! := by
        rw [show (fun x => Q x ^ j / (j ! : ℂ) * E x) = fun x => (j ! : ℂ)⁻¹ * (Q x ^ j * E x)
          by funext x; ring]
        rw [intervalIntegral.integral_const_mul, norm_mul, norm_inv, Complex.norm_natCast]
        ring
    _ ≤ W ^ j * (6 / √r) / j ! := by gcongr
    _ = W ^ j / j ! * (6 / √r) := by ring

end B0123
