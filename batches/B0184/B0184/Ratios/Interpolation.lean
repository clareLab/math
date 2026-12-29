module

public import B0184.Ratios.Convexity
public import Mathlib.Analysis.Complex.Hadamard

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

variable {A B : Type} [Fintype A] [Fintype B] {P : Table A B}

namespace Ratios



open Complex.HadamardThreeLines

def analyticPower (x : ℝ) (z : ℂ) := (x : ℂ) *
  Complex.exp ((log |x| : ℂ) * (1 / 2 - 3 / 4 * z))

theorem analyticPower_norm (x : ℝ) (z : ℂ) :
    ‖analyticPower x z‖ = |x| * exp (log |x| * (1 / 2 - 3 / 4 * z.re)) := by
  rw [analyticPower, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
  congr 2
  norm_num [Complex.mul_re, Complex.sub_re, div_eq_mul_inv]

theorem analyticPower_zero {z : ℂ} (hz : z.re = 0) (x : ℝ) :
    ‖analyticPower x z‖ = |x| ^ (3 / 2 : ℝ) := by
  rw [analyticPower_norm, hz]
  by_cases hx : x = 0
  · subst x
    norm_num
  have hp := abs_pos.mpr hx
  rw [Real.rpow_def_of_pos hp]
  conv_lhs => lhs; rw [← Real.exp_log hp]
  rw [← Real.exp_add]
  congr 1
  ring

theorem analyticPower_one {z : ℂ} (hz : z.re = 1) (x : ℝ) :
    ‖analyticPower x z‖ ^ 2 = |x| ^ (3 / 2 : ℝ) := by
  rw [analyticPower_norm, hz]
  by_cases hx : x = 0
  · subst x
    norm_num
  have hp := abs_pos.mpr hx
  rw [Real.rpow_def_of_pos hp]
  conv_lhs => arg 1; lhs; rw [← Real.exp_log hp]
  rw [← Real.exp_add, ← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem analyticPower_bound {z : ℂ} (hz : z ∈ verticalClosedStrip 0 1) (x : ℝ) :
    ‖analyticPower x z‖ ≤ |x| * exp |(log |x|)| := by
  rw [analyticPower_norm]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [Real.exp_le_exp]
  have h : |1 / 2 - 3 / 4 * z.re| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [hz.1, hz.2]
  exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) h)

def form (S : A → B → ℝ) (f : A → ℝ) (g : B → ℝ) :=
  ∑ i, ∑ j, S i j * f i * g j

theorem form_l1 {S : A → B → ℝ} (h : ∀ i j, |S i j| ≤ 1) (f : A → ℂ) (g : B → ℂ) :
    ‖complexForm S f g‖ ≤ (∑ i, ‖f i‖) * ∑ j, ‖g j‖ := by
  rw [complexForm, sum_mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ =>
    (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_))
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left (norm_nonneg _) (h i j)) (norm_nonneg _)

theorem interpolate {S : A → B → ℝ} {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ i j, |S i j| ≤ 1) (hS : SpectralBound S s) (f : A → ℝ) (g : B → ℝ) :
    |form S f g| ^ 3 ≤ s * moment f ^ 2 * moment g ^ 2 := by
  let F := fun z => complexForm S (fun i => analyticPower (f i) z)
    (fun j => analyticPower (g j) z)
  have hd : Differentiable ℂ F := by unfold F complexForm analyticPower; fun_prop
  have hb : BddAbove ((norm ∘ F) '' verticalClosedStrip 0 1) := by
    refine ⟨(∑ i, |f i| * exp |(log |f i|)|) * ∑ j, |g j| * exp |(log |g j|)|, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    refine (form_l1 h _ _).trans (mul_le_mul (sum_le_sum fun i _ => analyticPower_bound hz _)
      (sum_le_sum fun j _ => analyticPower_bound hz _) ?_ ?_) <;> positivity
  have h0 : ∀ z ∈ Complex.re ⁻¹' ({0} : Set ℝ), ‖F z‖ ≤ moment f * moment g := by
    intro z hz
    unfold F
    exact (form_l1 h _ _).trans_eq (by simp only [analyticPower_zero (z := z) hz, moment])
  have h1 : ∀ z ∈ Complex.re ⁻¹' ({1} : Set ℝ),
      ‖F z‖ ≤ √(s * moment f * moment g) := by
    intro z hz
    apply Real.le_sqrt_of_sq_le
    unfold F
    exact (hS _ _).trans_eq (by simp only [analyticPower_one (z := z) hz, moment])
  have hz : (2 / 3 : ℂ) ∈ verticalClosedStrip 0 1 := by
    norm_num [verticalClosedStrip, div_eq_mul_inv]
  have hx := norm_le_interp_of_mem_verticalClosedStrip₀₁' F hz hd.diffContOnCl hb h0 h1
  have he : F (2 / 3) = (form S f g : ℂ) := by
    have e : ∀ x, analyticPower x (2 / 3) = (x : ℂ) := by
      intro x
      rw [analyticPower, show (1 / 2 - 3 / 4 * (2 / 3) : ℂ) = 0 by ring]
      simp
    simp [F, complexForm, form, e]
  rw [he, Complex.norm_real, Real.norm_eq_abs, show (2 / 3 : ℂ).re = 2 / 3 by
    norm_num [div_eq_mul_inv]] at hx
  have hf : 0 ≤ moment f := by unfold moment; positivity
  have hg : 0 ≤ moment g := by unfold moment; positivity
  refine (pow_le_pow_left₀ (abs_nonneg _) hx 3).trans_eq ?_
  rw [mul_pow, ← Real.rpow_mul_natCast (mul_nonneg hf hg),
    ← Real.rpow_mul_natCast (Real.sqrt_nonneg _)]
  norm_num [Real.sq_sqrt (by positivity : 0 ≤ s * moment f * moment g)]
  ring

end Ratios

end B0184
