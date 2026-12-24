module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

namespace B0092

open Finset

theorem sum_cube_succ {M : Type*} [AddCommMonoid M] {n : ℕ} (F : (Fin (n + 1) → Bool) → M) :
    ∑ x, F x = ∑ x : Fin n → Bool, (F (Fin.cons true x) + F (Fin.cons false x)) := by
  rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool,
    ← sum_add_distrib]
  rfl

theorem sum_exp_le_cube {n : ℕ} (f : (Fin n → Bool) → ℝ)
    (hf : ∀ x i b, |f (Function.update x i b) - f x| ≤ 1) (μ : ℝ) :
    ∑ x, Real.exp (μ * (f x - (∑ y, f y) / 2 ^ n)) ≤ 2 ^ n * Real.exp (μ ^ 2 * n / 8) := by
  induction n with
  | zero => simp
  | succ n ih =>
    set g : (Fin n → Bool) → ℝ := fun x => (f (Fin.cons true x) + f (Fin.cons false x)) / 2
      with hg
    have hgb : ∀ x i b, |g (Function.update x i b) - g x| ≤ 1 := by
      intro x i b
      have h1 := hf (Fin.cons true x) i.succ b
      have h2 := hf (Fin.cons false x) i.succ b
      rw [← Fin.cons_update] at h1 h2
      simp only [hg]
      rw [show (f (Fin.cons true (Function.update x i b)) +
          f (Fin.cons false (Function.update x i b))) / 2 -
          (f (Fin.cons true x) + f (Fin.cons false x)) / 2 =
          ((f (Fin.cons true (Function.update x i b)) - f (Fin.cons true x)) +
          (f (Fin.cons false (Function.update x i b)) - f (Fin.cons false x))) / 2 by ring,
        abs_div, abs_two]
      have := abs_add_le (f (Fin.cons true (Function.update x i b)) - f (Fin.cons true x))
        (f (Fin.cons false (Function.update x i b)) - f (Fin.cons false x))
      rw [div_le_one two_pos]
      linarith
    have hsg : ∑ y, g y = (∑ x, (f (Fin.cons true x) + f (Fin.cons false x))) / 2 := by
      rw [Finset.sum_div]
    have hmean : (∑ y, f y) / 2 ^ (n + 1) = (∑ y, g y) / 2 ^ n := by
      rw [sum_cube_succ, hsg, pow_succ]
      ring
    have hd : ∀ x, |f (Fin.cons true x) - f (Fin.cons false x)| ≤ 1 := by
      intro x
      have := hf (Fin.cons false x) 0 true
      rwa [Fin.update_cons_zero] at this
    set m := (∑ y, g y) / 2 ^ n with hm
    have hterm : ∀ x, Real.exp (μ * (f (Fin.cons true x) - m)) +
        Real.exp (μ * (f (Fin.cons false x) - m)) ≤
          2 * Real.exp (μ ^ 2 / 8) * Real.exp (μ * (g x - m)) := by
      intro x
      set d := f (Fin.cons true x) - f (Fin.cons false x) with hdd
      have e1 : μ * (f (Fin.cons true x) - m) = μ * (g x - m) + μ * d / 2 := by
        simp only [hg, hdd]
        ring
      have e2 : μ * (f (Fin.cons false x) - m) = μ * (g x - m) + -(μ * d / 2) := by
        simp only [hg, hdd]
        ring
      rw [e1, e2, Real.exp_add, Real.exp_add, ← mul_add]
      have hc : Real.exp (μ * d / 2) + Real.exp (-(μ * d / 2)) ≤ 2 * Real.exp (μ ^ 2 / 8) := by
        have h1 := Real.cosh_le_exp_half_sq (μ * d / 2)
        rw [Real.cosh_eq] at h1
        have hd2 : d ^ 2 ≤ 1 := by
          rw [sq_le_one_iff_abs_le_one]
          exact hd x
        have h3 : (μ * d / 2) ^ 2 / 2 ≤ μ ^ 2 / 8 := by
          have : (μ * d / 2) ^ 2 / 2 = μ ^ 2 * d ^ 2 / 8 := by ring
          rw [this]
          have := mul_le_mul_of_nonneg_left hd2 (sq_nonneg μ)
          linarith
        have h4 := Real.exp_le_exp.mpr h3
        linarith
      have hpos := Real.exp_pos (μ * (g x - m))
      have := mul_le_mul_of_nonneg_left hc hpos.le
      linarith
    rw [hmean, sum_cube_succ]
    calc ∑ x : Fin n → Bool, (Real.exp (μ * (f (Fin.cons true x) - m)) +
          Real.exp (μ * (f (Fin.cons false x) - m)))
        ≤ ∑ x : Fin n → Bool, 2 * Real.exp (μ ^ 2 / 8) * Real.exp (μ * (g x - m)) :=
          sum_le_sum fun x _ => hterm x
      _ = 2 * Real.exp (μ ^ 2 / 8) * ∑ x : Fin n → Bool, Real.exp (μ * (g x - m)) := by
          rw [mul_sum]
      _ ≤ 2 * Real.exp (μ ^ 2 / 8) * (2 ^ n * Real.exp (μ ^ 2 * n / 8)) := by
          gcongr
          exact ih g hgb
      _ = 2 ^ (n + 1) * Real.exp (μ ^ 2 * ((n + 1 : ℕ) : ℝ) / 8) := by
          rw [show μ ^ 2 * ((n + 1 : ℕ) : ℝ) / 8 = μ ^ 2 / 8 + μ ^ 2 * n / 8 by push_cast; ring,
            Real.exp_add, pow_succ]
          ring

theorem card_le_cube_lower_tail {n : ℕ} (f : (Fin n → Bool) → ℝ)
    (hf : ∀ x i b, |f (Function.update x i b) - f x| ≤ 1) (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) :
    ((univ.filter fun x => f x ≤ (∑ y, f y) / 2 ^ n - t).card : ℝ) ≤
      2 ^ n * Real.exp (-2 * t ^ 2 / n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set m := (∑ y, f y) / 2 ^ n with hm
  set μ : ℝ := -(4 * t / n) with hμ
  have hμ0 : μ ≤ 0 := by
    rw [hμ, neg_nonpos]
    positivity
  have hmgf := sum_exp_le_cube f hf μ
  have hlow : ∀ x ∈ univ.filter fun x => f x ≤ m - t,
      Real.exp (4 * t ^ 2 / n) ≤ Real.exp (μ * (f x - m)) := by
    intro x hx
    rw [mem_filter] at hx
    apply Real.exp_le_exp.mpr
    have h1 : f x - m ≤ -t := by linarith [hx.2]
    have h2 := mul_le_mul_of_nonpos_left h1 hμ0
    have h3 : μ * -t = 4 * t ^ 2 / n := by
      rw [hμ]
      ring
    linarith
  have hsum := sum_le_sum hlow
  rw [sum_const, nsmul_eq_mul] at hsum
  have hsub : ∑ x ∈ univ.filter (fun x => f x ≤ m - t), Real.exp (μ * (f x - m)) ≤
      ∑ x, Real.exp (μ * (f x - m)) :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => (Real.exp_pos _).le
  have hμsq : μ ^ 2 * n / 8 = 2 * t ^ 2 / n := by
    rw [hμ]
    field_simp
    ring
  rw [hμsq] at hmgf
  have hkey : ((univ.filter fun x => f x ≤ m - t).card : ℝ) * Real.exp (4 * t ^ 2 / n) ≤
      2 ^ n * Real.exp (2 * t ^ 2 / n) := by linarith
  have hexp : Real.exp (-2 * t ^ 2 / n) * Real.exp (4 * t ^ 2 / n) =
      Real.exp (2 * t ^ 2 / n) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hpos := Real.exp_pos (4 * t ^ 2 / n)
  rw [← hexp, ← mul_assoc] at hkey
  exact le_of_mul_le_mul_right hkey hpos

end B0092
