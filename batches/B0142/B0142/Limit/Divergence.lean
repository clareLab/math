module

public import B0142.OneDim.Taylor
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

namespace B0142

open Real Set InformationTheory

theorem le_of_hasDerivAt_nonneg {g g' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ x ∈ Icc a b, HasDerivAt g (g' x) x) (hpos : ∀ x ∈ Ioo a b, 0 ≤ g' x) :
    g a ≤ g b := by
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
    (by
      rw [interior_Icc]
      exact fun x hx ↦ (hd x (Ioo_subset_Icc_self hx)).differentiableAt.differentiableWithinAt)
    (by
      rw [interior_Icc]
      intro x hx
      rw [(hd x (Ioo_subset_Icc_self hx)).deriv]
      exact hpos x hx)
  exact hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

theorem le_of_hasDerivAt_nonpos {g g' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ x ∈ Icc a b, HasDerivAt g (g' x) x) (hneg : ∀ x ∈ Ioo a b, g' x ≤ 0) :
    g b ≤ g a := by
  have h := le_of_hasDerivAt_nonneg (g := fun x ↦ -g x) (g' := fun x ↦ -g' x) hab
    (fun x hx ↦ (hd x hx).neg) (fun x hx ↦ by linarith [hneg x hx])
  linarith

theorem one_sub_inv_le_log {x : ℝ} (hx : 0 < x) : 1 - x⁻¹ ≤ log x := by
  have := log_le_sub_one_of_pos (inv_pos.2 hx)
  rw [log_inv] at this
  linarith

theorem sq_sub_one_div_four_le_of_le_two {s : ℝ} (hs : 0 < s) (hs2 : s ≤ 2) :
    (s - 1) ^ 2 / 4 ≤ s - 1 - log s := by
  set g : ℝ → ℝ := fun x ↦ x - 1 - log x - (x - 1) ^ 2 / 4
  set g' : ℝ → ℝ := fun x ↦ 1 - x⁻¹ - (x - 1) / 2
  have hd : ∀ x, 0 < x → HasDerivAt g (g' x) x := fun x hx ↦ by
    have := (((hasDerivAt_id' x).sub_const 1).sub (hasDerivAt_log hx.ne')).sub
      ((((hasDerivAt_id' x).sub_const 1).pow 2).div_const 4)
    refine this.congr_deriv ?_
    simp only [g']
    ring
  have hg1 : g 1 = 0 := by simp [g]
  have key : 0 ≤ g s := by
    rcases le_total 1 s with h1 | h1
    · rw [← hg1]
      refine le_of_hasDerivAt_nonneg h1 (fun x hx ↦ hd x (by linarith [hx.1])) fun x hx ↦ ?_
      have hx0 : 0 < x := by linarith [hx.1]
      have e : g' x = (x - 1) * (2 - x) / (2 * x) := by
        simp only [g']
        field_simp
      rw [e]
      exact div_nonneg (mul_nonneg (by linarith [hx.1]) (by linarith [hx.2])) (by positivity)
    · rw [← hg1]
      refine le_of_hasDerivAt_nonpos h1 (fun x hx ↦ hd x (by linarith [hx.1])) fun x hx ↦ ?_
      have hx0 : 0 < x := by linarith [hx.1]
      have e : g' x = (x - 1) * (2 - x) / (2 * x) := by
        simp only [g']
        field_simp
      rw [e]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith [hx.2]) (by linarith [hx.2])) (by positivity)
  simp only [g] at key
  linarith

theorem div_eight_le_of_two_le {s : ℝ} (hs : 2 ≤ s) : s / 8 ≤ s - 1 - log s := by
  set g : ℝ → ℝ := fun x ↦ 7 * x / 8 - 1 - log x
  have hd : ∀ x ∈ Icc 2 s, HasDerivAt g (7 / 8 - x⁻¹) x := fun x hx ↦ by
    have := (((hasDerivAt_id' x).const_mul 7).div_const 8 |>.sub_const 1).sub
      (hasDerivAt_log (by linarith [hx.1] : (0 : ℝ) < x).ne')
    refine this.congr_deriv ?_
    ring
  have h2 : 0 ≤ g 2 := by
    simp only [g]
    linarith [log_two_lt_d9]
  have h := le_of_hasDerivAt_nonneg hs hd fun x hx ↦ by
    have hx2 : 2 < x := hx.1
    have : x⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) hx2.le
    linarith
  simp only [g] at h h2
  linarith

theorem sq_sub_one_div_four_le_klFun {s : ℝ} (hs : 0 < s) (hs2 : s ≤ 2) :
    (s - 1) ^ 2 / 4 ≤ klFun s := by
  set g : ℝ → ℝ := fun x ↦ 1 + x * log x - x - (x - 1) ^ 2 / 4
  set g' : ℝ → ℝ := fun x ↦ log x - (x - 1) / 2
  have hd : ∀ x, 0 < x → HasDerivAt g (g' x) x := fun x hx ↦ by
    have := ((((hasDerivAt_id' x).mul (hasDerivAt_log hx.ne')).const_add 1).sub
      (hasDerivAt_id' x)).sub ((((hasDerivAt_id' x).sub_const 1).pow 2).div_const 4)
    refine this.congr_deriv ?_
    simp only [g']
    rw [mul_inv_cancel₀ hx.ne']
    ring
  have hg1 : g 1 = 0 := by simp [g]
  have key : 0 ≤ g s := by
    rcases le_total 1 s with h1 | h1
    · rw [← hg1]
      refine le_of_hasDerivAt_nonneg h1 (fun x hx ↦ hd x (by linarith [hx.1])) fun x hx ↦ ?_
      have hx0 : 0 < x := by linarith [hx.1]
      have hl := one_sub_inv_le_log hx0
      have e : 1 - x⁻¹ - (x - 1) / 2 = (x - 1) * (2 - x) / (2 * x) := by
        field_simp
      have : 0 ≤ (x - 1) * (2 - x) / (2 * x) :=
        div_nonneg (mul_nonneg (by linarith [hx.1]) (by linarith [hx.2])) (by positivity)
      simp only [g']
      linarith
    · rw [← hg1]
      refine le_of_hasDerivAt_nonpos h1 (fun x hx ↦ hd x (by linarith [hx.1])) fun x hx ↦ ?_
      have hx0 : 0 < x := by linarith [hx.1]
      have hl := log_le_sub_one_of_pos hx0
      simp only [g']
      linarith [hx.2]
  rw [klFun_apply]
  simp only [g] at key
  linarith

theorem div_eight_le_klFun {s : ℝ} (hs : 2 ≤ s) : s / 8 ≤ klFun s := by
  set g : ℝ → ℝ := fun x ↦ 1 + x * log x - x - x / 8
  have hd : ∀ x ∈ Icc 2 s, HasDerivAt g (log x - 1 / 8) x := fun x hx ↦ by
    have hx0 : (0 : ℝ) < x := by linarith [hx.1]
    have := ((((hasDerivAt_id' x).mul (hasDerivAt_log hx0.ne')).const_add 1).sub
      (hasDerivAt_id' x)).sub ((hasDerivAt_id' x).div_const 8)
    refine this.congr_deriv ?_
    rw [mul_inv_cancel₀ hx0.ne']
    ring
  have h2 : 0 ≤ g 2 := by
    simp only [g]
    linarith [log_two_gt_d9]
  have h := le_of_hasDerivAt_nonneg hs hd fun x hx ↦ by
    have hx2 : 2 < x := hx.1
    have : log 2 ≤ log x := log_le_log (by norm_num) hx2.le
    linarith [log_two_gt_d9]
  rw [klFun_apply]
  simp only [g] at h h2
  linarith

end B0142
