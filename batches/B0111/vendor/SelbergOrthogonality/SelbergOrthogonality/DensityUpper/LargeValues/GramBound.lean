module

public import SelbergOrthogonality.DensityUpper.LargeValues.SecondDerivative
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

noncomputable section

open Real

namespace Selberg.LargeValues

def gramSum (N C h : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc (⌊N⌋₊ + 1) ⌊C * N⌋₊, Complex.exp (((h * Real.log n : ℝ) : ℂ) * Complex.I)

theorem gramSum_neg (N C h : ℝ) : gramSum N C (-h) = starRingEnd ℂ (gramSum N C h) := by
  unfold gramSum
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [← Complex.exp_conj]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

theorem norm_gramSum_abs (N C h : ℝ) : ‖gramSum N C h‖ = ‖gramSum N C |h|‖ := by
  rcases le_or_gt 0 h with hh | hh
  · rw [abs_of_nonneg hh]
  · rw [abs_of_neg hh, gramSum_neg, Complex.norm_conj]

theorem phase_log (h : ℝ) (n : ℕ) :
    phase (h * Real.log n / (2 * π)) = Complex.exp (((h * Real.log n : ℝ) : ℂ) * Complex.I) := by
  unfold phase
  congr 3
  field_simp

theorem log_succ_sub_bounds {n : ℕ} (hn : 1 ≤ n) :
    1 / ((n : ℝ) + 1) ≤ Real.log ((n : ℝ) + 1) - Real.log n ∧
      Real.log ((n : ℝ) + 1) - Real.log n ≤ 1 / n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hx : 0 < ((n : ℝ) + 1) / n := by positivity
  have hl : Real.log (((n : ℝ) + 1) / n) = Real.log ((n : ℝ) + 1) - Real.log n :=
    Real.log_div (by positivity) hn0.ne'
  have h1 := Real.one_sub_inv_le_log_of_pos hx
  have h2 := Real.log_le_sub_one_of_pos hx
  rw [hl] at h1 h2
  rw [inv_div] at h1
  constructor
  · have : 1 - (n : ℝ) / ((n : ℝ) + 1) = 1 / ((n : ℝ) + 1) := by field_simp; ring
    linarith
  · have : ((n : ℝ) + 1) / n - 1 = 1 / n := by field_simp; ring
    linarith

theorem log_second_diff {n : ℕ} (hn : 1 ≤ n) :
    1 / ((n : ℝ) + 1) ^ 2 ≤ (Real.log ((n : ℝ) + 1) - Real.log n) -
      (Real.log ((n : ℝ) + 1 + 1) - Real.log ((n : ℝ) + 1)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hx : 0 < ((n : ℝ) + 1) ^ 2 / ((n : ℝ) * ((n : ℝ) + 1 + 1)) := by positivity
  have hl : Real.log (((n : ℝ) + 1) ^ 2 / ((n : ℝ) * ((n : ℝ) + 1 + 1))) =
      2 * Real.log ((n : ℝ) + 1) - Real.log n - Real.log ((n : ℝ) + 1 + 1) := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul hn0.ne' (by positivity),
      Real.log_pow]
    push_cast
    ring
  have h1 := Real.one_sub_inv_le_log_of_pos hx
  rw [hl, inv_div] at h1
  have : 1 - (n : ℝ) * ((n : ℝ) + 1 + 1) / ((n : ℝ) + 1) ^ 2 = 1 / ((n : ℝ) + 1) ^ 2 := by
    field_simp
    ring
  linarith

theorem gram_bound_nonneg (N C h : ℝ) (hC : 1 < C) (hN : 0 < N) (hh : 0 ≤ h) :
    ‖gramSum N C h‖ ≤ 64 * C * (N / (1 + h) + √h) := by
  set a := ⌊N⌋₊ + 1 with ha_def
  set b := ⌊C * N⌋₊ with hb_def
  have hsq0 : 0 ≤ √h := Real.sqrt_nonneg h
  have hNh0 : 0 ≤ N / (1 + h) := by positivity
  by_cases hab : a ≤ b
  swap
  · have : Finset.Icc a b = ∅ := Finset.Icc_eq_empty (by omega)
    unfold gramSum
    rw [← ha_def, ← hb_def, this, Finset.sum_empty, norm_zero]
    positivity
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  have hpi4 := Real.pi_lt_four
  have hCN : 1 ≤ C * N := by
    have h1 : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
    have h2 : (b : ℝ) ≤ C * N := Nat.floor_le (by positivity)
    linarith
  have haN : N < a := by rw [ha_def]; push_cast; exact Nat.lt_floor_add_one N
  have hmem : ∀ n ∈ Finset.Icc a b, N < n ∧ (n : ℝ) ≤ C * N ∧ 1 ≤ n := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    refine ⟨lt_of_lt_of_le haN (by exact_mod_cast hn.1), ?_, by omega⟩
    exact le_trans (by exact_mod_cast hn.2) (Nat.floor_le (by positivity))
  have hcard : ((Finset.Icc a b).card : ℝ) ≤ 2 * C * N := by
    rw [Nat.card_Icc]
    have e : ((b + 1 - a : ℕ) : ℝ) = (b : ℝ) + 1 - a := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [e]
    have h2 : (b : ℝ) ≤ C * N := Nat.floor_le (by positivity)
    linarith
  have hG : gramSum N C h = ∑ n ∈ Finset.Icc a b, phase (h * Real.log n / (2 * π)) := by
    unfold gramSum
    rw [← ha_def, ← hb_def]
    exact Finset.sum_congr rfl (fun n _ => (phase_log h n).symm)
  have htriv : ‖gramSum N C h‖ ≤ 2 * C * N := by
    rw [hG]
    calc ‖∑ n ∈ Finset.Icc a b, phase (h * Real.log n / (2 * π))‖
        ≤ ∑ n ∈ Finset.Icc a b, ‖phase (h * Real.log n / (2 * π))‖ := norm_sum_le _ _
      _ = ((Finset.Icc a b).card : ℝ) := by simp [phase_norm]
      _ ≤ 2 * C * N := hcard
  set f : ℕ → ℝ := fun n => h * Real.log n / (2 * π) with hf_def
  have hfd : ∀ n : ℕ, f (n + 1) - f n = h / (2 * π) * (Real.log ((n : ℝ) + 1) - Real.log n) := by
    intro n
    simp only [hf_def]
    push_cast
    ring
  have hstepf : ∀ i, a ≤ i → i < b →
      h / (2 * π) * (1 / ((i : ℝ) + 1) ^ 2) ≤ (f (i + 1) - f i) - (f (i + 1 + 1) - f (i + 1)) := by
    intro i hi _
    rw [hfd, hfd]
    have hl := log_second_diff (show 1 ≤ i by omega)
    push_cast
    have hc : 0 ≤ h / (2 * π) := by positivity
    nlinarith
  have hdlo : ∀ i ∈ Finset.Icc a b, h / (2 * π) * (1 / ((i : ℝ) + 1)) ≤ f (i + 1) - f i := by
    intro i hi
    rw [hfd]
    have hl := (log_succ_sub_bounds (hmem i hi).2.2).1
    have hc : 0 ≤ h / (2 * π) := by positivity
    exact mul_le_mul_of_nonneg_left hl hc
  have hdhi : ∀ i ∈ Finset.Icc a b, f (i + 1) - f i ≤ h / (2 * π) * (1 / N) := by
    intro i hi
    rw [hfd]
    have hl := (log_succ_sub_bounds (hmem i hi).2.2).2
    have hc : 0 ≤ h / (2 * π) := by positivity
    refine mul_le_mul_of_nonneg_left (hl.trans ?_) hc
    exact one_div_le_one_div_of_le hN (hmem i hi).1.le
  have hdnn : ∀ i ∈ Finset.Icc a b, 0 ≤ f (i + 1) - f i := by
    intro i hi
    refine le_trans ?_ (hdlo i hi)
    have : 0 ≤ 1 / ((i : ℝ) + 1) := by positivity
    have hc : 0 ≤ h / (2 * π) := by positivity
    positivity
  rcases le_or_gt h 1 with h1 | h1
  · have : 2 * C * N ≤ 64 * C * (N / (1 + h)) := by
      rw [mul_div_assoc', le_div_iff₀ (by linarith)]
      nlinarith
    nlinarith
  rcases le_or_gt h (π * N) with h2 | h2
  · set β := h / (4 * π * C * N) with hβ_def
    have hβ : 0 < β := by positivity
    have hβle : β ≤ 1 / 4 := by
      rw [hβ_def, div_le_iff₀ (by positivity)]
      nlinarith
    have hKL : ‖∑ n ∈ Finset.Icc a b, phase (f n)‖ ≤ 2 / β := by
      refine first_derivative_sum_bound_Icc f a b β 0 hβ ?_ ?_ ?_
      · intro i hi1 hi2
        have hi : i ∈ Finset.Icc a b := Finset.mem_Icc.mpr ⟨hi1, hi2⟩
        have hl := hdlo i hi
        have hiC : (i : ℝ) + 1 ≤ 2 * C * N := by linarith [(hmem i hi).2.1]
        have : β ≤ h / (2 * π) * (1 / ((i : ℝ) + 1)) := by
          rw [hβ_def, mul_one_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
          have : 0 ≤ h * (2 * π) := by positivity
          nlinarith
        push_cast
        linarith
      · intro i hi1 hi2
        have hi : i ∈ Finset.Icc a b := Finset.mem_Icc.mpr ⟨hi1, hi2⟩
        have hl := hdhi i hi
        have : h / (2 * π) * (1 / N) ≤ 1 / 2 := by
          rw [mul_one_div, div_div, div_le_iff₀ (by positivity)]
          nlinarith
        push_cast
        linarith
      · right
        intro x hx y hy hxy
        rw [Set.mem_Icc] at hx hy
        have hs : ∀ i, a ≤ i → i < b → 0 ≤ (f (i + 1) - f i) - (f (i + 1 + 1) - f (i + 1)) := by
          intro i hi hib
          refine le_trans ?_ (hstepf i hi hib)
          have : 0 ≤ 1 / ((i : ℝ) + 1) ^ 2 := by positivity
          have hc : 0 ≤ h / (2 * π) := by positivity
          positivity
        have g := gap_of_step (d := fun i => f (i + 1) - f i) (lam := 0) hs (y - x) x hx.1
          (by omega)
        rw [show x + (y - x) = y by omega] at g
        simp only [zero_mul] at g
        linarith
    rw [hG]
    calc ‖∑ n ∈ Finset.Icc a b, phase (h * Real.log n / (2 * π))‖ ≤ 2 / β := hKL
      _ = 8 * π * C * N / h := by rw [hβ_def]; field_simp; ring
      _ ≤ 64 * C * (N / (1 + h)) := by
          rw [div_le_iff₀ (by linarith), mul_div_assoc', div_mul_eq_mul_div,
            le_div_iff₀ (by linarith)]
          have hCN0 : 0 < C * N := by positivity
          nlinarith [mul_pos hCN0 (show (0:ℝ) < h by linarith)]
      _ ≤ 64 * C * (N / (1 + h) + √h) := by nlinarith
  rcases le_or_gt h (N ^ 2) with h3 | h3
  · set s := √h with hs_def
    have hs0 : 0 < s := Real.sqrt_pos.mpr (by linarith)
    have hss : s ^ 2 = h := Real.sq_sqrt hh
    have hsN : s ≤ N := by
      rw [hs_def]
      calc √h ≤ √(N ^ 2) := Real.sqrt_le_sqrt h3
        _ = N := Real.sqrt_sq hN.le
    set β := s / (3 * C * N) with hβ_def
    have hβ : 0 < β := by positivity
    have hβ1 : β ≤ 1 := by
      rw [hβ_def, div_le_one (by positivity)]
      nlinarith
    have hlam : 0 < β ^ 2 := by positivity
    have hvdc := second_derivative_sum_bound f a b β (β ^ 2) hab hβ hβ1 hlam (by
      intro i hi hib
      refine le_trans ?_ (hstepf i hi hib)
      have hiC : (i : ℝ) + 1 ≤ C * N := by
        have : ((i + 1 : ℕ) : ℝ) ≤ b := by exact_mod_cast hib
        push_cast at this
        linarith [Nat.floor_le (show 0 ≤ C * N by positivity)]
      have hi1 : 0 < (i : ℝ) + 1 := by positivity
      rw [hβ_def, div_pow, ← hss, mul_one_div, div_div,
        div_le_div_iff₀ (by positivity) (by positivity)]
      have hsq : ((i : ℝ) + 1) ^ 2 ≤ (C * N) ^ 2 := by
        exact pow_le_pow_left₀ hi1.le hiC 2
      have hs2 : 0 ≤ s ^ 2 := by positivity
      have hA : π * ((i : ℝ) + 1) ^ 2 ≤ 4 * ((i : ℝ) + 1) ^ 2 :=
        mul_le_mul_of_nonneg_right hpi4.le (sq_nonneg _)
      have hB : 2 * π * ((i : ℝ) + 1) ^ 2 ≤ (3 * C * N) ^ 2 := by
        have : (3 * C * N) ^ 2 = 9 * (C * N) ^ 2 := by ring
        rw [this]
        nlinarith [sq_nonneg (C * N)]
      exact mul_le_mul_of_nonneg_left hB hs2)
    have hda : f (a + 1) - f a ≤ h / (2 * π) * (1 / N) := hdhi a (Finset.mem_Icc.mpr ⟨le_rfl, hab⟩)
    have hdb : 0 ≤ f (b + 1) - f b := hdnn b (Finset.mem_Icc.mpr ⟨hab, le_rfl⟩)
    have hX : (f (a + 1) - f a) - (f (b + 1) - f b) + 3 ≤ 2 * s ^ 2 / N := by
      have e1 : h / (2 * π) * (1 / N) ≤ s ^ 2 / N := by
        rw [hss, mul_one_div, div_div, div_le_div_iff₀ (by positivity) hN]
        have : 0 ≤ h * N := by positivity
        nlinarith
      have e2 : 3 ≤ s ^ 2 / N := by
        rw [le_div_iff₀ hN, hss]
        nlinarith
      have e3 : 2 * s ^ 2 / N = s ^ 2 / N + s ^ 2 / N := by ring
      rw [e3]
      linarith
    have hY : 2 / β + 2 * β / β ^ 2 + 1 = 12 * C * N / s + 1 := by
      rw [hβ_def]
      field_simp
      ring
    rw [hG]
    calc ‖∑ n ∈ Finset.Icc a b, phase (h * Real.log n / (2 * π))‖
        ≤ ((f (a + 1) - f a) - (f (b + 1) - f b) + 3) * (2 / β + 2 * β / β ^ 2 + 1) := hvdc
      _ = ((f (a + 1) - f a) - (f (b + 1) - f b) + 3) * (12 * C * N / s + 1) := by rw [hY]
      _ ≤ (2 * s ^ 2 / N) * (12 * C * N / s + 1) :=
          mul_le_mul_of_nonneg_right hX (by positivity)
      _ = 24 * C * s + 2 * s ^ 2 / N := by field_simp; ring
      _ ≤ 24 * C * s + 2 * s := by
          have : 2 * s ^ 2 / N ≤ 2 * s := by
            rw [div_le_iff₀ hN, sq]
            have := mul_le_mul_of_nonneg_left hsN hs0.le
            linarith
          linarith
      _ ≤ 64 * C * (N / (1 + h) + s) := by
          have k1 : s ≤ C * s := le_mul_of_one_le_left hs0.le hC.le
          have k2 : 0 ≤ C * (N / (1 + h)) := by positivity
          linarith
  · have hNs : N ≤ √h := by
      calc N = √(N ^ 2) := (Real.sqrt_sq hN.le).symm
        _ ≤ √h := Real.sqrt_le_sqrt h3.le
    have k1 : 0 ≤ C * (N / (1 + h)) := by positivity
    have k2 : C * N ≤ C * √h := mul_le_mul_of_nonneg_left hNs (by linarith)
    linarith

theorem gram_bound (N C h : ℝ) (hC : 1 < C) (hN : 0 < N) :
    ‖gramSum N C h‖ ≤ 64 * C * (N / (1 + |h|) + √|h|) := by
  rw [norm_gramSum_abs]
  exact gram_bound_nonneg N C |h| hC hN (abs_nonneg h)

end Selberg.LargeValues
