module

public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Data.Int.GCD
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace B0101

open Complex Finset

noncomputable def expTwoPiI (x : ℝ) : ℂ := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * I)

theorem expTwoPiI_add (x y : ℝ) : expTwoPiI (x + y) = expTwoPiI x * expTwoPiI y := by
  unfold expTwoPiI
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem expTwoPiI_zero : expTwoPiI 0 = 1 := by
  simp [expTwoPiI]

theorem expTwoPiI_intCast (n : ℤ) : expTwoPiI n = 1 := by
  unfold expTwoPiI
  have h : (((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * I) = n * (2 * Real.pi * I) := by
    push_cast
    ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

theorem expTwoPiI_natCast (n : ℕ) : expTwoPiI n = 1 := by
  have := expTwoPiI_intCast n
  simpa using this

theorem expTwoPiI_add_intCast (x : ℝ) (n : ℤ) : expTwoPiI (x + n) = expTwoPiI x := by
  rw [expTwoPiI_add, expTwoPiI_intCast, mul_one]

theorem expTwoPiI_nat_mul (k : ℕ) (x : ℝ) : expTwoPiI (k * x) = expTwoPiI x ^ k := by
  unfold expTwoPiI
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem norm_expTwoPiI (x : ℝ) : ‖expTwoPiI x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem expTwoPiI_neg_mul (x : ℝ) : expTwoPiI (-x) * expTwoPiI x = 1 := by
  rw [← expTwoPiI_add, neg_add_cancel, expTwoPiI_zero]

theorem expTwoPiI_eq_one_iff (y : ℝ) : expTwoPiI y = 1 ↔ ∃ n : ℤ, y = n := by
  unfold expTwoPiI
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h2 : ((2 * Real.pi * y : ℝ) : ℂ) = ((2 * Real.pi * n : ℝ) : ℂ) := by
      have hI : (I : ℂ) ≠ 0 := Complex.I_ne_zero
      apply mul_right_cancel₀ hI
      rw [hn]
      push_cast
      ring
    have h3 : 2 * Real.pi * y = 2 * Real.pi * n := by exact_mod_cast h2
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    exact mul_left_cancel₀ hpi h3
  · rintro ⟨n, rfl⟩
    exact ⟨n, by push_cast; ring⟩

theorem sq_norm_expTwoPiI_sub_one (t : ℝ) :
    ‖expTwoPiI t - 1‖ ^ 2 = 4 * Real.sin (Real.pi * t) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  unfold expTwoPiI
  simp only [Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, Complex.one_re, Complex.one_im, sub_zero]
  have h2 : 2 * Real.pi * t = 2 * (Real.pi * t) := by ring
  rw [h2, Real.cos_two_mul, Real.sin_two_mul]
  have hs := Real.sin_sq_add_cos_sq (Real.pi * t)
  linear_combination (4 * Real.cos (Real.pi * t) ^ 2 - 4) * hs

theorem two_mul_abs_le_abs_sin {t : ℝ} (ht : |t| ≤ 1 / 2) :
    2 * |t| ≤ |Real.sin (Real.pi * t)| := by
  have hpi := Real.pi_pos
  rcases le_total 0 t with h | h
  · have h1 : Real.pi * t ≤ Real.pi / 2 := by
      rw [abs_of_nonneg h] at ht
      nlinarith
    have h2 := Real.mul_le_sin (by positivity : 0 ≤ Real.pi * t) h1
    have h3 : 2 / Real.pi * (Real.pi * t) = 2 * t := by field_simp
    rw [h3] at h2
    rw [abs_of_nonneg h]
    exact h2.trans (le_abs_self _)
  · have h0 : 0 ≤ -t := by linarith
    have h1 : Real.pi * -t ≤ Real.pi / 2 := by
      rw [abs_of_nonpos h] at ht
      nlinarith
    have h2 := Real.mul_le_sin (by positivity : 0 ≤ Real.pi * -t) h1
    have h3 : 2 / Real.pi * (Real.pi * -t) = 2 * -t := by field_simp
    rw [h3] at h2
    simp only [mul_neg, Real.sin_neg] at h2
    rw [abs_of_nonpos h]
    linarith [neg_le_abs (Real.sin (Real.pi * t))]

theorem four_mul_abs_sub_round_le (x : ℝ) : 4 * |x - round x| ≤ ‖expTwoPiI x - 1‖ := by
  set t := x - round x with ht
  have hx : x = t + (round x : ℤ) := by rw [ht]; ring
  have he : expTwoPiI x = expTwoPiI t := by rw [hx, expTwoPiI_add_intCast]
  rw [he]
  have h1 := two_mul_abs_le_abs_sin (abs_sub_round x)
  have h2 := sq_norm_expTwoPiI_sub_one t
  have h3 : 0 ≤ ‖expTwoPiI t - 1‖ := norm_nonneg _
  have h4 : 0 ≤ |t| := abs_nonneg _
  have h5 : (2 * |t|) ^ 2 ≤ |Real.sin (Real.pi * t)| ^ 2 := by
    apply pow_le_pow_left₀ (by positivity) h1
  rw [sq_abs] at h5
  nlinarith

theorem norm_geom_sum_le {z : ℂ} (hz : ‖z‖ = 1) (h1 : z ≠ 1) (n : ℕ) :
    ‖∑ i ∈ range n, z ^ i‖ ≤ 2 / ‖z - 1‖ := by
  rw [geom_sum_eq h1, norm_div]
  have hpos : 0 < ‖z - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 h1)
  apply div_le_div_of_nonneg_right _ hpos.le
  calc ‖z ^ n - 1‖ ≤ ‖z ^ n‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by rw [norm_pow, hz, one_pow, norm_one]; norm_num

theorem norm_sum_expTwoPiI_le {x : ℝ} (hx : x - round x ≠ 0) (n : ℕ) :
    ‖∑ i ∈ range n, expTwoPiI x ^ i‖ ≤ 1 / (2 * |x - round x|) := by
  have ht : 0 < |x - round x| := abs_pos.2 hx
  have h4 := four_mul_abs_sub_round_le x
  have hne : expTwoPiI x ≠ 1 := by
    intro h
    rw [h, sub_self, norm_zero] at h4
    linarith
  have hpos : 0 < ‖expTwoPiI x - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  calc ‖∑ i ∈ range n, expTwoPiI x ^ i‖ ≤ 2 / ‖expTwoPiI x - 1‖ :=
        norm_geom_sum_le (norm_expTwoPiI x) hne n
    _ ≤ 2 / (4 * |x - round x|) := div_le_div_of_nonneg_left (by norm_num) (by positivity) h4
    _ = 1 / (2 * |x - round x|) := by field_simp; ring

theorem one_div_le_abs_sub_round {β : ℝ} {D : ℕ} (hD : 0 < D) {m : ℤ} (hm : (D : ℝ) * β = m)
    (hβ : ∀ n : ℤ, β ≠ n) : 1 / (D : ℝ) ≤ |β - round β| := by
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  set k : ℤ := m - D * round β with hk
  have hkβ : (D : ℝ) * (β - round β) = k := by
    rw [hk]
    push_cast
    rw [← hm]
    ring
  have hk0 : k ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero] at hkβ
    have : β - round β = 0 := by
      rcases mul_eq_zero.1 hkβ with h | h
      · exact absurd h hDpos.ne'
      · exact h
    exact hβ (round β) (by linarith)
  have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
    have : (1 : ℤ) ≤ |k| := Int.one_le_abs hk0
    exact_mod_cast this
  rw [← hkβ, abs_mul, abs_of_pos hDpos] at hk1
  rw [div_le_iff₀ hDpos]
  linarith

theorem sum_range_expTwoPiI_div (q : ℕ) (hq : 0 < q) (m : ℤ) :
    ∑ k ∈ range q, expTwoPiI (k * (m / q)) = if (q : ℤ) ∣ m then (q : ℂ) else 0 := by
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  simp_rw [expTwoPiI_nat_mul]
  split_ifs with hdvd
  · obtain ⟨c, rfl⟩ := hdvd
    have h1 : ((((q : ℤ) * c : ℤ) : ℝ) / q) = (c : ℝ) := by
      push_cast
      field_simp
    rw [h1, expTwoPiI_intCast]
    simp
  · have hne : expTwoPiI (m / q) ≠ 1 := by
      intro h
      obtain ⟨n, hn⟩ := (expTwoPiI_eq_one_iff _).1 h
      apply hdvd
      refine ⟨n, ?_⟩
      have : (m : ℝ) = q * n := by
        field_simp at hn
        linarith
      exact_mod_cast this
    rw [geom_sum_eq hne]
    have h2 : expTwoPiI (m / q) ^ q = 1 := by
      rw [← expTwoPiI_nat_mul]
      have : (q : ℝ) * (m / q) = m := by field_simp
      rw [this, expTwoPiI_intCast]
    rw [h2, sub_self, zero_div]

end B0101
