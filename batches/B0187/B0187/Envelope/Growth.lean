module

public import B0187.Envelope.Dimension
public import B0187.Envelope.Separation
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

namespace B0187

noncomputable section

open Statements Module Submodule Filter

theorem exists_dyadic_bound (C ε : ℝ) (hε : 0 < ε) :
    ∃ t : ℕ, C * (2 ^ t : ℝ) ^ 2 ≤ Real.exp (ε * 2 ^ t) := by
  have ht := (tendsto_exp_mul_div_rpow_atTop 2 ε hε).comp
    (tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num))
  obtain ⟨t, h⟩ := (ht.eventually (eventually_ge_atTop C)).exists
  simp only [Function.comp_apply, Real.rpow_two] at h
  exact ⟨t, (le_div_iff₀ (by positivity)).mp h⟩

theorem exists_growth_bound (m : ℕ) {ε C : ℝ} (hε : 0 < ε) (hc : 0 ≤ C) :
    ∃ n q : ℕ, 0 < n ∧ m + 2 ≤ q ∧ 2 * (n * (2 : ℤ) ^ m) < 2 ^ q ∧
      2 * (2 ^ q * 2 * (2 * (n * 2 ^ m) + 1) * (C * Real.exp (ε / 4 * n))) ≤
        Real.exp (ε / 2 * n) := by
  obtain ⟨t, ht⟩ := exists_dyadic_bound (48 * (2 ^ m : ℝ) ^ 2 * C) (ε / 4) (by positivity)
  refine ⟨2 ^ t, t + m + 2, by positivity, by omega, ?_, ?_⟩
  · push_cast
    rw [pow_add, pow_add]
    nlinarith [show 0 < (2 : ℤ) ^ t * 2 ^ m by positivity]
  push_cast
  have h : 2 * ((2 : ℝ) ^ t * 2 ^ m) + 1 ≤ 3 * (2 ^ t * 2 ^ m) := by
    have h1 : (1 : ℝ) ≤ 2 ^ (t + m) := one_le_pow₀ (by norm_num)
    rw [pow_add] at h1
    linarith
  rw [pow_add, pow_add]
  calc
    _ ≤ 2 * (2 ^ t * 2 ^ m * 2 ^ 2 * 2 * (3 * (2 ^ t * 2 ^ m)) *
        (C * Real.exp (ε / 4 * 2 ^ t))) := by gcongr
    _ = 48 * (2 ^ m : ℝ) ^ 2 * C * (2 ^ t : ℝ) ^ 2 * Real.exp (ε / 4 * 2 ^ t) := by ring
    _ ≤ Real.exp (ε / 4 * 2 ^ t) * Real.exp (ε / 4 * 2 ^ t) := by gcongr
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem add_sq_le_exp {a : ℕ} {x : ℝ} (h : 2 * (a : ℝ) ≤ Real.exp (x / 2)) :
    ((a + a ^ 2 : ℕ) : ℝ) ≤ Real.exp x := by
  calc
    _ ≤ (2 * (a : ℝ)) ^ 2 := by
      exact_mod_cast (show a + a ^ 2 ≤ (2 * a) ^ 2 by
        nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) a])
    _ ≤ Real.exp (x / 2) ^ 2 := by gcongr
    _ = _ := by rw [sq, ← Real.exp_add, add_halves]

variable {k A : Type*} [Field k] [Ring A] [Algebra k A]

set_option maxHeartbeats 800000 in
theorem exists_growth_cutoff (ha : HasLocallySubexponentialGrowth k A)
    {β : ℕ → A} {m : ℕ} (hβ : ∀ i ≥ m, β i = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ q ≥ m + 2, ∃ n : ℕ, 0 < n ∧ ∀ γ : ℕ → A, (∀ i < q, γ i = 0) →
      (finrank k ↥(span k (columnGenerators (β + γ)) ^ n) : ℝ) ≤ Real.exp (ε * n) := by
  let W := span k (β '' Set.Iio m)
  have hw : W.FG := fg_span ((Set.finite_Iio m).image β)
  have hw' : (1 ⊔ W).FG := (fg_of_isUnit isUnit_one).sup hw
  have hb : ∀ i, β i ∈ (1 ⊔ W : Submodule k A) := by
    intro i
    rcases lt_or_ge i m with hi | hi
    · exact mem_sup_right (subset_span ⟨i, hi, rfl⟩)
    · rw [hβ i hi]
      exact zero_mem _
  obtain ⟨C, hC⟩ := ha W hw (ε / 4) (by positivity)
  have hc : 0 ≤ C := by
    have h := hC 0
    simp only [Nat.cast_zero, mul_zero, Real.exp_zero, mul_one] at h
    exact (Nat.cast_nonneg _).trans h
  obtain ⟨n, q, hn, hq, hr, h⟩ := exists_growth_bound m hε hc
  refine ⟨q, hq, n, hn, fun γ hγ => ?_⟩
  have hlow := finrank_columnGenerators_le hβ hq le_sup_left hb n hr hw'
  have hz := dyadicShift_mul_eq_bot (k := k) hβ hγ hq n (by
    have : 0 ≤ (n : ℤ) * 2 ^ m := by positivity
    omega)
  have hy : finrank k ↥(span k {dyadicShift γ}) ≤ 1 := by
    simpa using finrank_span_le_ncard (R := k) {dyadicShift γ} (Set.finite_singleton _)
  have hu := pow_finrank_le_of_mul_eq_bot (columnGenerators_add_le β γ)
    (columnGenerators_one_le β) (fg_span (columnGenerators_finite β)) (fg_span_singleton _) hy n hz
  refine (Nat.cast_le.mpr hu).trans (add_sq_le_exp ?_)
  rw [show ε * n / 2 = ε / 2 * n by ring]
  refine le_trans ?_ h
  have hl := Nat.cast_le (α := ℝ) |>.mpr hlow
  push_cast at hl
  exact mul_le_mul_of_nonneg_left
    (hl.trans (mul_le_mul_of_nonneg_left (hC n) (by positivity))) (by positivity)

end

end B0187
