module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import SelbergOrthogonality.Interpolation.Kappa

@[expose] public section

noncomputable section

open Finset Real

namespace Selberg.Interpolation

theorem abel_identity (A : ℕ → ℂ) (φ : ℕ → ℝ) (lo n : ℕ) :
    ∑ m ∈ range n, (φ (lo + m) : ℂ) * A (lo + m) =
      (φ (lo + n) : ℂ) * ∑ m ∈ range n, A (lo + m) -
        ∑ m ∈ range n, ((φ (lo + m + 1) - φ (lo + m) : ℝ) : ℂ) * ∑ k ∈ range (m + 1), A (lo + k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, sum_range_succ, sum_range_succ (fun m => ((φ (lo + m + 1) - φ (lo + m) : ℝ) : ℂ) *
      ∑ k ∈ range (m + 1), A (lo + k)), sum_range_succ]
    rw [show lo + (n + 1) = lo + n + 1 by ring]
    push_cast
    ring

theorem abel_bound (A : ℕ → ℂ) (φ : ℕ → ℝ) (lo n : ℕ) {Q Φ Δ : ℝ} (_hQ : 0 ≤ Q)
    (hS : ∀ k, k ≤ n → ‖∑ m ∈ range k, A (lo + m)‖ ≤ Q) (hφ : ∀ m, |φ m| ≤ Φ)
    (hΔ : ∀ m, |φ (m + 1) - φ m| ≤ Δ) :
    ‖∑ m ∈ range n, (φ (lo + m) : ℂ) * A (lo + m)‖ ≤ Q * (Φ + n * Δ) := by
  rw [abel_identity]
  have hΔ0 : 0 ≤ Δ := (abs_nonneg _).trans (hΔ 0)
  have h1 : ‖(φ (lo + n) : ℂ) * ∑ m ∈ range n, A (lo + m)‖ ≤ Φ * Q := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (hφ _) (hS n le_rfl) (norm_nonneg _) ((abs_nonneg _).trans (hφ 0))
  have h2 : ‖∑ m ∈ range n, ((φ (lo + m + 1) - φ (lo + m) : ℝ) : ℂ) *
      ∑ k ∈ range (m + 1), A (lo + k)‖ ≤ n * (Δ * Q) := by
    refine (norm_sum_le _ _).trans ?_
    have : ∀ m ∈ range n, ‖((φ (lo + m + 1) - φ (lo + m) : ℝ) : ℂ) *
        ∑ k ∈ range (m + 1), A (lo + k)‖ ≤ Δ * Q := by
      intro m hm
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (hΔ _) (hS (m + 1) (mem_range.mp hm)) (norm_nonneg _) hΔ0
    refine (sum_le_sum this).trans ?_
    rw [sum_const, card_range, nsmul_eq_mul]
  calc _ ≤ ‖(φ (lo + n) : ℂ) * ∑ m ∈ range n, A (lo + m)‖ +
        ‖∑ m ∈ range n, ((φ (lo + m + 1) - φ (lo + m) : ℝ) : ℂ) *
          ∑ k ∈ range (m + 1), A (lo + k)‖ := norm_sub_le _ _
    _ ≤ Φ * Q + n * (Δ * Q) := add_le_add h1 h2
    _ = Q * (Φ + n * Δ) := by ring

theorem kap_eq_zero_of {z : ℝ} (h : z < 0 ∨ 1 < z) : kap z = 0 := by
  apply kap_of_not_mem
  rintro ⟨h0, h1⟩
  rcases h with h | h <;> linarith

theorem kap_sum_window (A : ℕ → ℂ) {M : ℕ} {B s : ℝ} (hB : 1 ≤ B) {Q : ℝ} (hQ : 0 ≤ Q)
    (hS : ∀ a h : ℕ, M ≤ a → a + h ≤ 2 * M → (h : ℝ) ≤ B + 1 → ‖∑ m ∈ Ico a (a + h), A m‖ ≤ Q) :
    ‖∑ m ∈ Ico M (2 * M), (kap ((s - m) / B) : ℂ) * A m‖ ≤ kapWindowBound * Q := by
  set lo := max M ⌈s - B⌉₊ with hlo
  set hi := min (2 * M) (⌊s⌋₊ + 1) with hhi
  have hB0 : 0 < B := by linarith
  have hzero : ∀ m ∈ Ico M (2 * M), m ∉ Ico lo hi → (kap ((s - m) / B) : ℂ) * A m = 0 := by
    intro m hm hm'
    rw [mem_Ico] at hm hm'
    have hk : kap ((s - m) / B) = 0 := by
      apply kap_eq_zero_of
      by_cases h1 : lo ≤ m
      · have h2 : hi ≤ m := by
          by_contra h; exact hm' ⟨h1, by omega⟩
        have h3 : ⌊s⌋₊ + 1 ≤ m := by
          rcases min_le_iff.mp (le_of_eq (rfl : hi = hi)) with h | h
          · omega
          · rw [hhi] at h2
            rcases le_total (2 * M) (⌊s⌋₊ + 1) with h4 | h4
            · rw [min_eq_left h4] at h2; omega
            · rw [min_eq_right h4] at h2; exact h2
        left
        have : s < m := by
          have := Nat.lt_floor_add_one s
          have h5 : ((⌊s⌋₊ + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast h3
          push_cast at h5
          linarith
        exact div_neg_of_neg_of_pos (by linarith) hB0
      · push Not at h1
        have h2 : m < ⌈s - B⌉₊ := by
          rw [hlo] at h1
          rcases le_total M ⌈s - B⌉₊ with h4 | h4
          · rw [max_eq_right h4] at h1; exact h1
          · rw [max_eq_left h4] at h1; omega
        right
        have : (m : ℝ) < s - B := Nat.lt_ceil.mp h2
        rw [lt_div_iff₀ hB0]
        linarith
    rw [hk]; simp
  rw [← sum_subset (fun m hm => by
      rw [mem_Ico] at hm ⊢
      refine ⟨(le_max_left _ _).trans hm.1, hm.2.trans_le (min_le_left _ _)⟩) hzero]
  by_cases hlh : lo < hi
  · have hlen : ((hi - lo : ℕ) : ℝ) ≤ B + 1 := by
      have h1 : hi ≤ ⌊s⌋₊ + 1 := min_le_right _ _
      have h2 : ⌈s - B⌉₊ ≤ lo := le_max_right _ _
      have h3 : (⌊s⌋₊ : ℝ) ≤ s := Nat.floor_le (by
        by_contra h
        push Not at h
        have : ⌊s⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
        have h5 : lo < 1 := by omega
        have : M ≤ lo := le_max_left _ _
        have h6 : hi ≤ 2 * M := min_le_left _ _
        omega)
      have h4 : s - B ≤ (⌈s - B⌉₊ : ℝ) := Nat.le_ceil _
      have h5 : ((hi - lo : ℕ) : ℝ) = (hi : ℝ) - lo := by
        rw [Nat.cast_sub hlh.le]
      rw [h5]
      have h6 : (hi : ℝ) ≤ ⌊s⌋₊ + 1 := by exact_mod_cast h1
      have h7 : (⌈s - B⌉₊ : ℝ) ≤ lo := by exact_mod_cast h2
      linarith
    have hsum : ∑ m ∈ Ico lo hi, (kap ((s - m) / B) : ℂ) * A m =
        ∑ m ∈ range (hi - lo), (kap ((s - ((lo + m : ℕ) : ℝ)) / B) : ℂ) * A (lo + m) := by
      rw [sum_Ico_eq_sum_range]
    rw [hsum]
    have hab := abel_bound A (fun m : ℕ => kap ((s - m) / B)) lo (hi - lo) hQ
      (Φ := 9) (Δ := kapSlope / B) ?_ (fun m => abs_kap_le _) ?_
    · refine hab.trans ?_
      have : ((hi - lo : ℕ) : ℝ) * (kapSlope / B) ≤ 2 * kapSlope := by
        rw [mul_div_assoc']
        rw [div_le_iff₀ hB0]
        nlinarith [kapSlope_nonneg]
      unfold kapWindowBound
      nlinarith [mul_le_mul_of_nonneg_right this hQ]
    · intro k hk
      have := hS lo k (le_max_left _ _) (by
        have : hi ≤ 2 * M := min_le_left _ _
        omega) (by
        have : (k : ℝ) ≤ ((hi - lo : ℕ) : ℝ) := by exact_mod_cast hk
        linarith)
      rwa [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left] at this
    · intro m
      refine (kap_lipschitz _ _).trans (le_of_eq ?_)
      push_cast
      rw [show (s - (m + 1)) / B - (s - m) / B = -(1 / B) by field_simp; ring, abs_neg,
        abs_of_pos (by positivity)]
      ring
  · push Not at hlh
    rw [Ico_eq_empty_of_le hlh, sum_empty, norm_zero]
    exact mul_nonneg kapWindowBound_nonneg hQ

end Selberg.Interpolation
