module

public import B0184.Alphabet.Extension

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

namespace Alphabet

variable {k : ℕ} {ε : ℝ}

theorem scale_bounds (h : OddsAtLeastSixteen ε) :
    2 ≤ log (odds ε) ∧ log (odds ε) ≤ logScale ε ∧ logScale ε ≤ 2 * log (odds ε) := by
  obtain ⟨he, h1, ha⟩ := h
  have ha0 : 0 < odds ε := by linarith
  have hL : 1 / ε = 2 * odds ε + 1 := by unfold odds; field_simp; ring
  have h2 := Real.log_le_log (by norm_num : (0 : ℝ) < 16) ha
  rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow, Nat.cast_ofNat] at h2
  rw [logScale, hL]
  refine ⟨by linarith [Real.log_two_gt_d9], Real.log_le_log ha0 (by linarith), ?_⟩
  have hp := Real.log_le_log (show 0 < 2 * odds ε + 1 by linarith)
    (show 2 * odds ε + 1 ≤ odds ε ^ 2 by nlinarith)
  rwa [Real.log_pow, Nat.cast_ofNat] at hp

theorem log_twelve_le : log (12 : ℝ) ≤ 3 := by
  have h := Real.log_le_log (by norm_num : (0 : ℝ) < 12)
    (show (12 : ℝ) ≤ 2 ^ 4 by norm_num)
  rw [Real.log_pow, Nat.cast_ofNat] at h
  linarith [Real.log_two_lt_d9]

theorem capMin_bounds {x : ℝ} (hk : AdmissibleCap k) (hx : 2 ≤ x) :
    2 ≤ capMin k x ∧ capMin k x ≤ x ∧ (k = 0 ∨ capMin k x ≤ k) := by
  unfold capMin
  split_ifs with h
  · exact ⟨hx, le_rfl, Or.inl h⟩
  · have h2 : (2 : ℝ) ≤ k := by exact_mod_cast (hk.resolve_left h)
    exact ⟨le_min h2 hx, min_le_right _ _, Or.inr (min_le_left _ _)⟩

theorem exists_lower (h : OddsAtLeastSixteen ε) {x : ℝ} (hx : 2 ≤ x)
    (hxa : x ≤ log (odds ε)) :
    ∃ r : Extension (erasure ε), (r.cardC : ℝ) ≤ x ∧ (r.cardD : ℝ) ≤ x ∧
      log x - 14 ≤ r.ingletonDeficit / ε := by
  have he := h.1
  have h1 := h.2.1
  have ha := h.2.2
  by_cases h12 : x ≤ 12
  · obtain ⟨r, hc, hd, hr⟩ := exists_zero he h1
    have hc' : (r.cardC : ℝ) ≤ 2 := by exact_mod_cast hc
    have hd' : (r.cardD : ℝ) ≤ 2 := by exact_mod_cast hd
    refine ⟨r, hc'.trans hx, hd'.trans hx, ?_⟩
    rw [hr, zero_div]
    linarith [Real.log_le_log (by linarith : 0 < x) h12, log_twelve_le]
  let n := ⌊x / 6⌋₊
  have hn : (n : ℝ) ≤ x / 6 := Nat.floor_le (by linarith)
  have hn' : x / 6 < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  have hn2 : 2 ≤ n := Nat.le_floor (by norm_num; linarith)
  have hn0 : (0 : ℝ) < n := by linarith
  have hpow : 256 ^ n ≤ odds ε := by
    apply (Real.log_le_log_iff (by positivity) (by linarith)).mp
    rw [Real.log_pow]
    have hb : log (256 : ℝ) ≤ 6 := by
      rw [show (256 : ℝ) = 2 ^ 8 by norm_num, Real.log_pow, Nat.cast_ofNat]
      linarith [Real.log_two_lt_d9]
    nlinarith
  obtain ⟨r, hc, hd, hr⟩ := exists_geometric hn2 hpow he h1
  have hc' : (r.cardC : ℝ) ≤ n + 2 := by exact_mod_cast hc
  have hd' : (r.cardD : ℝ) ≤ n + 2 := by exact_mod_cast hd
  refine ⟨r, by linarith, by linarith, ?_⟩
  have hl := Real.log_le_log (show 0 < x by linarith) (show x ≤ 12 * n by linarith)
  rw [Real.log_mul (by norm_num) hn0.ne'] at hl
  linarith [log_twelve_le]

end Alphabet

end B0184
