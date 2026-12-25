module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Log

@[expose] public section

namespace B0126.LogRatio

theorem ratio_bound {q a m l s κ : ℝ} (hκ : 2 ≤ κ) (hs : 4 * κ ≤ s) (rq : q = s * s)
    (rMq : m + 2 * a = q) (rM : m + 2 ≤ 2 * κ * s) (rL : 2 * l ≤ κ + 5) (hl0 : 0 ≤ l) :
    s * (q * q + 4 * m * a * l) ≤ (4 * s + 16 * κ ^ 2 + 144 * κ) * (a * (a - 1)) := by
  have hs0 : 0 < s := by linarith
  have hκ0 : 0 < κ := by linarith
  have hss : 4 * κ * s ≤ s * s := mul_le_mul_of_nonneg_right hs hs0.le
  have hss0 : 0 < s * s := mul_pos hs0 hs0
  have ha1 : s * s - 2 * κ * s ≤ 2 * (a - 1) := by linarith
  have hq4 : s * s ≤ 4 * (a - 1) := by linarith
  have hA : 0 ≤ a - 1 := by linarith
  have ha0 : 0 ≤ a := by linarith
  have hAA : 0 ≤ a * (a - 1) := mul_nonneg ha0 hA
  have hsq : (a - 1) * (a - 1) ≤ a * (a - 1) := mul_le_mul_of_nonneg_right (by linarith) hA
  have hW : 0 ≤ s * s - 2 * κ * s := by linarith
  have e1 : (s * s - 2 * κ * s) * (s * s - 2 * κ * s) ≤ (2 * (a - 1)) * (2 * (a - 1)) :=
    mul_self_le_mul_self hW ha1
  have e2 : s * (s * s * (s * s)) ≤
      (s + 16 * κ) * ((s * s - 2 * κ * s) * (s * s - 2 * κ * s)) := by
    have h1 : 0 ≤ s - 4 * κ := by linarith
    have hpoly : (s + 16 * κ) * ((s * s - 2 * κ * s) * (s * s - 2 * κ * s)) -
        s * (s * s * (s * s)) = 4 * κ * (s * s) *
          (3 * ((s - 4 * κ) * (s - 4 * κ)) + 9 * (κ * (s - 4 * κ)) + 4 * (κ * κ)) := by ring
    have h2 : 0 ≤ 3 * ((s - 4 * κ) * (s - 4 * κ)) + 9 * (κ * (s - 4 * κ)) + 4 * (κ * κ) := by
      have := mul_nonneg h1 h1
      have := mul_nonneg hκ0.le h1
      have := mul_self_nonneg κ
      linarith
    have h3 : 0 ≤ 4 * κ * (s * s) *
        (3 * ((s - 4 * κ) * (s - 4 * κ)) + 9 * (κ * (s - 4 * κ)) + 4 * (κ * κ)) :=
      mul_nonneg (mul_nonneg (by linarith) hss0.le) h2
    linarith
  have c2 : s * (q * q) ≤ (4 * s + 64 * κ) * (a * (a - 1)) := by
    calc s * (q * q) = s * (s * s * (s * s)) := by rw [rq]
      _ ≤ (s + 16 * κ) * ((s * s - 2 * κ * s) * (s * s - 2 * κ * s)) := e2
      _ ≤ (s + 16 * κ) * ((2 * (a - 1)) * (2 * (a - 1))) :=
          mul_le_mul_of_nonneg_left e1 (by linarith)
      _ = 4 * (s + 16 * κ) * ((a - 1) * (a - 1)) := by ring
      _ ≤ 4 * (s + 16 * κ) * (a * (a - 1)) := mul_le_mul_of_nonneg_left hsq (by linarith)
      _ = (4 * s + 64 * κ) * (a * (a - 1)) := by ring
  have hm' : m ≤ 2 * κ * s := by linarith
  have hal : 0 ≤ a * l := mul_nonneg ha0 hl0
  have c3 : s * (4 * m * a * l) ≤ (16 * κ ^ 2 + 80 * κ) * (a * (a - 1)) := by
    have t1 : m * (a * l) ≤ 2 * κ * s * (a * l) := mul_le_mul_of_nonneg_right hm' hal
    have t3 : 8 * κ * (s * s) * (a * l) ≤ 8 * κ * (4 * (a - 1)) * (a * l) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq4 (by linarith)) hal
    have t5 : 16 * κ * (2 * l) * (a * (a - 1)) ≤ 16 * κ * (κ + 5) * (a * (a - 1)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left rL (by linarith)) hAA
    calc s * (4 * m * a * l) = 4 * s * (m * (a * l)) := by ring
      _ ≤ 4 * s * (2 * κ * s * (a * l)) := mul_le_mul_of_nonneg_left t1 (by linarith)
      _ = 8 * κ * (s * s) * (a * l) := by ring
      _ ≤ 8 * κ * (4 * (a - 1)) * (a * l) := t3
      _ = 16 * κ * (2 * l) * (a * (a - 1)) := by ring
      _ ≤ 16 * κ * (κ + 5) * (a * (a - 1)) := t5
      _ = (16 * κ ^ 2 + 80 * κ) * (a * (a - 1)) := by ring
  calc s * (q * q + 4 * m * a * l) = s * (q * q) + s * (4 * m * a * l) := by ring
    _ ≤ (4 * s + 64 * κ) * (a * (a - 1)) + (16 * κ ^ 2 + 80 * κ) * (a * (a - 1)) :=
        add_le_add c2 c3
    _ = (4 * s + 16 * κ ^ 2 + 144 * κ) * (a * (a - 1)) := by ring

theorem log_le_natLog_add_two (k : ℕ) (hk : 1 ≤ k) : Real.log k ≤ (Nat.log 2 k : ℝ) + 2 := by
  have h1 : k < 2 ^ (Nat.log 2 k + 1) := Nat.lt_pow_succ_log_self (by norm_num) k
  have h2 : (k : ℝ) < 2 ^ (Nat.log 2 k + 1) := by exact_mod_cast h1
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h3 := Real.log_lt_log hk0 h2
  rw [Real.log_pow] at h3
  have h4 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have h5 : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  push_cast at h3
  have h6 : ((Nat.log 2 k : ℝ) + 1) * Real.log 2 ≤ (Nat.log 2 k : ℝ) + 1 := by
    have : (0 : ℝ) ≤ (Nat.log 2 k : ℝ) + 1 := by positivity
    nlinarith
  linarith

theorem epsilon_bound {s κ F : ℝ} (hκ : 2 ≤ κ) (hF : Real.log κ ≤ F + 2) (hF0 : 0 ≤ F)
    (hs : κ ^ 2 * (F + 2) ≤ s) : 16 * κ ^ 2 + 144 * κ ≤ 88 / Real.log κ * s := by
  have hlog : 0 < Real.log κ := Real.log_pos (by linarith)
  rw [div_mul_eq_mul_div, le_div_iff₀ hlog]
  have h1 : 16 * κ ^ 2 + 144 * κ ≤ 88 * κ ^ 2 := by nlinarith
  have h2 : 0 ≤ 16 * κ ^ 2 + 144 * κ := add_nonneg (by positivity) (by linarith)
  calc (16 * κ ^ 2 + 144 * κ) * Real.log κ ≤ (16 * κ ^ 2 + 144 * κ) * (F + 2) :=
        mul_le_mul_of_nonneg_left hF h2
    _ ≤ 88 * κ ^ 2 * (F + 2) := mul_le_mul_of_nonneg_right h1 (by linarith)
    _ = 88 * (κ ^ 2 * (F + 2)) := by ring
    _ ≤ 88 * s := by linarith

end B0126.LogRatio
