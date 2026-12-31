module

public import B0198.RamifiedCharacters.Core.SupportCounts

@[expose] public section

noncomputable section

namespace B0198.Moment

open B0198.Arithmetic B0198.Twists NumberField

theorem mul_zpow_floor_le {N Z ρ : ℝ} (hN : 0 < N) (hZ : 0 < Z) (hρ : 1 < ρ) :
    Z * ρ ^ ⌊Real.log (N / Z) / Real.log ρ⌋ ≤ N := by
  have hlog : 0 < Real.log ρ := Real.log_pos hρ
  set t := Real.log (N / Z) / Real.log ρ
  have h1 : ((⌊t⌋ : ℤ) : ℝ) ≤ t := Int.floor_le t
  have h2 : Real.log ρ * ((⌊t⌋ : ℤ) : ℝ) ≤ Real.log (N / Z) := by
    have := (le_div_iff₀ hlog).mp h1
    linarith
  have h3 : ρ ^ ⌊t⌋ ≤ N / Z := by
    rw [← Real.exp_log (div_pos hN hZ), ← Real.rpow_intCast, Real.rpow_def_of_pos (by linarith)]
    exact Real.exp_le_exp.mpr h2
  rw [le_div_iff₀ hZ] at h3
  linarith

theorem rpow_le_of_far {a ρ B E : ℝ} (ha : Real.exp 1 ≤ a) (hρ : 1 < ρ)
    (hρe : ρ ≤ Real.exp 1) (hB : 1 < B) (hE : 0 < E)
    (hfar : Real.log (2 * E) ≤ Real.log (Real.log B) - Real.log (Real.log a)) :
    (a * ρ) ^ E ≤ B := by
  have ha0 : 0 < a := lt_of_lt_of_le (Real.exp_pos 1) ha
  have hla : 1 ≤ Real.log a := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) ha
  have hlρ : Real.log ρ ≤ 1 := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (by linarith) hρe
  have hlρ0 : 0 < Real.log ρ := Real.log_pos hρ
  have hlB : 0 < Real.log B := Real.log_pos hB
  have h1 : Real.log (2 * E * Real.log a) ≤ Real.log (Real.log B) := by
    rw [Real.log_mul (mul_pos two_pos hE).ne' (by linarith : (0 : ℝ) < Real.log a).ne']
    linarith
  have h2 : 2 * E * Real.log a ≤ Real.log B :=
    (Real.log_le_log_iff (mul_pos (mul_pos two_pos hE) (by linarith)) hlB).1 h1
  have h3 : Real.log (a * ρ) * E ≤ Real.log B := by
    rw [Real.log_mul ha0.ne' (by linarith : (0 : ℝ) < ρ).ne']
    nlinarith [mul_le_mul_of_nonneg_right hlρ hE.le, mul_le_mul_of_nonneg_right hla hE.le]
  rw [Real.rpow_def_of_pos (mul_pos ha0 (by linarith))]
  calc Real.exp (Real.log (a * ρ) * E) ≤ Real.exp (Real.log B) := Real.exp_le_exp.2 h3
    _ = B := Real.exp_log (by linarith)

end B0198.Moment
