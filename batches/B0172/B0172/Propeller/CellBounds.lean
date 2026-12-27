module

public import B0172.Gaussian.Bathtub
public import B0172.Gaussian.MomentBound
public import B0172.Normal.TailBound

@[expose] public section

namespace B0172

open MeasureTheory ProbabilityTheory Real Set
open scoped RealInnerProductSpace

variable {n : ℕ}

theorem phi_sq (q : ℝ) : phi q ^ 2 = exp (-q ^ 2) / (2 * π) := by
  have h : exp (-q ^ 2 / 2) ^ 2 = exp (-q ^ 2) := by
    rw [← exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [phi, mul_pow, inv_pow, sq_sqrt (by positivity), h, inv_mul_eq_div]

theorem mul_sq_norm_moment_le {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A)
    {C : ℝ} (hC : 9 / (8 * π) ≤ C) :
    884 / 1000 * ‖moment A‖ ^ 2 ≤ C * (stdGaussian (EuclideanSpace ℝ (Fin n))).real A := by
  set p := (stdGaussian (EuclideanSpace ℝ (Fin n))).real A with hp
  have hCpos : 0 < C := lt_of_lt_of_le (by positivity) hC
  have hp0 : 0 ≤ p := measureReal_nonneg
  rcases eq_or_lt_of_le hp0 with h0 | h0
  · have hz : moment A = 0 := by
      rw [moment]
      apply setIntegral_measure_zero
      rw [← measureReal_eq_zero_iff]
      exact h0.symm
    calc 884 / 1000 * ‖moment A‖ ^ 2 = 0 := by rw [hz, norm_zero]; ring
      _ ≤ C * p := mul_nonneg hCpos.le hp0
  rcases le_or_gt (1 / 2) p with h1 | h1
  · have h := sq_norm_moment_le hA hC
    nlinarith [norm_nonneg (moment A), mul_le_mul_of_nonneg_left h1 hCpos.le]
  have hb : ‖moment A‖ ≤ phi (normalQuantile p) := norm_setIntegral_id_le hA ⟨h0, by linarith⟩
  set q := normalQuantile p with hqdef
  have hq : normalCdf q = p := normalCdf_normalQuantile ⟨h0, by linarith⟩
  have ht := le_one_sub_normalCdf (-q)
  rw [normalCdf_neg, hq, neg_sq] at ht
  have hz : ‖moment A‖ ^ 2 ≤ phi q ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
  rw [phi_sq] at hz
  calc 884 / 1000 * ‖moment A‖ ^ 2 ≤ 884 / 1000 * (exp (-q ^ 2) / (2 * π)) := by linarith
    _ = 9 / (8 * π) * (884 / 1000 * (4 / 9 * exp (-q ^ 2))) := by
        field_simp
        ring
    _ ≤ C * p := mul_le_mul hC (by linarith) (by positivity) hCpos.le

end B0172
