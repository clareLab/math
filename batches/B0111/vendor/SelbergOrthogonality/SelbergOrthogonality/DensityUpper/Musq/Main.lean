module

public import SelbergOrthogonality.DensityUpper.Musq.Basic
public import SelbergOrthogonality.DensityUpper.Musq.Inverse
public import SelbergOrthogonality.DensityUpper.Musq.Euler

@[expose] public section

noncomputable section
open Real Finset
namespace Selberg

theorem Member.meanSquare_inverse {a μ : Coeff} (ha : Member a) (h : a * μ = 1) :
    MeanSquare μ := by
  obtain ⟨θ, C, b, hb, hν⟩ := ha.inverse
  have hμ : μ = complete (fun p => logCoeff (fun j => -b p j)) := by
    calc μ = (complete (fun p => logCoeff (fun j => -b p j)) * a) * μ := by
          rw [mul_comm _ a, hν, one_mul]
      _ = _ := by rw [mul_assoc, h, mul_one]
  have hmult : μ.IsMultiplicative := hμ ▸ complete_mult _
  have hpp (p : ℕ) (hp : p.Prime) (j : ℕ) : μ (p ^ j) = logCoeff (fun i => -b p i) j := by
    rw [hμ, complete_pp hp (logCoeff_zero _)]
  intro η hη
  obtain ⟨A, hA⟩ := ha.ramanujan (η / 4) (by positivity)
  have hA₀ : 0 ≤ A := by simpa using (norm_nonneg _).trans (hA 1)
  obtain ⟨D, hD, hDb⟩ := prime_sum_bound
    (K := exp (C * ((2 : ℝ) ^ (θ - 1 / 2) / (1 - (2 : ℝ) ^ (θ - 1 / 2))))) hA₀ hη
  have hu (p : ℕ) (hp : p.Prime) := hDb (p : ℝ) (by exact_mod_cast hp.two_le)
    (fun j => ‖μ (p ^ j)‖ ^ 2 / ((p ^ j : ℕ) : ℝ) ^ (1 + η)) (fun j => by positivity)
    (fun j => prime_power_weight hp.pos j (by rw [hpp p hp]; exact (hb p hp).neg.coefficient_sq j))
    (fun j => (prime_power_weight hp.pos j (W := 1)
      (T := (A + 1) ^ 2 * ((p : ℝ) ^ (η / 4)) ^ 2) (by
        rw [one_mul, show ((A + 1) ^ 2 * ((p : ℝ) ^ (η / 4)) ^ 2) ^ j =
          (((A + 1) * (p : ℝ) ^ (η / 4)) ^ j) ^ 2 by
            rw [← mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 j]]
        exact pow_le_pow_left₀ (norm_nonneg _)
          (inverse_bound h ha.mult.map_one hA₀ hA hp j) 2)).trans_eq (one_mul _))
  refine summable_of_prime_powers (fun n => by positivity) (by simp) (by simp [hmult.map_one])
    (fun {m n} hmn => ?_) (fun p hp => (hu p hp).1) hD (by positivity : 0 < η / 4)
    (fun p hp => (hu p hp).2)
  rw [hmult.map_mul_of_coprime hmn, norm_mul, mul_pow, Nat.cast_mul,
    mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), mul_div_mul_comm]

end Selberg
