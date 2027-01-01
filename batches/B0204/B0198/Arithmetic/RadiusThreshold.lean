module

public import B0198.Arithmetic.WeightedCancellation
public import B0198.Arithmetic.NegativeReciprocals

@[expose] public section

namespace B0198.Arithmetic

open NumberField Module Finset Units.dirichletUnitTheorem
open scoped Classical

variable {K : Type*} [Field K] [NumberField K]

noncomputable def discriminantModulus (m : IntegralIdeal K) :=
  2 * absoluteDiscriminant K * idealNorm m

theorem discriminantModulus_one (m : IntegralIdeal K) : 1 ≤ discriminantModulus m :=
  one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le one_le_two (one_le_absoluteDiscriminant K))
    (one_le_idealNorm m)

theorem residueRadius_le (m : IntegralIdeal K) :
    residueRadius m ≤ 2 ^ finrank ℚ K * discriminantModulus m := by
  have hd := one_le_absoluteDiscriminant K
  have hl : Real.sqrt (absoluteDiscriminant K) ≤ 2 * absoluteDiscriminant K := by
    nlinarith [Real.sq_sqrt (zero_le_one.trans hd)]
  unfold residueRadius discriminantModulus
  rw [mul_assoc, mul_comm (idealNorm m)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hl (idealNorm_pos _).le)
    (by positivity)

theorem radiusThreshold (n : ℕ) {z : ℂ} {C : ℝ} (hz : 0 < ‖z‖) (hc : 0 < C) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ (K : Type*) [Field K] [NumberField K], finrank ℚ K = n →
      ∀ m : IntegralIdeal K, residueRadius m ≤ T * discriminantModulus m ∧
        2 * C * (residueRadius m / (T * discriminantModulus m)) ≤ ‖z‖ := by
  let T := 2 ^ n * (1 + 2 * C / ‖z‖)
  have he : (2 : ℝ) ^ n ≤ T :=
    le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))
  have ht := (one_le_pow₀ (one_le_two : (1 : ℝ) ≤ 2)).trans he
  refine ⟨T, ht, fun K _ _ hK m => ?_⟩
  have hp := one_pos.trans_le (discriminantModulus_one m)
  have hr := residueRadius_le m
  rw [hK] at hr
  refine ⟨hr.trans (mul_le_mul_of_nonneg_right he hp.le), ?_⟩
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 2 * C)).trans ?_
  unfold T
  field_simp
  nlinarith

theorem scaled_weightedSum_bound {W : ℝ → ℂ} {A R C : ℝ} {p : ℕ} {z : ℂ}
    {B : logSpace K → ℝ} (h : SignedEstimate B W z p C)
    (χ : RayCharacter K) [Fintype (RayClass χ.modulus)] (hn : χ.Nonprincipal)
    (hr : 0 < R) (hR : residueRadius χ.modulus ≤ R)
    (ha : 0 < A) (h0 : W 0 = 0) (hw : ∀ x, A < x → W x = 0) :
    ‖weightedSum χ W (R ^ finrank ℚ K)‖ * R ^ p ≤
      Fintype.card (RayClass χ.modulus) * rayMass χ.modulus B *
        C * residueRadius χ.modulus ^ p * R ^ finrank ℚ K := by
  refine (mul_le_mul_of_nonneg_right (weightedSum_bound χ rfl hn h hr rfl hR ha h0 hw)
    (pow_nonneg hr.le p)).trans_eq ?_
  rw [div_pow]
  field_simp

end B0198.Arithmetic
