module

public import B0172.Gaussian.CircularCone
public import B0172.Gaussian.MomentBound
public import B0172.Propeller.Structure
public import B0172.Trigonometric.SineInequality
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

namespace B0172

open MeasureTheory ProbabilityTheory Real Set
open scoped RealInnerProductSpace

variable {k : ℕ}

theorem exists_circularCone_measureReal_eq {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) :
    ∃ a ∈ Icc 0 (π / 2), (π / 2 - a - sin a * cos a) / π = p := by
  have hc : ContinuousOn (fun a : ℝ ↦ (π / 2 - a - sin a * cos a) / π) (Icc 0 (π / 2)) :=
    (by fun_prop : Continuous fun a : ℝ ↦ (π / 2 - a - sin a * cos a) / π).continuousOn
  have h := intermediate_value_Icc' (by linarith [pi_pos] : (0 : ℝ) ≤ π / 2) hc
  have e0 : (π / 2 - π / 2 - sin (π / 2) * cos (π / 2)) / π = 0 := by simp
  have e1 : (π / 2 - 0 - sin 0 * cos 0) / π = 1 / 2 := by
    rw [sub_zero, sin_zero, zero_mul, sub_zero]
    field_simp
  have hmem : p ∈ Icc ((π / 2 - π / 2 - sin (π / 2) * cos (π / 2)) / π)
      ((π / 2 - 0 - sin 0 * cos 0) / π) := by
    rw [e0, e1]
    exact ⟨hp0, hp1⟩
  exact h hmem

theorem norm_moment_le_of_cone {S : Set (EuclideanSpace ℝ (Fin 4))} (hS : MeasurableSet S)
    (hc : ∀ x ∈ S, ∀ c : ℝ, 0 < c → c • x ∈ S) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ π / 2)
    (hm : (stdGaussian (EuclideanSpace ℝ (Fin 4))).real S = (π / 2 - a - sin a * cos a) / π) :
    ‖moment S‖ ≤ phi 0 * cos a ^ 3 := by
  by_cases hz : moment S = 0
  · rw [hz, norm_zero]
    exact mul_nonneg (phi_nonneg 0) (pow_nonneg (cos_nonneg_of_mem_Icc
      ⟨by linarith [pi_pos], ha1⟩) 3)
  set e := ‖moment S‖⁻¹ • moment S with he
  have he1 : ‖e‖ = 1 := norm_smul_inv_norm hz
  have hm' : (stdGaussian (EuclideanSpace ℝ (Fin 4))).real S =
      (stdGaussian (EuclideanSpace ℝ (Fin 4))).real {x | sin a * ‖x‖ ≤ ⟪e, x⟫} := by
    rw [hm, stdGaussian_real_circularCone he1 ha0 ha1]
  have h := setIntegral_inner_le_of_cone (by norm_num) hS hc e hm'
  rw [setIntegral_inner_circularCone he1 ha0 ha1, ← inner_moment, he, real_inner_smul_left,
    real_inner_self_eq_norm_sq] at h
  have hn : (0 : ℝ) < ‖moment S‖ := norm_pos_iff.2 hz
  have e1 : ‖moment S‖⁻¹ * ‖moment S‖ ^ 2 = ‖moment S‖ := by
    field_simp
  linarith

theorem mul_sq_norm_moment_le_of_dim_four {B : Fin k → Set (EuclideanSpace ℝ (Fin 4))}
    (hB : IsPartition B) (hnn : ∀ i, stdGaussian (EuclideanSpace ℝ (Fin 4)) (B i) ≠ 0)
    (hmax : ∀ B' : Fin k → Set (EuclideanSpace ℝ (Fin 4)), IsPartition B' →
      ∑ m, ‖moment (B' m)‖ ^ 2 ≤ ∑ m, ‖moment (B m)‖ ^ 2)
    (hF : 9 / (8 * π) ≤ ∑ m, ‖moment (B m)‖ ^ 2) (i : Fin k) :
    929 / 1000 * ‖moment (B i)‖ ^ 2 ≤
      (∑ m, ‖moment (B m)‖ ^ 2) * (stdGaussian (EuclideanSpace ℝ (Fin 4))).real (B i) := by
  set F := ∑ m, ‖moment (B m)‖ ^ 2 with hFdef
  set p := (stdGaussian (EuclideanSpace ℝ (Fin 4))).real (B i) with hp
  have hF0 : 0 < F := lt_of_lt_of_le (by positivity) hF
  have hp0 : 0 ≤ p := measureReal_nonneg
  rcases le_or_gt (1 / 2) p with h1 | h1
  · have h := sq_norm_moment_le (hB.1 i) hF
    nlinarith [norm_nonneg (moment (B i)), mul_le_mul_of_nonneg_left h1 hF0.le]
  set S := scoreCell (fun j ↦ moment (B j)) Finset.univ i with hSdef
  have hfilter : (Finset.univ.filter fun j ↦ stdGaussian (EuclideanSpace ℝ (Fin 4)) (B j) ≠ 0) =
      Finset.univ := Finset.filter_true_of_mem fun j _ ↦ hnn j
  have hae : B i =ᵐ[stdGaussian (EuclideanSpace ℝ (Fin 4))] S := by
    have := ae_eq_scoreCell_of_maximal (by norm_num) hB hmax (hnn i)
    rwa [hfilter] at this
  have hS : MeasurableSet S := measurableSet_scoreCell _ _ _
  have hc : ∀ x ∈ S, ∀ c : ℝ, 0 < c → c • x ∈ S := by
    intro x hx c hc
    rw [hSdef, mem_scoreCell] at hx ⊢
    intro j hj
    rw [inner_smul_right, inner_smul_right]
    exact mul_le_mul_of_nonneg_left (hx j hj) hc.le
  have hpS : (stdGaussian (EuclideanSpace ℝ (Fin 4))).real S = p :=
    (measureReal_congr hae).symm
  obtain ⟨a, ⟨ha0, ha1⟩, hpa⟩ := exists_circularCone_measureReal_eq hp0 h1.le
  have hzS : moment S = moment (B i) := by
    rw [moment, moment]
    exact setIntegral_congr_set hae.symm
  have hb := norm_moment_le_of_cone hS hc ha0 ha1 (hpS.trans hpa.symm)
  rw [hzS] at hb
  have hsq : ‖moment (B i)‖ ^ 2 ≤ cos a ^ 6 / (2 * π) := by
    have := pow_le_pow_left₀ (norm_nonneg _) hb 2
    have e : (phi 0 * cos a ^ 3) ^ 2 = cos a ^ 6 / (2 * π) := by
      rw [mul_pow, phi_zero_sq]
      ring
    linarith
  have hkey := cos_pow_six_le ha0 ha1
  have hpi := pi_pos
  have h2 : 929 * cos a ^ 6 ≤ 2250 * p := by
    rw [← hpa, ← mul_div_assoc, le_div_iff₀ hpi]
    linarith
  have e1 : 9 / (8 * π) * p - 929 / 1000 * (cos a ^ 6 / (2 * π)) =
      (2250 * p - 929 * cos a ^ 6) / 2000 * π⁻¹ := by
    ring
  have e2 : 0 ≤ (2250 * p - 929 * cos a ^ 6) / 2000 * π⁻¹ :=
    mul_nonneg (div_nonneg (by linarith) (by norm_num)) (inv_nonneg.2 hpi.le)
  have h3 : 929 / 1000 * ‖moment (B i)‖ ^ 2 ≤ 9 / (8 * π) * p := by
    nlinarith [mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 929 / 1000)]
  exact h3.trans (mul_le_mul_of_nonneg_right hF hp0)

end B0172
