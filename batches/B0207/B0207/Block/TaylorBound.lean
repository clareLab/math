module

public import B0207.Block.Taylor

@[expose] public section

namespace B0207

noncomputable section

open MeasureTheory Set Filter
open scoped RealInnerProductSpace

variable {n : ℕ}

theorem memLp_continuous_mul {q : ℝ × ℝ × ℝ → ℝ} (hq : Continuous q) {B : ℝ}
    (hB : ∀ z, |q z| ≤ B) (g : LTwo) : MemLp (fun z => q z * g z) 2 volume := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  refine MemLp.of_le ((Lp.memLp g).const_mul B)
    (hq.aestronglyMeasurable.mul (Lp.aestronglyMeasurable g)) (Eventually.of_forall fun z => ?_)
  simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hB0]
  exact mul_le_mul_of_nonneg_right (hB z) (abs_nonneg _)

theorem norm_toLTwo_mul_le {q : ℝ × ℝ × ℝ → ℝ} (hq : Continuous q) {B : ℝ}
    (hB : ∀ z, |q z| ≤ B) (g : LTwo) : ‖toLTwo (fun z => q z * g z)‖ ≤ B * ‖g‖ := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hm := memLp_continuous_mul hq hB g
  rw [toLTwo_of_memLp hm]
  have h : ‖hm.toLp (fun z => q z * g z)‖ ≤ ‖B • g‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [hm.coeFn_toLp, Lp.coeFn_smul B g] with z h1 h2
    rw [h1, h2]
    simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hB0]
    exact mul_le_mul_of_nonneg_right (hB z) (abs_nonneg _)
  rwa [norm_smul, Real.norm_eq_abs, abs_of_nonneg hB0] at h

theorem norm_derivativeCoefficient_le {Γ : (Fin n → ℝ) → ℝ} (hΓ : ContDiff ℝ 2 Γ) {γ₁ : ℝ}
    (h₁ : ∀ v, ‖fderiv ℝ Γ v‖ ≤ γ₁) {D : ℝ} (hD : 0 < D) (c : ℕ → Fin n → LTwo) (K e : ℕ) :
    ‖derivativeCoefficient Γ D c K e‖ ≤ γ₁ * coefficientNorm c e := by
  rw [derivativeCoefficient, coefficientNorm, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  exact norm_toLTwo_mul_le ((continuous_partialDerivative hΓ k).comp
    (continuous_partialSum hD c K (e + 1))) (fun z => abs_partialDerivative_le h₁ k _) (c e k)

theorem heisenbergDist_le_of_scaledTranslate_ne_zero {e : ℕ} {x z : ℝ × ℝ × ℝ}
    (hz : scaledTranslate (2 ^ e) x mollifier z ≠ 0) : heisenbergDist x z ≤ 2 ^ e / 10 := by
  by_contra h
  push Not at h
  exact hz (scaledTranslate_eq_zero (by positivity)
    (fun w hw => isTestFunction_mollifier.eq_zero_of_homogeneousNorm hw) (by linarith))

def tailWeight (c : ℕ → Fin n → LTwo) (K e : ℕ) : ℝ :=
  horizontalEnergy mollifier *
    ∑ e' ∈ Finset.Ico (e + 1) (K + 1), (2 : ℝ) ^ e / 2 ^ e' * coefficientNorm c e' / 10

theorem tailWeight_nonneg (c : ℕ → Fin n → LTwo) (K e : ℕ) : 0 ≤ tailWeight c K e := by
  have := horizontalEnergy_nonneg mollifier
  have : 0 ≤ ∑ e' ∈ Finset.Ico (e + 1) (K + 1), (2 : ℝ) ^ e / 2 ^ e' * coefficientNorm c e' / 10 :=
    Finset.sum_nonneg fun e' _ => by have := coefficientNorm_nonneg c e'; positivity
  unfold tailWeight
  positivity

theorem norm_partialSum_sub_le {D : ℝ} (hD : 0 < D) (c : ℕ → Fin n → LTwo) (K e : ℕ)
    {x z : ℝ × ℝ × ℝ} (hd : heisenbergDist x z ≤ 2 ^ e / 10) :
    ‖partialSum D c K (e + 1) x - partialSum D c K (e + 1) z‖ ≤ D⁻¹ * tailWeight c K e := by
  have hE := horizontalEnergy_nonneg mollifier
  rw [partialSum, partialSum, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc _ ≤ ∑ e' ∈ Finset.Ico (e + 1) (K + 1),
        D⁻¹ * (horizontalEnergy mollifier * coefficientNorm c e') * ((2 ^ e / 10) / 2 ^ e') := by
        refine Finset.sum_le_sum fun e' _ => ?_
        rw [norm_sub_rev]
        refine (norm_coefficientVector_sub_le hD c e' x z).trans ?_
        have := coefficientNorm_nonneg c e'
        gcongr
    _ = D⁻¹ * tailWeight c K e := by
        rw [tailWeight, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun e' _ => ?_
        ring

theorem inner_sub_derivative_eq {Γ : (Fin n → ℝ) → ℝ} (hΓ : ContDiff ℝ 2 Γ) {γ₁ : ℝ}
    (h₁ : ∀ v, ‖fderiv ℝ Γ v‖ ≤ γ₁) {D : ℝ} (hD : 0 < D) (c : ℕ → Fin n → LTwo) (K e : ℕ)
    (x : ℝ × ℝ × ℝ) :
    fderiv ℝ Γ (partialSum D c K (e + 1) x) (coefficientVector D c e x) -
      D⁻¹ * ⟪toLTwo (scaledTranslate (2 ^ e) x mollifier), derivativeCoefficient Γ D c K e⟫ =
      D⁻¹ * ∑ k, ⟪toLTwo (scaledTranslate (2 ^ e) x mollifier), toLTwo fun z =>
        (partialDerivative Γ k (partialSum D c K (e + 1) x) -
          partialDerivative Γ k (partialSum D c K (e + 1) z)) * c e k z⟫ := by
  set ρ := toLTwo (scaledTranslate (2 ^ e) x mollifier)
  have hq : ∀ k, Continuous fun z => partialDerivative Γ k (partialSum D c K (e + 1) z) :=
    fun k => (continuous_partialDerivative hΓ k).comp (continuous_partialSum hD c K (e + 1))
  have hsplit : ∀ k, (toLTwo fun z =>
      (partialDerivative Γ k (partialSum D c K (e + 1) x) -
        partialDerivative Γ k (partialSum D c K (e + 1) z)) * c e k z) =
      partialDerivative Γ k (partialSum D c K (e + 1) x) • c e k -
        toLTwo fun z => partialDerivative Γ k (partialSum D c K (e + 1) z) * c e k z := by
    intro k
    have hm := memLp_continuous_mul (hq k) (fun z => abs_partialDerivative_le h₁ k _) (c e k)
    have e1 : (fun z => (partialDerivative Γ k (partialSum D c K (e + 1) x) -
        partialDerivative Γ k (partialSum D c K (e + 1) z)) * c e k z) =
        partialDerivative Γ k (partialSum D c K (e + 1) x) • ⇑(c e k) -
          fun z => partialDerivative Γ k (partialSum D c K (e + 1) z) * c e k z := by
      funext z
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [e1, toLTwo_sub ((Lp.memLp (c e k)).const_smul _) hm, toLTwo_smul _ (Lp.memLp (c e k)),
      toLTwo_coeFn]
  simp only [hsplit, inner_sub_right, real_inner_smul_right, Finset.sum_sub_distrib,
    derivativeCoefficient, inner_sum, fderiv_apply_eq_sum, coefficientVector, scaleFunctional,
    mul_sub, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem abs_inner_partialDerivative_sub_le {Γ : (Fin n → ℝ) → ℝ} (hΓ : ContDiff ℝ 2 Γ)
    {γ₁ γ₂ : ℝ} (h₁ : ∀ v, ‖fderiv ℝ Γ v‖ ≤ γ₁) (h₂ : ∀ v, ‖fderiv ℝ (fderiv ℝ Γ) v‖ ≤ γ₂)
    {D : ℝ} (hD : 0 < D) (c : ℕ → Fin n → LTwo) (K e : ℕ) (x : ℝ × ℝ × ℝ) (k : Fin n) :
    |⟪toLTwo (scaledTranslate (2 ^ e) x mollifier), toLTwo fun z =>
        (partialDerivative Γ k (partialSum D c K (e + 1) x) -
          partialDerivative Γ k (partialSum D c K (e + 1) z)) * c e k z⟫| ≤
      γ₂ * (D⁻¹ * tailWeight c K e) * ‖c e k‖ := by
  have hγ : 0 ≤ γ₂ := (norm_nonneg (fderiv ℝ (fderiv ℝ Γ) 0)).trans (h₂ 0)
  have hρ := memLp_scaledTranslate (r := 2 ^ e) (by positivity) x isTestFunction_mollifier
  have hq : Continuous fun z => partialDerivative Γ k (partialSum D c K (e + 1) x) -
      partialDerivative Γ k (partialSum D c K (e + 1) z) :=
    continuous_const.sub
      ((continuous_partialDerivative hΓ k).comp (continuous_partialSum hD c K (e + 1)))
  have hm := memLp_continuous_mul hq (B := γ₁ + γ₁) (fun z => (abs_sub _ _).trans
    (add_le_add (abs_partialDerivative_le h₁ k _) (abs_partialDerivative_le h₁ k _))) (c e k)
  have hC : 0 ≤ γ₂ * (D⁻¹ * tailWeight c K e) := by
    have := tailWeight_nonneg c K e
    have := inv_pos.mpr hD
    positivity
  rw [inner_toLTwo hρ hm]
  refine (abs_integral_mul_le_of_le hρ (Lp.memLp (c e k)) hC fun z => ?_).trans ?_
  · by_cases hz : scaledTranslate (2 ^ e) x mollifier z = 0
    · rw [hz]
      simp only [zero_mul, abs_zero, mul_zero, le_refl]
    · have hd := heisenbergDist_le_of_scaledTranslate_ne_zero hz
      have h1 := abs_partialDerivative_sub_le hΓ h₂ k (partialSum D c K (e + 1) z)
        (partialSum D c K (e + 1) x)
      have h2 := norm_partialSum_sub_le hD c K e hd
      rw [abs_mul, abs_mul]
      have h3 : |partialDerivative Γ k (partialSum D c K (e + 1) x) -
          partialDerivative Γ k (partialSum D c K (e + 1) z)| ≤
          γ₂ * (D⁻¹ * tailWeight c K e) :=
        h1.trans (mul_le_mul_of_nonneg_left h2 hγ)
      calc _ = |scaledTranslate (2 ^ e) x mollifier z| *
            |partialDerivative Γ k (partialSum D c K (e + 1) x) -
              partialDerivative Γ k (partialSum D c K (e + 1) z)| * |c e k z| := by ring
        _ ≤ |scaledTranslate (2 ^ e) x mollifier z| * (γ₂ * (D⁻¹ * tailWeight c K e)) *
            |c e k z| := by gcongr
        _ = _ := by ring
  · rw [norm_toLTwo_scaledTranslate (by positivity) x isTestFunction_mollifier,
      lTwoNorm_mollifier, toLTwo_coeFn, one_mul]
theorem sum_tailWeight_mul_le (c : ℕ → Fin n → LTwo) (K : ℕ) :
    ∑ e ∈ Finset.range (K + 1), tailWeight c K e * coefficientNorm c e ≤
      horizontalEnergy mollifier * ∑ e ∈ Finset.range (K + 1), coefficientNorm c e ^ 2 := by
  have hE := horizontalEnergy_nonneg mollifier
  have h := sum_sum_two_pow_div_mul_le (fun e => coefficientNorm c e) (K + 1)
  have heq : ∑ e ∈ Finset.range (K + 1), tailWeight c K e * coefficientNorm c e =
      horizontalEnergy mollifier / 10 * ∑ e ∈ Finset.range (K + 1),
        ∑ e' ∈ Finset.Ico (e + 1) (K + 1),
          (2 : ℝ) ^ e / 2 ^ e' * (coefficientNorm c e * coefficientNorm c e') := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [tailWeight, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e' _ => ?_
    ring
  have hs : 0 ≤ ∑ e ∈ Finset.range (K + 1), coefficientNorm c e ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [heq]
  have h10 : 0 ≤ horizontalEnergy mollifier / 10 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h h10]

theorem abs_taylor_model_le {Γ : (Fin n → ℝ) → ℝ} (hΓ : ContDiff ℝ 2 Γ) (hΓ0 : Γ 0 = 0)
    {γ₁ γ₂ : ℝ} (h₁ : ∀ v, ‖fderiv ℝ Γ v‖ ≤ γ₁) (h₂ : ∀ v, ‖fderiv ℝ (fderiv ℝ Γ) v‖ ≤ γ₂)
    {D : ℝ} (hD : 0 < D) (c : ℕ → Fin n → LTwo) (K : ℕ) (x : ℝ × ℝ × ℝ) :
    |Γ (partialSum D c K 0 x) - ∑ e ∈ Finset.range (K + 1), D⁻¹ *
        ⟪toLTwo (scaledTranslate (2 ^ e) x mollifier), derivativeCoefficient Γ D c K e⟫| ≤
      γ₂ * (1 + horizontalEnergy mollifier) *
        (D⁻¹ ^ 2 * ∑ e ∈ Finset.range (K + 1), coefficientNorm c e ^ 2) := by
  have hγ : 0 ≤ γ₂ := (norm_nonneg (fderiv ℝ (fderiv ℝ Γ) 0)).trans (h₂ 0)
  have hE := horizontalEnergy_nonneg mollifier
  have hDi := inv_pos.mpr hD
  set T : ℕ → ℝ := fun e => D⁻¹ *
    ⟪toLTwo (scaledTranslate (2 ^ e) x mollifier), derivativeCoefficient Γ D c K e⟫
  have hlast : partialSum D c K (K + 1) x = 0 := by simp [partialSum]
  have htel : Γ (partialSum D c K 0 x) = ∑ e ∈ Finset.range (K + 1),
      (Γ (partialSum D c K e x) - Γ (partialSum D c K (e + 1) x)) := by
    rw [Finset.sum_range_sub', hlast, hΓ0, sub_zero]
  have hterm : ∀ e ∈ Finset.range (K + 1),
      |Γ (partialSum D c K e x) - Γ (partialSum D c K (e + 1) x) - T e| ≤
        γ₂ * (D⁻¹ ^ 2 * coefficientNorm c e ^ 2) +
          γ₂ * (D⁻¹ ^ 2 * (tailWeight c K e * coefficientNorm c e)) := by
    intro e he
    have hsplit : partialSum D c K e x =
        partialSum D c K (e + 1) x + coefficientVector D c e x := by
      simp only [partialSum]
      rw [Finset.sum_eq_sum_Ico_succ_bot (by simpa using he), add_comm]
    have hA := abs_taylor_two_le hΓ h₂ (partialSum D c K (e + 1) x) (coefficientVector D c e x)
    have hu := norm_coefficientVector_le hD c e x
    have hu2 : ‖coefficientVector D c e x‖ ^ 2 ≤ (D⁻¹ * coefficientNorm c e) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hu 2
    have hB := inner_sub_derivative_eq hΓ h₁ hD c K e x
    have hBb : |D⁻¹ * ∑ k, ⟪toLTwo (scaledTranslate (2 ^ e) x mollifier), toLTwo fun z =>
        (partialDerivative Γ k (partialSum D c K (e + 1) x) -
          partialDerivative Γ k (partialSum D c K (e + 1) z)) * c e k z⟫| ≤
        γ₂ * (D⁻¹ ^ 2 * (tailWeight c K e * coefficientNorm c e)) := by
      rw [abs_mul, abs_of_pos hDi]
      calc _ ≤ D⁻¹ * ∑ k, γ₂ * (D⁻¹ * tailWeight c K e) * ‖c e k‖ :=
            mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun k _ =>
                abs_inner_partialDerivative_sub_le hΓ h₁ h₂ hD c K e x k)) hDi.le
        _ = _ := by
            rw [← Finset.mul_sum, coefficientNorm]
            ring
    have hid : Γ (partialSum D c K e x) - Γ (partialSum D c K (e + 1) x) - T e =
        (Γ (partialSum D c K (e + 1) x + coefficientVector D c e x) -
          Γ (partialSum D c K (e + 1) x) -
          fderiv ℝ Γ (partialSum D c K (e + 1) x) (coefficientVector D c e x)) +
        (fderiv ℝ Γ (partialSum D c K (e + 1) x) (coefficientVector D c e x) - T e) := by
      rw [hsplit]
      ring
    rw [hid]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · refine hA.trans ?_
      calc γ₂ * ‖coefficientVector D c e x‖ ^ 2 ≤ γ₂ * (D⁻¹ * coefficientNorm c e) ^ 2 :=
            mul_le_mul_of_nonneg_left hu2 hγ
        _ = _ := by ring
    · simp only [T]
      rw [hB]
      exact hBb
  have hsum : Γ (partialSum D c K 0 x) - ∑ e ∈ Finset.range (K + 1), T e =
      ∑ e ∈ Finset.range (K + 1),
        (Γ (partialSum D c K e x) - Γ (partialSum D c K (e + 1) x) - T e) := by
    rw [htel, ← Finset.sum_sub_distrib]
  have hts := sum_tailWeight_mul_le c K
  have hs : 0 ≤ ∑ e ∈ Finset.range (K + 1), coefficientNorm c e ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  change |Γ (partialSum D c K 0 x) - ∑ e ∈ Finset.range (K + 1), T e| ≤ _
  rw [hsum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum]
  have hD2 : 0 ≤ D⁻¹ ^ 2 := sq_nonneg _
  have := mul_le_mul_of_nonneg_left hts hD2
  have := mul_le_mul_of_nonneg_left this hγ
  nlinarith [mul_nonneg hγ (mul_nonneg hD2 hs), mul_nonneg hE hs]

end

end B0207
