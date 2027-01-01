module

public import B0207.Block.TaylorBound
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

namespace B0207

noncomputable section

open MeasureTheory Set Filter
open scoped RealInnerProductSpace

def modelCoefficient (K : ℕ) (a : ModelHilbert K) (i : Fin 2) (e : ℕ) : LTwo :=
  if h : e < K + 1 then ∑ j : Fin 2, choleskyFactor j i • a (⟨e, h⟩, j) else 0

theorem inner_modelVector_eq_sum (K : ℕ) (a : ModelHilbert K) (x : ℝ × ℝ × ℝ) (i : Fin 2) :
    ⟪a, modelVector K x i⟫ = ∑ e ∈ Finset.range (K + 1),
      ⟪toLTwo (scaledTranslate (2 ^ e) x mollifier), modelCoefficient K a i e⟫ := by
  rw [← Fin.sum_univ_eq_sum_range (fun e => ⟪toLTwo (scaledTranslate (2 ^ e) x mollifier),
    modelCoefficient K a i e⟫), PiLp.inner_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [modelCoefficient, e.isLt, ↓reduceDIte, Fin.eta, inner_sum, modelVector,
    PiLp.toLp_apply, real_inner_smul_right]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_comm]

def choleskySum : ℝ :=
  ∑ j : Fin 2, ∑ i : Fin 2, |choleskyFactor j i|

theorem abs_choleskyFactor_le (j i : Fin 2) : |choleskyFactor j i| ≤ choleskySum := by
  have h1 : |choleskyFactor j i| ≤ ∑ i' : Fin 2, |choleskyFactor j i'| :=
    Finset.single_le_sum (f := fun i' => |choleskyFactor j i'|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)
  have h2 : ∑ i' : Fin 2, |choleskyFactor j i'| ≤ choleskySum :=
    Finset.single_le_sum (f := fun j' => ∑ i' : Fin 2, |choleskyFactor j' i'|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  exact h1.trans h2

theorem choleskySum_nonneg : 0 ≤ choleskySum :=
  (abs_nonneg _).trans (abs_choleskyFactor_le 0 0)

theorem sum_norm_modelCoefficient_sq_le (K : ℕ) (a : ModelHilbert K) (i : Fin 2) :
    ∑ e ∈ Finset.range (K + 1), ‖modelCoefficient K a i e‖ ^ 2 ≤
      2 * choleskySum ^ 2 * ‖a‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type, Finset.mul_sum,
    ← Fin.sum_univ_eq_sum_range (fun e => ‖modelCoefficient K a i e‖ ^ 2)]
  refine Finset.sum_le_sum fun e _ => ?_
  simp only [modelCoefficient, e.isLt, ↓reduceDIte, Fin.eta]
  have hR := choleskySum_nonneg
  have h1 : ‖∑ j : Fin 2, choleskyFactor j i • a (e, j)‖ ≤
      choleskySum * ∑ j : Fin 2, ‖a (e, j)‖ := by
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (abs_choleskyFactor_le j i) (norm_nonneg _)
  have h2 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j : Fin 2 => ‖a (e, j)‖)
  simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat] at h2
  have h3 : ‖∑ j : Fin 2, choleskyFactor j i • a (e, j)‖ ^ 2 ≤
      (choleskySum * ∑ j : Fin 2, ‖a (e, j)‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  calc _ ≤ (choleskySum * ∑ j : Fin 2, ‖a (e, j)‖) ^ 2 := h3
    _ = choleskySum ^ 2 * (∑ j : Fin 2, ‖a (e, j)‖) ^ 2 := by ring
    _ ≤ choleskySum ^ 2 * (2 * ∑ j : Fin 2, ‖a (e, j)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ = 2 * choleskySum ^ 2 * ∑ j : Fin 2, ‖a (e, j)‖ ^ 2 := by ring

def modelSolution (K : ℕ) (c : ℕ → LTwo) (j : Fin 2) : ModelHilbert K :=
  WithLp.toLp 2 fun p =>
    if p.2 = 0 then (choleskyFactor 0 0)⁻¹ • (if j = 0 then c p.1 else 0)
    else (choleskyFactor 1 1)⁻¹ • ((if j = 1 then c p.1 else 0) -
      choleskyFactor 0 1 • ((choleskyFactor 0 0)⁻¹ • (if j = 0 then c p.1 else 0)))

theorem modelCoefficient_modelSolution (K : ℕ) (c : ℕ → LTwo) (i j : Fin 2) {e : ℕ}
    (he : e < K + 1) :
    modelCoefficient K (modelSolution K c j) i e = if i = j then c e else 0 := by
  have h0 := choleskyFactor_zero_zero_pos.ne'
  have h1 := choleskyFactor_one_one_pos.ne'
  have h10 : choleskyFactor 1 0 = 0 := by simp [choleskyFactor]
  simp only [modelCoefficient, he, ↓reduceDIte, modelSolution, PiLp.toLp_apply,
    Fin.sum_univ_two, Fin.isValue, one_ne_zero, ↓reduceIte]
  fin_cases i <;> fin_cases j <;>
    simp [h10, smul_smul, h0, h1, mul_inv_cancel₀]

def solutionConstant : ℝ :=
  (choleskyFactor 0 0)⁻¹ + (choleskyFactor 1 1)⁻¹ * (1 + |choleskyFactor 0 1| *
    (choleskyFactor 0 0)⁻¹)

theorem norm_modelSolution_sq_le (K : ℕ) (c : ℕ → LTwo) (j : Fin 2) :
    ‖modelSolution K c j‖ ^ 2 ≤
      2 * solutionConstant ^ 2 * ∑ e ∈ Finset.range (K + 1), ‖c e‖ ^ 2 := by
  have h0 := choleskyFactor_zero_zero_pos
  have h1 := choleskyFactor_one_one_pos
  have hS0 : 0 ≤ (choleskyFactor 0 0)⁻¹ := (inv_pos.mpr h0).le
  have hS1 : 0 ≤ (choleskyFactor 1 1)⁻¹ * (1 + |choleskyFactor 0 1| * (choleskyFactor 0 0)⁻¹) := by
    have := inv_pos.mpr h1
    positivity
  have hcomp : ∀ p : Fin (K + 1) × Fin 2, ‖modelSolution K c j p‖ ≤ solutionConstant * ‖c p.1‖ := by
    intro p
    have hsel : ∀ i : Fin 2, ‖(if j = i then c p.1 else 0)‖ ≤ ‖c p.1‖ := fun i => by
      split_ifs <;> simp
    simp only [modelSolution, PiLp.toLp_apply]
    by_cases hp : p.2 = 0
    · simp only [hp, ↓reduceIte]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h0)]
      calc _ ≤ (choleskyFactor 0 0)⁻¹ * ‖c p.1‖ :=
            mul_le_mul_of_nonneg_left (hsel 0) hS0
        _ ≤ solutionConstant * ‖c p.1‖ := by
            unfold solutionConstant
            nlinarith [norm_nonneg (c p.1)]
    · simp only [hp, ↓reduceIte]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h1)]
      have hA : ‖(if j = 1 then c p.1 else 0) - choleskyFactor 0 1 •
          ((choleskyFactor 0 0)⁻¹ • (if j = 0 then c p.1 else 0))‖ ≤
          (1 + |choleskyFactor 0 1| * (choleskyFactor 0 0)⁻¹) * ‖c p.1‖ := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr h0)]
        have e1 := hsel 1
        have e0 := hsel 0
        have : |choleskyFactor 0 1| * ((choleskyFactor 0 0)⁻¹ *
            ‖(if j = 0 then c p.1 else 0)‖) ≤
            |choleskyFactor 0 1| * ((choleskyFactor 0 0)⁻¹ * ‖c p.1‖) := by
          gcongr
        nlinarith [norm_nonneg (c p.1)]
      calc _ ≤ (choleskyFactor 1 1)⁻¹ *
            ((1 + |choleskyFactor 0 1| * (choleskyFactor 0 0)⁻¹) * ‖c p.1‖) :=
            mul_le_mul_of_nonneg_left hA (inv_pos.mpr h1).le
        _ ≤ solutionConstant * ‖c p.1‖ := by
            unfold solutionConstant
            nlinarith [norm_nonneg (c p.1)]
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type,
    ← Fin.sum_univ_eq_sum_range (fun e => ‖c e‖ ^ 2), Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ => ?_
  rw [Fin.sum_univ_two]
  have a0 := pow_le_pow_left₀ (norm_nonneg _) (hcomp (e, 0)) 2
  have a1 := pow_le_pow_left₀ (norm_nonneg _) (hcomp (e, 1)) 2
  simp only at a0 a1
  nlinarith
theorem abs_sub_le_lipschitz {n : ℕ} {Γ : (Fin n → ℝ) → ℝ} (hΓ : ContDiff ℝ 2 Γ) {γ₁ : ℝ}
    (h₁ : ∀ v, ‖fderiv ℝ Γ v‖ ≤ γ₁) (u v : Fin n → ℝ) : |Γ u - Γ v| ≤ γ₁ * ‖u - v‖ := by
  have hd1 : Differentiable ℝ Γ := hΓ.differentiable (by norm_num)
  have := Convex.norm_image_sub_le_of_norm_fderiv_le (fun x _ => hd1 x) (fun x _ => h₁ x)
    convex_univ (mem_univ v) (mem_univ u)
  rwa [Real.norm_eq_abs] at this

theorem exists_linearisation {n : ℕ} {Γ : (Fin n → ℝ) → ℝ} (hΓ : ContDiff ℝ 2 Γ)
    (hΓ0 : Γ 0 = 0) {γ₁ γ₂ : ℝ} (h₁ : ∀ v, ‖fderiv ℝ Γ v‖ ≤ γ₁)
    (h₂ : ∀ v, ‖fderiv ℝ (fderiv ℝ Γ) v‖ ≤ γ₂) {M : ℝ} (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : ℕ) (D : ℝ), 1 ≤ D → ∀ (a : Fin n → BlockHilbert K)
      (d : Fin n → Fin 2), (∀ k, ‖a k‖ ≤ M) → ∀ j : Fin 2, ∃ b : BlockHilbert K, ‖b‖ ≤ C ∧
        ∀ x, |⟪b, blockVector K x j⟫ / D - Γ (fun k => ⟪a k, blockVector K x (d k)⟫ / D)| ≤
          C / D ∧ ∀ j', j' ≠ j → |⟪b, blockVector K x j'⟫ / D| ≤ C / D := by
  have hγ₁ : 0 ≤ γ₁ := (norm_nonneg (fderiv ℝ Γ 0)).trans (h₁ 0)
  have hγ₂ : 0 ≤ γ₂ := (norm_nonneg (fderiv ℝ (fderiv ℝ Γ) 0)).trans (h₂ 0)
  have hE := horizontalEnergy_nonneg mollifier
  have hkB := kernelBound_nonneg
  have hR := choleskySum_nonneg
  set S : ℝ := (n : ℝ) * ((n : ℝ) * (2 * choleskySum ^ 2 * M ^ 2))
  have hS : 0 ≤ S := by positivity
  set Bb : ℝ := Real.sqrt (2 * solutionConstant ^ 2 * (γ₁ ^ 2 * S))
  have hBb : 0 ≤ Bb := Real.sqrt_nonneg _
  set C : ℝ := Bb + Real.sqrt kernelBound * Bb + γ₂ * (1 + horizontalEnergy mollifier) * S +
    γ₁ * (Real.sqrt kernelBound * M)
  have hsk := Real.sqrt_nonneg kernelBound
  have h1C : Real.sqrt kernelBound * Bb ≤ C := by
    have : 0 ≤ γ₂ * (1 + horizontalEnergy mollifier) * S := by positivity
    have : 0 ≤ γ₁ * (Real.sqrt kernelBound * M) := by positivity
    linarith
  refine ⟨C, by positivity, fun K D hD a d ha j => ?_⟩
  have hD0 : 0 < D := lt_of_lt_of_le one_pos hD
  choose a0 ha0n ha0e using fun k => exists_model_transfer K (a k)
  set c : ℕ → Fin n → LTwo := fun e k => modelCoefficient K (a0 k) (d k) e
  have hF0 : ∀ x, (fun k => ⟪a0 k, modelVector K x (d k)⟫ / D) = partialSum D c K 0 x := by
    intro x
    funext k
    rw [partialSum, Finset.sum_apply, ← Finset.range_eq_Ico, inner_modelVector_eq_sum,
      Finset.sum_div]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [coefficientVector, scaleFunctional, c]
    ring
  have hσ : ∑ e ∈ Finset.range (K + 1), coefficientNorm c e ^ 2 ≤ S := by
    have hstep : ∀ e, coefficientNorm c e ^ 2 ≤ n * ∑ k, ‖c e k‖ ^ 2 := by
      intro e
      have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun k : Fin n => ‖c e k‖)
      simpa [coefficientNorm] using this
    calc _ ≤ ∑ e ∈ Finset.range (K + 1), (n : ℝ) * ∑ k, ‖c e k‖ ^ 2 :=
          Finset.sum_le_sum fun e _ => hstep e
      _ = (n : ℝ) * ∑ k, ∑ e ∈ Finset.range (K + 1), ‖c e k‖ ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ (n : ℝ) * ∑ _k : Fin n, 2 * choleskySum ^ 2 * M ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (by positivity)
          refine (sum_norm_modelCoefficient_sq_le K (a0 k) (d k)).trans ?_
          have := (ha0n k).trans (ha k)
          have := pow_le_pow_left₀ (norm_nonneg _) this 2
          exact mul_le_mul_of_nonneg_left this (by positivity)
      _ = S := by simp [S]
  set c' : ℕ → LTwo := fun e => derivativeCoefficient Γ D c K e
  set b0 := modelSolution K c' j
  have hb0 : ∀ x i, ⟪b0, modelVector K x i⟫ = if i = j then ∑ e ∈ Finset.range (K + 1),
      ⟪toLTwo (scaledTranslate (2 ^ e) x mollifier), c' e⟫ else 0 := by
    intro x i
    rw [inner_modelVector_eq_sum]
    have : ∀ e ∈ Finset.range (K + 1),
        ⟪toLTwo (scaledTranslate (2 ^ e) x mollifier), modelCoefficient K b0 i e⟫ =
        if i = j then ⟪toLTwo (scaledTranslate (2 ^ e) x mollifier), c' e⟫ else 0 := by
      intro e he
      rw [modelCoefficient_modelSolution K c' i j (Finset.mem_range.mp he)]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl this]
    split_ifs <;> simp
  have hb0n : ‖b0‖ ≤ Bb := by
    refine Real.le_sqrt_of_sq_le ((norm_modelSolution_sq_le K c' j).trans ?_)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ∑ e ∈ Finset.range (K + 1), ‖c' e‖ ^ 2 ≤
          ∑ e ∈ Finset.range (K + 1), γ₁ ^ 2 * coefficientNorm c e ^ 2 := by
          refine Finset.sum_le_sum fun e _ => ?_
          rw [← mul_pow]
          exact pow_le_pow_left₀ (norm_nonneg _)
            (norm_derivativeCoefficient_le hΓ h₁ hD0 c K e) 2
      _ ≤ γ₁ ^ 2 * S := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left hσ (sq_nonneg _)
  obtain ⟨b, hbn, hbe⟩ := exists_block_transfer K b0
  have hBC : Bb ≤ C := by
    have := mul_nonneg hsk hBb
    have : 0 ≤ γ₂ * (1 + horizontalEnergy mollifier) * S := by positivity
    have : 0 ≤ γ₁ * (Real.sqrt kernelBound * M) := by positivity
    linarith
  refine ⟨b, hbn.trans (hb0n.trans hBC), fun x => ⟨?_, fun j' hj' => ?_⟩⟩
  · have e1 : |⟪b, blockVector K x j⟫ / D - ⟪b0, modelVector K x j⟫ / D| ≤
        Real.sqrt kernelBound * Bb / D := by
      rw [← sub_div, abs_div, abs_of_pos hD0, abs_sub_comm]
      exact div_le_div_of_nonneg_right ((hbe x j).trans
        (mul_le_mul_of_nonneg_left hb0n hsk)) hD0.le
    have e2 : |⟪b0, modelVector K x j⟫ / D - Γ (partialSum D c K 0 x)| ≤
        γ₂ * (1 + horizontalEnergy mollifier) * S / D := by
      rw [hb0 x j]
      simp only [↓reduceIte]
      rw [abs_sub_comm, Finset.sum_div]
      have hT := abs_taylor_model_le hΓ hΓ0 h₁ h₂ hD0 c K x
      have hsum : ∑ e ∈ Finset.range (K + 1),
          ⟪toLTwo (scaledTranslate (2 ^ e) x mollifier), c' e⟫ / D =
          ∑ e ∈ Finset.range (K + 1), D⁻¹ *
            ⟪toLTwo (scaledTranslate (2 ^ e) x mollifier), derivativeCoefficient Γ D c K e⟫ :=
        Finset.sum_congr rfl fun e _ => by rw [div_eq_inv_mul]
      rw [hsum]
      refine hT.trans ?_
      have hDi : D⁻¹ ^ 2 ≤ D⁻¹ := by
        rw [sq]
        exact mul_le_of_le_one_left (inv_pos.mpr hD0).le (inv_le_one_of_one_le₀ hD)
      have hs0 : 0 ≤ ∑ e ∈ Finset.range (K + 1), coefficientNorm c e ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have : D⁻¹ ^ 2 * ∑ e ∈ Finset.range (K + 1), coefficientNorm c e ^ 2 ≤ D⁻¹ * S :=
        mul_le_mul hDi hσ hs0 (inv_pos.mpr hD0).le
      calc _ ≤ γ₂ * (1 + horizontalEnergy mollifier) * (D⁻¹ * S) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = _ := by ring
    have e3 : |Γ (partialSum D c K 0 x) - Γ (fun k => ⟪a k, blockVector K x (d k)⟫ / D)| ≤
        γ₁ * (Real.sqrt kernelBound * M) / D := by
      rw [← hF0 x]
      refine (abs_sub_le_lipschitz hΓ h₁ _ _).trans ?_
      have hn : ‖(fun k => ⟪a0 k, modelVector K x (d k)⟫ / D) -
          fun k => ⟪a k, blockVector K x (d k)⟫ / D‖ ≤ Real.sqrt kernelBound * M / D := by
        refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k => ?_
        rw [Pi.sub_apply, Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos hD0, abs_sub_comm]
        exact div_le_div_of_nonneg_right ((ha0e k x (d k)).trans
          (mul_le_mul_of_nonneg_left (ha k) hsk)) hD0.le
      calc _ ≤ γ₁ * (Real.sqrt kernelBound * M / D) := mul_le_mul_of_nonneg_left hn hγ₁
        _ = _ := by ring
    have htot := (abs_sub_le _ (⟪b0, modelVector K x j⟫ / D) _).trans
      (add_le_add e1 ((abs_sub_le _ (Γ (partialSum D c K 0 x)) _).trans (add_le_add e2 e3)))
    refine htot.trans ?_
    rw [← add_div, ← add_div, div_le_div_iff_of_pos_right hD0]
    linarith
  · have h0 : ⟪b0, modelVector K x j'⟫ = 0 := by
      rw [hb0 x j']
      simp only [hj', ↓reduceIte]
    rw [abs_div, abs_of_pos hD0]
    refine div_le_div_of_nonneg_right ?_ hD0.le
    have := hbe x j'
    rw [h0, zero_sub, abs_neg] at this
    exact this.trans ((mul_le_mul_of_nonneg_left hb0n hsk).trans h1C)

end

end B0207
