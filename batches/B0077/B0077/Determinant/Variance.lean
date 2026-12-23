module

public import B0077.Determinant.Norms

@[expose] public section

namespace B0077

open Finset

section Independent

variable {Ω : Type*} [Fintype Ω]

theorem expectation_sum_succ_pow (w f : Ω → ℝ) {m : ℕ} (j : ℕ) :
    expectation w (fun γ : Fin (m + 1) → Ω => (∑ a, f (γ a)) ^ j) =
      ∑ i ∈ range (j + 1), (∑ ω, w ω * f ω ^ i) *
        expectation w (fun γ : Fin m → Ω => (∑ a, f (γ a)) ^ (j - i)) * j.choose i := by
  have h := expectation_linear_pow_succ w f (fun _ => (1 : ℝ)) (m := m) j
  simp only [one_mul, one_pow] at h
  exact h

theorem expectation_sum_moments {w f : Ω → ℝ} (hw : ∑ ω, w ω = 1)
    (hf : ∑ ω, w ω * f ω = 0) (m : ℕ) :
    expectation w (fun γ : Fin m → Ω => ∑ a, f (γ a)) = 0 ∧
    expectation w (fun γ : Fin m → Ω => (∑ a, f (γ a)) ^ 2) = m * ∑ ω, w ω * f ω ^ 2 ∧
    expectation w (fun γ : Fin m → Ω => (∑ a, f (γ a)) ^ 3) = m * ∑ ω, w ω * f ω ^ 3 ∧
    expectation w (fun γ : Fin m → Ω => (∑ a, f (γ a)) ^ 4) =
      m * ∑ ω, w ω * f ω ^ 4 + 3 * m * (m - 1) * (∑ ω, w ω * f ω ^ 2) ^ 2 := by
  induction m with
  | zero => simp [expectation_const hw]
  | succ m ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    have hw' : ∑ ω, w ω * f ω ^ 0 = 1 := by simpa using hw
    have hf' : ∑ ω, w ω * f ω ^ 1 = 0 := by simpa using hf
    have h0 : expectation w (fun γ : Fin m → Ω => (∑ a, f (γ a)) ^ 0) = 1 := by
      simp [expectation_const hw]
    have h1' : expectation w (fun γ : Fin m → Ω => (∑ a, f (γ a)) ^ 1) = 0 := by
      simpa using h1
    have e1 := expectation_sum_succ_pow w f (m := m) 1
    have e2 := expectation_sum_succ_pow w f (m := m) 2
    have e3 := expectation_sum_succ_pow w f (m := m) 3
    have e4 := expectation_sum_succ_pow w f (m := m) 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub,
      Nat.sub_zero, Nat.sub_self] at e1 e2 e3 e4
    rw [hw', hf', h0, h1'] at e1 e2 e3 e4
    rw [h2] at e2 e3 e4
    rw [h3] at e3 e4
    rw [h4] at e4
    simp only [pow_one] at e1
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [e1]
      norm_num
    · rw [e2]
      norm_num [Nat.choose]
      ring
    · rw [e3]
      norm_num [Nat.choose]
      ring
    · rw [e4]
      norm_num [Nat.choose]
      ring

end Independent

theorem sqrt_ge_mul_three_sub_div {s : ℝ} (hs : 0 ≤ s) : s * (3 - s) / 2 ≤ Real.sqrt s := by
  have hv := Real.sqrt_nonneg s
  have hsq := Real.sq_sqrt hs
  set v := Real.sqrt s
  rw [← hsq]
  nlinarith [mul_nonneg hv (mul_nonneg (sq_nonneg (v - 1)) (by linarith : (0 : ℝ) ≤ v + 2))]

theorem approximationDefect_le {s : ℝ} (hs : 0 ≤ s) : approximationDefect s ≤ (s - 1) ^ 4 := by
  have hv := Real.sqrt_nonneg s
  have hsq := Real.sq_sqrt hs
  rw [approximationDefect]
  set v := Real.sqrt s
  rw [← hsq]
  have ha : 1 - v * (3 - v ^ 2) / 2 = (v - 1) ^ 2 * (v + 2) / 2 := by ring
  have hb : (v ^ 2 - 1) ^ 4 = ((v - 1) ^ 2 * (v + 1) ^ 2) ^ 2 := by ring
  rw [ha, hb]
  have h0 : 0 ≤ (v - 1) ^ 2 * (v + 2) / 2 := by positivity
  have h1 : (v - 1) ^ 2 * (v + 2) / 2 ≤ (v - 1) ^ 2 * (v + 1) ^ 2 := by
    have : (v + 2) / 2 ≤ (v + 1) ^ 2 := by nlinarith
    calc (v - 1) ^ 2 * (v + 2) / 2 = (v - 1) ^ 2 * ((v + 2) / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this (sq_nonneg _)
  exact pow_le_pow_left₀ h0 h1 2

theorem sub_one_pow_four_le {a : ℝ} (ha : 0 ≤ a) : (a - 1) ^ 4 ≤ a ^ 4 + 1 := by
  nlinarith [mul_nonneg ha (sq_nonneg (a - 3 / 4)), sq_nonneg a, mul_nonneg ha (sq_nonneg a)]

section Determinant

variable {r : ℕ}

noncomputable def blockWeight (r : ℕ) (_X : Fin r → Fin r → Fin 2) : ℝ := (1 / 2) ^ (r * r)

theorem card_signConfigurations (r : ℕ) :
    (Fintype.card (Fin r → Fin r → Fin 2) : ℝ) = 2 ^ (r * r) := by
  simp [← pow_mul]

theorem sum_blockWeight (r : ℕ) : ∑ X, blockWeight r X = 1 := by
  simp only [blockWeight, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    card_signConfigurations, ← mul_pow]
  norm_num

theorem sum_blockWeight_mul (r : ℕ) (F : (Fin r → Fin r → Fin 2) → ℝ) :
    ∑ X, blockWeight r X * F X = (1 / 2) ^ (r * r) * ∑ X, F X := by
  rw [Finset.mul_sum]
  rfl

theorem sum_blockWeight_mul_detAmplitude_sq (r : ℕ) :
    ∑ X, blockWeight r X * detAmplitude X ^ 2 = 1 := by
  have hf : (0 : ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
  have h := sum_det_signMatrix_sq r
  simp only [sum_blockWeight_mul, detAmplitude, div_pow, Real.sq_sqrt hf.le, ← Finset.sum_div, h]
  field_simp
  simp

theorem sum_blockWeight_mul_detAmplitude_pow_le (r : ℕ) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ 4) :
    ∑ X, blockWeight r X * detAmplitude X ^ (2 * k) ≤ ((r : ℝ) + 1) ^ (k * (k - 1)) := by
  have hf : (0 : ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
  have h := sum_det_signMatrix_pow_le r hk1 hk
  have e : ∀ X : Fin r → Fin r → Fin 2,
      detAmplitude X ^ (2 * k) = (signMatrix X).det ^ (2 * k) / (r.factorial : ℝ) ^ k := by
    intro X
    rw [detAmplitude, div_pow, pow_mul (Real.sqrt _), Real.sq_sqrt hf.le]
  simp only [sum_blockWeight_mul, e, ← Finset.sum_div]
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  calc (1 / 2) ^ (r * r) * ∑ X : Fin r → Fin r → Fin 2, (signMatrix X).det ^ (2 * k) ≤
      (1 / 2) ^ (r * r) * (2 ^ (r * r) * (r.factorial : ℝ) ^ k * ((r : ℝ) + 1) ^ (k * (k - 1))) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by
        rw [← mul_assoc, ← mul_assoc, ← mul_pow]
        norm_num
        ring

noncomputable def amplitudeDeviation (X : Fin r → Fin r → Fin 2) : ℝ := detAmplitude X ^ 2 - 1

theorem sum_blockWeight_mul_amplitudeDeviation (r : ℕ) :
    ∑ X, blockWeight r X * amplitudeDeviation X = 0 := by
  simp only [amplitudeDeviation, mul_sub, mul_one, Finset.sum_sub_distrib,
    sum_blockWeight_mul_detAmplitude_sq, sum_blockWeight]
  ring

theorem sum_blockWeight_mul_amplitudeDeviation_sq_le (r : ℕ) :
    ∑ X, blockWeight r X * amplitudeDeviation X ^ 2 ≤ ((r : ℝ) + 1) ^ 2 := by
  have h := sum_blockWeight_mul_detAmplitude_pow_le r (k := 2) (by norm_num) (by norm_num)
  have e : ∀ X : Fin r → Fin r → Fin 2, blockWeight r X * amplitudeDeviation X ^ 2 =
      blockWeight r X * detAmplitude X ^ (2 * 2) - 2 * (blockWeight r X * detAmplitude X ^ 2) +
        blockWeight r X := by
    intro X
    rw [amplitudeDeviation]
    ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_blockWeight_mul_detAmplitude_sq, sum_blockWeight]
  norm_num at h ⊢
  linarith

theorem sum_blockWeight_mul_amplitudeDeviation_pow_four_le (r : ℕ) :
    ∑ X, blockWeight r X * amplitudeDeviation X ^ 4 ≤ ((r : ℝ) + 1) ^ 12 + 1 := by
  have h := sum_blockWeight_mul_detAmplitude_pow_le r (k := 4) (by norm_num) (by norm_num)
  have hle : ∀ X : Fin r → Fin r → Fin 2, blockWeight r X * amplitudeDeviation X ^ 4 ≤
      blockWeight r X * detAmplitude X ^ (2 * 4) + blockWeight r X := by
    intro X
    have hw : 0 ≤ blockWeight r X := by unfold blockWeight; positivity
    have := sub_one_pow_four_le (sq_nonneg (detAmplitude X))
    rw [amplitudeDeviation]
    calc blockWeight r X * (detAmplitude X ^ 2 - 1) ^ 4 ≤
        blockWeight r X * ((detAmplitude X ^ 2) ^ 4 + 1) := mul_le_mul_of_nonneg_left this hw
      _ = _ := by ring
  calc ∑ X, blockWeight r X * amplitudeDeviation X ^ 4 ≤
      ∑ X, (blockWeight r X * detAmplitude X ^ (2 * 4) + blockWeight r X) :=
        Finset.sum_le_sum fun X _ => hle X
    _ ≤ _ := by
        rw [Finset.sum_add_distrib, sum_blockWeight]
        norm_num at h ⊢
        linarith

end Determinant

end B0077
