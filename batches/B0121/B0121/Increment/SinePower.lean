module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public section

namespace B0121

open Real Set intervalIntegral

noncomputable def sinPowIntegral (d : ℕ) (θ : ℝ) : ℝ := ∫ t in (0 : ℝ)..θ, sin t ^ d

theorem hasDerivAt_sinPowIntegral (d : ℕ) (θ : ℝ) :
    HasDerivAt (sinPowIntegral d) (sin θ ^ d) θ :=
  ((continuous_sin.pow d).integral_hasStrictDerivAt 0 θ).hasDerivAt

theorem continuous_sinPowIntegral (d : ℕ) : Continuous (sinPowIntegral d) :=
  continuous_iff_continuousAt.2 fun θ ↦ (hasDerivAt_sinPowIntegral d θ).continuousAt

theorem sinPowIntegral_zero (d : ℕ) : sinPowIntegral d 0 = 0 := by
  simp [sinPowIntegral]

theorem sinPowIntegral_nonneg (d : ℕ) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ π) :
    0 ≤ sinPowIntegral d θ :=
  integral_nonneg h0 fun _ ht ↦ pow_nonneg (sin_nonneg_of_nonneg_of_le_pi ht.1 (ht.2.trans h1)) d

theorem sinPowIntegral_pos (d : ℕ) {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ π) :
    0 < sinPowIntegral d θ :=
  intervalIntegral_pos_of_pos_on ((continuous_sin.pow d).intervalIntegrable _ _)
    (fun _ ht ↦ pow_pos (sin_pos_of_pos_of_lt_pi ht.1 (ht.2.trans_le h1)) d) h0

theorem monotoneOn_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (h : ∀ x ∈ Ioo a b, 0 ≤ f' x) : MonotoneOn f (Icc a b) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (fun x _ ↦ (hf x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (hf x).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
  rw [interior_Icc] at hx
  rw [(hf x).deriv]
  exact h x hx

section Angle

variable (e : ℕ)

noncomputable def sinPowAux₁ (θ : ℝ) : ℝ :=
  sin θ ^ (e + 3) - (e + 2 : ℝ) * sinPowIntegral (e + 2) θ * cos θ

noncomputable def sinPowAux₂ (θ : ℝ) : ℝ :=
  sinPowIntegral (e + 2) θ * (1 + (e + 2 : ℝ) * cos θ ^ 2) - sin θ ^ (e + 3) * cos θ

noncomputable def sinPowAux₃ (θ : ℝ) : ℝ :=
  (e + 2 : ℝ) * sinPowIntegral (e + 2) θ ^ 2 +
    (e + 3 : ℝ) * sinPowIntegral (e + 2) θ * sin θ ^ (e + 1) * cos θ - sin θ ^ (2 * e + 4)

theorem hasDerivAt_sinPowAux₁ (θ : ℝ) : HasDerivAt (sinPowAux₁ e)
    (sin θ ^ (e + 2) * cos θ + (e + 2 : ℝ) * sinPowIntegral (e + 2) θ * sin θ) θ := by
  have h := ((hasDerivAt_sin θ).pow (e + 3)).sub
    (((hasDerivAt_sinPowIntegral (e + 2) θ).const_mul (e + 2 : ℝ)).mul (hasDerivAt_cos θ))
  refine h.congr_deriv ?_
  rw [show e + 3 - 1 = e + 2 by omega]
  push_cast
  ring

theorem hasDerivAt_sinPowAux₂ (θ : ℝ) : HasDerivAt (sinPowAux₂ e)
    (2 * sin θ * sinPowAux₁ e θ) θ := by
  have h := ((hasDerivAt_sinPowIntegral (e + 2) θ).mul
    ((((hasDerivAt_cos θ).pow 2).const_mul (e + 2 : ℝ)).const_add 1)).sub
    (((hasDerivAt_sin θ).pow (e + 3)).mul (hasDerivAt_cos θ))
  refine h.congr_deriv ?_
  simp only [Pi.pow_apply]
  rw [show e + 3 - 1 = e + 2 by omega, show (2 : ℕ) - 1 = 1 from rfl, pow_one, sinPowAux₁]
  push_cast
  linear_combination (-sin θ ^ (e + 2)) * sin_sq_add_cos_sq θ

theorem hasDerivAt_sinPowAux₃ (θ : ℝ) : HasDerivAt (sinPowAux₃ e)
    ((e + 1 : ℝ) * sin θ ^ e * sinPowAux₂ e θ) θ := by
  have hB := hasDerivAt_sinPowIntegral (e + 2) θ
  have h := (((hB.pow 2).const_mul (e + 2 : ℝ)).add
    ((((hB.const_mul (e + 3 : ℝ)).mul ((hasDerivAt_sin θ).pow (e + 1))).mul
      (hasDerivAt_cos θ)))).sub ((hasDerivAt_sin θ).pow (2 * e + 4))
  refine h.congr_deriv ?_
  simp only [Pi.pow_apply, Pi.mul_apply]
  rw [show e + 1 - 1 = e by omega, show 2 * e + 4 - 1 = 2 * e + 3 by omega,
    show (2 : ℕ) - 1 = 1 from rfl, pow_one, sinPowAux₂]
  push_cast
  linear_combination ((e + 1 : ℝ) * sinPowIntegral (e + 2) θ * sin θ ^ e) * sin_sq_add_cos_sq θ

theorem sinPowAux₁_nonneg {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ π) : 0 ≤ sinPowAux₁ e θ := by
  have hB := sinPowIntegral_nonneg (e + 2) h0 h1
  have hs := sin_nonneg_of_nonneg_of_le_pi h0 h1
  rcases le_total θ (π / 2) with hθ | hθ
  · have hmono := monotoneOn_of_hasDerivAt_nonneg (a := 0) (b := π / 2) (hasDerivAt_sinPowAux₁ e)
      fun x hx ↦ by
        have hxs := sin_nonneg_of_nonneg_of_le_pi hx.1.le (by linarith [hx.2, pi_pos])
        have hxc := cos_nonneg_of_mem_Icc ⟨by linarith [hx.1, pi_pos], hx.2.le⟩
        have hxB := sinPowIntegral_nonneg (e + 2) hx.1.le (by linarith [hx.2, pi_pos])
        exact add_nonneg (mul_nonneg (pow_nonneg hxs _) hxc)
          (mul_nonneg (mul_nonneg (by positivity) hxB) hxs)
    have := hmono ⟨le_rfl, by linarith [pi_pos]⟩ ⟨h0, hθ⟩ h0
    simpa [sinPowAux₁, sinPowIntegral_zero] using this
  · have hc : cos θ ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le hθ (by linarith [pi_pos])
    unfold sinPowAux₁
    have : (e + 2 : ℝ) * sinPowIntegral (e + 2) θ * cos θ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hc
    have : 0 ≤ sin θ ^ (e + 3) := pow_nonneg hs _
    linarith

theorem sinPowAux₂_nonneg {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ π) : 0 ≤ sinPowAux₂ e θ := by
  have hmono := monotoneOn_of_hasDerivAt_nonneg (a := 0) (b := π) (hasDerivAt_sinPowAux₂ e)
    fun x hx ↦ mul_nonneg (mul_nonneg zero_le_two
      (sin_nonneg_of_nonneg_of_le_pi hx.1.le hx.2.le)) (sinPowAux₁_nonneg e hx.1.le hx.2.le)
  have := hmono ⟨le_rfl, pi_pos.le⟩ ⟨h0, h1⟩ h0
  simpa [sinPowAux₂, sinPowIntegral_zero] using this

theorem sinPowAux₃_nonneg {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ π) : 0 ≤ sinPowAux₃ e θ := by
  have hmono := monotoneOn_of_hasDerivAt_nonneg (a := 0) (b := π) (hasDerivAt_sinPowAux₃ e)
    fun x hx ↦ mul_nonneg (mul_nonneg (by positivity)
      (pow_nonneg (sin_nonneg_of_nonneg_of_le_pi hx.1.le hx.2.le) _))
        (sinPowAux₂_nonneg e hx.1.le hx.2.le)
  have := hmono ⟨le_rfl, pi_pos.le⟩ ⟨h0, h1⟩ h0
  simpa [sinPowAux₃, sinPowIntegral_zero] using this

noncomputable def sinPowDiv (θ : ℝ) : ℝ := sin θ ^ (e + 2) / (e + 2 : ℝ)

noncomputable def angleRatio (θ : ℝ) : ℝ :=
  (sinPowDiv e θ ^ 2 + sinPowIntegral (e + 2) θ ^ 2) ^ (e + 3) /
    sinPowIntegral (e + 2) θ ^ (2 * e + 4)

theorem hasDerivAt_sinPowDiv (θ : ℝ) : HasDerivAt (sinPowDiv e) (sin θ ^ (e + 1) * cos θ) θ := by
  have hd : (0 : ℝ) < e + 2 := by positivity
  have h := ((hasDerivAt_sin θ).pow (e + 2)).div_const (e + 2 : ℝ)
  refine h.congr_deriv ?_
  rw [show e + 2 - 1 = e + 1 by omega, div_eq_iff hd.ne']
  push_cast
  ring

theorem hasDerivAt_angleRatio_numerator (θ : ℝ) :
    HasDerivAt (fun θ ↦ (sinPowDiv e θ ^ 2 + sinPowIntegral (e + 2) θ ^ 2) ^ (e + 3))
      (((e + 3 : ℕ) : ℝ) * (sinPowDiv e θ ^ 2 + sinPowIntegral (e + 2) θ ^ 2) ^ (e + 2) *
        (2 * sinPowDiv e θ * (sin θ ^ (e + 1) * cos θ) +
          2 * sinPowIntegral (e + 2) θ * sin θ ^ (e + 2))) θ := by
  have h := (((hasDerivAt_sinPowDiv e θ).pow 2).add
    ((hasDerivAt_sinPowIntegral (e + 2) θ).pow 2)).pow (e + 3)
  refine h.congr_deriv ?_
  simp only [Pi.add_apply, Pi.pow_apply]
  rw [show e + 3 - 1 = e + 2 by omega, show (2 : ℕ) - 1 = 1 from rfl, pow_one, pow_one]
  push_cast
  ring

theorem hasDerivAt_angleRatio_denominator (θ : ℝ) :
    HasDerivAt (fun θ ↦ sinPowIntegral (e + 2) θ ^ (2 * e + 4))
      (((2 * e + 4 : ℕ) : ℝ) * sinPowIntegral (e + 2) θ ^ (2 * e + 3) * sin θ ^ (e + 2)) θ := by
  have h := (hasDerivAt_sinPowIntegral (e + 2) θ).pow (2 * e + 4)
  refine h.congr_deriv ?_
  rw [show 2 * e + 4 - 1 = 2 * e + 3 by omega]

theorem angleRatio_numerator_eq (x : ℝ) :
    ((e + 3 : ℕ) : ℝ) * (sinPowDiv e x ^ 2 + sinPowIntegral (e + 2) x ^ 2) ^ (e + 2) *
        (2 * sinPowDiv e x * (sin x ^ (e + 1) * cos x) +
          2 * sinPowIntegral (e + 2) x * sin x ^ (e + 2)) *
        sinPowIntegral (e + 2) x ^ (2 * e + 4) -
      (sinPowDiv e x ^ 2 + sinPowIntegral (e + 2) x ^ 2) ^ (e + 3) *
        (((2 * e + 4 : ℕ) : ℝ) * sinPowIntegral (e + 2) x ^ (2 * e + 3) * sin x ^ (e + 2)) =
      2 * (sinPowDiv e x ^ 2 + sinPowIntegral (e + 2) x ^ 2) ^ (e + 2) *
        sinPowIntegral (e + 2) x ^ (2 * e + 3) * sin x ^ (e + 2) * sinPowAux₃ e x /
          (e + 2 : ℝ) := by
  have hd : (e + 2 : ℝ) ≠ 0 := by positivity
  have hbr : ((e + 3 : ℕ) : ℝ) * (2 * sinPowDiv e x * (sin x ^ (e + 1) * cos x) +
        2 * sinPowIntegral (e + 2) x * sin x ^ (e + 2)) * sinPowIntegral (e + 2) x -
      (sinPowDiv e x ^ 2 + sinPowIntegral (e + 2) x ^ 2) * ((2 * e + 4 : ℕ) : ℝ) * sin x ^ (e + 2) =
      2 * sin x ^ (e + 2) * sinPowAux₃ e x / (e + 2 : ℝ) := by
    simp only [sinPowDiv, sinPowAux₃]
    generalize sinPowIntegral (e + 2) x = b
    rw [eq_div_iff hd]
    push_cast
    field_simp
    ring
  refine Eq.trans (b := (sinPowDiv e x ^ 2 + sinPowIntegral (e + 2) x ^ 2) ^ (e + 2) *
    sinPowIntegral (e + 2) x ^ (2 * e + 3) * (((e + 3 : ℕ) : ℝ) * (2 * sinPowDiv e x *
      (sin x ^ (e + 1) * cos x) + 2 * sinPowIntegral (e + 2) x * sin x ^ (e + 2)) *
        sinPowIntegral (e + 2) x - (sinPowDiv e x ^ 2 + sinPowIntegral (e + 2) x ^ 2) *
          ((2 * e + 4 : ℕ) : ℝ) * sin x ^ (e + 2))) ?_ ?_
  · ring
  · rw [hbr]
    ring

theorem angleRatio_monotoneOn : MonotoneOn (angleRatio e) (Ioc 0 π) := by
  have hd : (0 : ℝ) < e + 2 := by positivity
  have hu := hasDerivAt_angleRatio_numerator e
  have hv := hasDerivAt_angleRatio_denominator e
  refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 π) (fun x hx ↦ ?_) (fun x hx ↦ ?_) fun x hx ↦ ?_
  · have hBx := sinPowIntegral_pos (e + 2) hx.1 hx.2
    exact ((hu x).continuousAt.div (hv x).continuousAt (pow_ne_zero _ hBx.ne')).continuousWithinAt
  · rw [interior_Ioc] at hx
    have hBx := sinPowIntegral_pos (e + 2) hx.1 hx.2.le
    exact ((hu x).differentiableAt.div (hv x).differentiableAt
      (pow_ne_zero _ hBx.ne')).differentiableWithinAt
  · rw [interior_Ioc] at hx
    have hBx := sinPowIntegral_pos (e + 2) hx.1 hx.2.le
    have hsx := sin_nonneg_of_nonneg_of_le_pi hx.1.le hx.2.le
    have hNx := sinPowAux₃_nonneg e hx.1.le hx.2.le
    have hR : HasDerivAt (angleRatio e) _ x := (hu x).div (hv x) (pow_ne_zero _ hBx.ne')
    rw [hR.deriv, angleRatio_numerator_eq]
    refine div_nonneg (div_nonneg ?_ hd.le) (sq_nonneg _)
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (by positivity))
      (pow_nonneg hBx.le _)) (pow_nonneg hsx _)) hNx

theorem sq_add_sq_pow_le_of_two_le {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ π) :
    ((sin θ ^ (e + 2) / (e + 2 : ℝ)) ^ 2 + sinPowIntegral (e + 2) θ ^ 2) ^ (e + 3) ≤
      sinPowIntegral (e + 2) π ^ 2 * sinPowIntegral (e + 2) θ ^ (2 * e + 4) := by
  rcases h0.eq_or_lt with h | h
  · subst h
    simp [sinPowIntegral_zero]
  have hBθ := sinPowIntegral_pos (e + 2) h h1
  have hBπ := sinPowIntegral_pos (e + 2) pi_pos le_rfl
  have hm := angleRatio_monotoneOn e ⟨h, h1⟩ ⟨pi_pos, le_rfl⟩ h1
  have hπ : angleRatio e π = sinPowIntegral (e + 2) π ^ 2 := by
    rw [angleRatio, sinPowDiv, sin_pi, zero_pow (by omega), zero_div, zero_pow two_ne_zero,
      zero_add, div_eq_iff (pow_ne_zero _ hBπ.ne')]
    ring
  rw [hπ, angleRatio, sinPowDiv, div_le_iff₀ (pow_pos hBθ _)] at hm
  exact hm

end Angle

theorem sinPowIntegral_one (θ : ℝ) : sinPowIntegral 1 θ = 1 - cos θ := by
  rw [sinPowIntegral]
  simp only [pow_one, integral_sin, cos_zero]

theorem sq_add_sq_pow_le (d : ℕ) (hd : 1 ≤ d) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ π) :
    ((sin θ ^ d / d) ^ 2 + sinPowIntegral d θ ^ 2) ^ (d + 1) ≤
      sinPowIntegral d π ^ 2 * sinPowIntegral d θ ^ (2 * d) := by
  rcases (show d = 1 ∨ 2 ≤ d by omega) with rfl | h2
  · rw [sinPowIntegral_one, sinPowIntegral_one, cos_pi]
    have := sin_sq_add_cos_sq θ
    have e1 : (sin θ ^ 1 / ((1 : ℕ) : ℝ)) ^ 2 + (1 - cos θ) ^ 2 = 2 * (1 - cos θ) := by
      push_cast
      linear_combination this
    rw [e1]
    exact le_of_eq (by ring)
  · obtain ⟨e, rfl⟩ : ∃ e, d = e + 2 := ⟨d - 2, by omega⟩
    have h := sq_add_sq_pow_le_of_two_le e h0 h1
    push_cast
    rw [show e + 2 + 1 = e + 3 by omega, show 2 * (e + 2) = 2 * e + 4 by omega]
    exact h

end B0121
