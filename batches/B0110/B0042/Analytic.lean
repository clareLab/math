module

public import B0031.Analytic.Moebius
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.PhragmenLindelof
public import Mathlib.Analysis.Complex.ReImTopology
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace B0042

open Complex

noncomputable section

def shiftedExp (η : ℝ) (z : ℂ) : ℂ := B0031.zq z + (η : ℂ) * I

def moebius (s₁ s₂ η : ℝ) (z : ℂ) : ℂ := (shiftedExp η z - s₂) / (shiftedExp η z - s₁)

theorem re_shiftedExp (η : ℝ) (z : ℂ) : (shiftedExp η z).re = (B0031.zq z).re := by
  simp only [shiftedExp, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

theorem im_shiftedExp (η : ℝ) (z : ℂ) : (shiftedExp η z).im = (B0031.zq z).im + η := by
  simp only [shiftedExp, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

theorem im_shiftedExp_ge (η : ℝ) (z : ℂ) (h₀ : 0 ≤ z.re) (h₁ : z.re ≤ 1 / 4) :
    η ≤ (shiftedExp η z).im := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hx0 : 0 ≤ 4 * Real.pi * z.re := mul_nonneg (mul_nonneg (by norm_num) hpi.le) h₀
  have hx1 : 4 * Real.pi * z.re ≤ Real.pi := by
    nlinarith [mul_le_mul_of_nonneg_left h₁ hpi.le]
  have hs : 0 ≤ Real.sin (4 * Real.pi * z.re) := Real.sin_nonneg_of_nonneg_of_le_pi hx0 hx1
  have hz : 0 ≤ (B0031.zq z).im := by
    rw [B0031.im_zq]
    exact mul_nonneg (Real.exp_pos _).le hs
  linarith [im_shiftedExp η z]

theorem shiftedExp_differentiable (η : ℝ) : Differentiable ℂ (shiftedExp η) :=
  show Differentiable ℂ fun z : ℂ => Complex.exp (4 * Real.pi * I * z) + (η : ℂ) * I by fun_prop

theorem moebius_differentiableAt (s₁ s₂ η : ℝ) {z : ℂ} (hz : 0 < (shiftedExp η z).im) :
    DifferentiableAt ℂ (moebius s₁ s₂ η) z := by
  have hw := shiftedExp_differentiable η z
  exact (hw.sub_const (s₂ : ℂ)).fun_div (hw.sub_const (s₁ : ℂ)) (B0031.sub_real_ne_zero s₁ hz)

theorem pow_bounds_of_one_lt {A₀ ω : ℝ} (hA₀ : 0 < A₀) (hω : 1 < ω) :
    1 < ω ^ 2 ∧ ω < ω ^ 3 ∧ A₀ * ω < A₀ * ω ^ 3 := by
  have h2 : 1 < ω ^ 2 := by nlinarith
  have h3 : ω < ω ^ 3 := by nlinarith [mul_lt_mul_of_pos_left h2 (by linarith : (0 : ℝ) < ω)]
  exact ⟨h2, h3, mul_lt_mul_of_pos_left h3 hA₀⟩

theorem arg_moebius_right {A₀ ω θ₀ : ℝ} (hA₀ : 0 < A₀) (hω : 1 < ω) (hθ₀ : 0 < θ₀) (y : ℝ) :
    arg (moebius (A₀ * ω) (A₀ * ω ^ 3) (θ₀ * A₀ * (ω - 1)) (1 / 4 + y * I)) ≤ θ₀ := by
  have ha0 : 0 < Real.exp (-4 * Real.pi * y) := Real.exp_pos _
  have hω0 : 0 < ω := by linarith
  have hω1 : 0 < ω - 1 := by linarith
  have hη : 0 < θ₀ * A₀ * (ω - 1) := mul_pos (mul_pos hθ₀ hA₀) hω1
  have hz := B0031.zq_right y
  have hre :
      (shiftedExp (θ₀ * A₀ * (ω - 1)) (1 / 4 + y * I)).re = -Real.exp (-4 * Real.pi * y) := by
    rw [re_shiftedExp, hz, Complex.neg_re, Complex.ofReal_re]
  have him : (shiftedExp (θ₀ * A₀ * (ω - 1)) (1 / 4 + y * I)).im = θ₀ * A₀ * (ω - 1) := by
    rw [im_shiftedExp, hz, Complex.neg_im, Complex.ofReal_im, neg_zero, zero_add]
  obtain ⟨hω2, hω3', hs⟩ := pow_bounds_of_one_lt hA₀ hω
  have hY : A₀ ^ 2 * ω ^ 4 ≤ (-Real.exp (-4 * Real.pi * y) - A₀ * ω) *
      (-Real.exp (-4 * Real.pi * y) - A₀ * ω ^ 3) + (θ₀ * A₀ * (ω - 1)) ^ 2 := by
    have h1 : 0 ≤ Real.exp (-4 * Real.pi * y) * (A₀ * ω + A₀ * ω ^ 3) := by positivity
    nlinarith [sq_nonneg (Real.exp (-4 * Real.pi * y)), sq_nonneg (θ₀ * A₀ * (ω - 1))]
  have hD : 0 < (-Real.exp (-4 * Real.pi * y) - A₀ * ω) *
      (-Real.exp (-4 * Real.pi * y) - A₀ * ω ^ 3) + (θ₀ * A₀ * (ω - 1)) ^ 2 :=
    lt_of_lt_of_le (by positivity) hY
  have hle := B0031.arg_moebius_le (s₁ := A₀ * ω) (s₂ := A₀ * ω ^ 3)
    (w := shiftedExp (θ₀ * A₀ * (ω - 1)) (1 / 4 + y * I)) (by rw [him]; exact hη) hs
    (by rw [hre, him]; exact hD)
  rw [hre, him] at hle
  refine hle.trans ?_
  rw [div_le_iff₀ hD]
  have hX : (A₀ * ω ^ 3 - A₀ * ω) * (θ₀ * A₀ * (ω - 1)) ≤ θ₀ * (A₀ ^ 2 * ω ^ 4) := by
    have hpoly : ω * (ω - 1) ^ 2 * (ω + 1) ≤ ω ^ 4 := by
      nlinarith [mul_pos hω0 (by linarith : (0 : ℝ) < ω ^ 2 + ω - 1)]
    have e : (A₀ * ω ^ 3 - A₀ * ω) * (θ₀ * A₀ * (ω - 1)) =
        θ₀ * A₀ ^ 2 * (ω * (ω - 1) ^ 2 * (ω + 1)) := by ring
    rw [e]
    calc θ₀ * A₀ ^ 2 * (ω * (ω - 1) ^ 2 * (ω + 1)) ≤ θ₀ * A₀ ^ 2 * ω ^ 4 :=
          mul_le_mul_of_nonneg_left hpoly (by positivity)
      _ = θ₀ * (A₀ ^ 2 * ω ^ 4) := by ring
  calc (A₀ * ω ^ 3 - A₀ * ω) * (θ₀ * A₀ * (ω - 1)) ≤ θ₀ * (A₀ ^ 2 * ω ^ 4) := hX
    _ ≤ θ₀ * ((-Real.exp (-4 * Real.pi * y) - A₀ * ω) *
          (-Real.exp (-4 * Real.pi * y) - A₀ * ω ^ 3) + (θ₀ * A₀ * (ω - 1)) ^ 2) :=
        mul_le_mul_of_nonneg_left hY hθ₀.le

theorem arg_moebius_left_out {A₀ ω θ₀ : ℝ} (hA₀ : 0 < A₀) (hω : 1 < ω) (hθ₀ : 0 < θ₀) (t : ℝ)
    (ht : Real.exp (-4 * Real.pi * t) ≤ A₀ ∨ A₀ * ω ^ 4 ≤ Real.exp (-4 * Real.pi * t)) :
    arg (moebius (A₀ * ω) (A₀ * ω ^ 3) (θ₀ * A₀ * (ω - 1)) (t * I)) ≤ θ₀ := by
  have hω0 : 0 < ω := by linarith
  have hω1 : 0 < ω - 1 := by linarith
  obtain ⟨hω2, hω3', hs⟩ := pow_bounds_of_one_lt hA₀ hω
  have hω3 : 1 < ω ^ 3 := by linarith
  have hω31 : 0 < ω ^ 3 - 1 := by linarith
  have hη : 0 < θ₀ * A₀ * (ω - 1) := mul_pos (mul_pos hθ₀ hA₀) hω1
  have hz := B0031.zq_left t
  have hre : (shiftedExp (θ₀ * A₀ * (ω - 1)) (t * I)).re = Real.exp (-4 * Real.pi * t) := by
    rw [re_shiftedExp, hz, Complex.ofReal_re]
  have him : (shiftedExp (θ₀ * A₀ * (ω - 1)) (t * I)).im = θ₀ * A₀ * (ω - 1) := by
    rw [im_shiftedExp, hz, Complex.ofReal_im, zero_add]
  have hprod : A₀ ^ 2 * ((ω - 1) * (ω ^ 3 - 1)) ≤
      (Real.exp (-4 * Real.pi * t) - A₀ * ω) * (Real.exp (-4 * Real.pi * t) - A₀ * ω ^ 3) := by
    rcases ht with h | h
    · have h1 : A₀ * (ω - 1) ≤ A₀ * ω - Real.exp (-4 * Real.pi * t) := by linarith
      have h2 : A₀ * (ω ^ 3 - 1) ≤ A₀ * ω ^ 3 - Real.exp (-4 * Real.pi * t) := by linarith
      have h3 := mul_le_mul h1 h2 (mul_nonneg hA₀.le hω31.le)
        ((mul_nonneg hA₀.le hω1.le).trans h1)
      nlinarith
    · have h1' : A₀ * (ω ^ 3 - 1) ≤ A₀ * ω * (ω ^ 3 - 1) :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hA₀.le hω.le) hω31.le
      have h1 : A₀ * (ω ^ 3 - 1) ≤ Real.exp (-4 * Real.pi * t) - A₀ * ω := by nlinarith
      have h2' : A₀ * (ω - 1) ≤ A₀ * ω ^ 3 * (ω - 1) :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hA₀.le hω3.le) hω1.le
      have h2 : A₀ * (ω - 1) ≤ Real.exp (-4 * Real.pi * t) - A₀ * ω ^ 3 := by nlinarith
      have h3 := mul_le_mul h2 h1 (mul_nonneg hA₀.le hω31.le)
        ((mul_nonneg hA₀.le hω1.le).trans h2)
      nlinarith
  have hY0 : 0 < A₀ ^ 2 * ((ω - 1) * (ω ^ 3 - 1)) := by
    have := mul_pos hω1 hω31
    positivity
  have hD : 0 < (Real.exp (-4 * Real.pi * t) - A₀ * ω) *
      (Real.exp (-4 * Real.pi * t) - A₀ * ω ^ 3) + (θ₀ * A₀ * (ω - 1)) ^ 2 := by
    nlinarith [sq_nonneg (θ₀ * A₀ * (ω - 1))]
  have hle := B0031.arg_moebius_le (s₁ := A₀ * ω) (s₂ := A₀ * ω ^ 3)
    (w := shiftedExp (θ₀ * A₀ * (ω - 1)) (t * I)) (by rw [him]; exact hη) hs
    (by rw [hre, him]; exact hD)
  rw [hre, him] at hle
  refine hle.trans ?_
  rw [div_le_iff₀ hD]
  have hX : (A₀ * ω ^ 3 - A₀ * ω) * (θ₀ * A₀ * (ω - 1)) ≤
      θ₀ * (A₀ ^ 2 * ((ω - 1) * (ω ^ 3 - 1))) := by
    have e : (A₀ * ω ^ 3 - A₀ * ω) * (θ₀ * A₀ * (ω - 1)) =
        θ₀ * A₀ ^ 2 * ((ω - 1) * ((ω - 1) * (ω * (ω + 1)))) := by ring
    have e2 : (ω - 1) * (ω ^ 3 - 1) = (ω - 1) * ((ω - 1) * (ω ^ 2 + ω + 1)) := by ring
    rw [e, e2]
    have hp : (ω - 1) * ((ω - 1) * (ω * (ω + 1))) ≤
        (ω - 1) * ((ω - 1) * (ω ^ 2 + ω + 1)) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hω1.le) hω1.le
      nlinarith
    calc θ₀ * A₀ ^ 2 * ((ω - 1) * ((ω - 1) * (ω * (ω + 1))))
        ≤ θ₀ * A₀ ^ 2 * ((ω - 1) * ((ω - 1) * (ω ^ 2 + ω + 1))) :=
          mul_le_mul_of_nonneg_left hp (by positivity)
      _ = θ₀ * (A₀ ^ 2 * ((ω - 1) * ((ω - 1) * (ω ^ 2 + ω + 1)))) := by ring
  have h5 := mul_le_mul_of_nonneg_left hprod hθ₀.le
  have h6 := mul_nonneg hθ₀.le (sq_nonneg (θ₀ * A₀ * (ω - 1)))
  nlinarith

private theorem strip_max (W : ℂ → ℂ) (M C : ℝ)
    (hd : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 / 4 → DifferentiableAt ℂ W z)
    (hM : ∀ z : ℂ, 0 < z.re → z.re < 1 / 4 → ‖W z‖ ≤ M)
    (h0 : ∀ z : ℂ, z.re = 0 → ‖W z‖ ≤ C) (h1 : ∀ z : ℂ, z.re = 1 / 4 → ‖W z‖ ≤ C)
    (z : ℂ) (hz0 : 0 ≤ z.re) (hz1 : z.re ≤ 1 / 4) : ‖W z‖ ≤ C := by
  refine PhragmenLindelof.vertical_strip (a := 0) (b := 1 / 4) ?_ ?_ h0 h1 hz0 hz1
  · apply DifferentiableOn.diffContOnCl
    intro w hw
    rw [Complex.closure_preimage_re, closure_Ioo (by norm_num)] at hw
    exact (hd w hw.1 hw.2).differentiableWithinAt
  · refine ⟨0, div_pos Real.pi_pos (by norm_num), 0, ?_⟩
    apply Asymptotics.IsBigO.of_bound M
    rw [Filter.eventually_inf_principal]
    exact Filter.Eventually.of_forall fun w hw => by simpa using hM w hw.1 hw.2

private def stripWeight (n : ℕ) (δ c : ℝ) (Q : ℂ → ℂ) (z : ℂ) : ℂ :=
  ((n : ℝ) : ℂ) * (-(δ : ℂ) * z + (c : ℂ) * (-I * Complex.log (Q z)))

private theorem stripWeight_differentiableAt (n : ℕ) (δ c : ℝ) {L : ℂ → ℂ} {z : ℂ}
    (hL : DifferentiableAt ℂ L z) :
    DifferentiableAt ℂ (fun w => ((n : ℝ) : ℂ) * (-(δ : ℂ) * w + (c : ℂ) * (-I * L w))) z := by
  fun_prop

private theorem re_stripWeight (n : ℕ) (δ c : ℝ) (Q : ℂ → ℂ) (z : ℂ) :
    (stripWeight n δ c Q z).re = n * (-δ * z.re + c * arg (Q z)) := by
  simp only [stripWeight, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.log_im]
  ring

theorem strip_bound (n : ℕ) {K g δ θ₀ : ℝ} (hK : 0 ≤ K) (hg : 0 ≤ g) (hδ : 0 ≤ δ)
    (hθ₀ : 0 ≤ θ₀) (Q : ℂ → ℂ)
    (hQ : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 / 4 → DifferentiableAt ℂ (fun w => Complex.log (Q w)) z)
    (P : ℝ → Prop) (hQright : ∀ y : ℝ, arg (Q (1 / 4 + y * I)) ≤ θ₀)
    (hQleft : ∀ t : ℝ, ¬ P t → arg (Q (t * I)) ≤ θ₀) (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (hlin : ∀ z : ℂ, 0 ≤ z.re → ‖f z‖ ≤ Real.exp (n * K * z.re))
    (hright : ∀ y : ℝ, ‖f (1 / 4 + y * I)‖ ≤ Real.exp (n * δ / 4))
    (hfP : ∀ t : ℝ, P t → ‖f (t * I)‖ ≤ Real.exp (-(n * g)))
    (z : ℂ) (h₀ : 0 ≤ z.re) (h₁ : z.re ≤ 1 / 4) :
    ‖f z‖ ≤ Real.exp (n * (δ * z.re - g / Real.pi * arg (Q z) + g * θ₀ / Real.pi)) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hpi := Real.pi_pos
  have hc0 : 0 ≤ g / Real.pi := div_nonneg hg hpi.le
  have harg : ∀ w : ℂ, g / Real.pi * arg (Q w) ≤ g := fun w => by
    calc g / Real.pi * arg (Q w) ≤ g / Real.pi * Real.pi :=
          mul_le_mul_of_nonneg_left (Complex.arg_le_pi _) hc0
      _ = g := div_mul_cancel₀ g hpi.ne'
  have hnorm : ∀ w : ℂ, ‖f w * Complex.exp (stripWeight n δ (g / Real.pi) Q w)‖ =
      ‖f w‖ * Real.exp (n * (-δ * w.re + g / Real.pi * arg (Q w))) := by
    intro w
    rw [norm_mul, Complex.norm_exp, re_stripWeight]
  have hD : ∀ w : ℂ, 0 ≤ w.re → w.re ≤ 1 / 4 →
      DifferentiableAt ℂ (fun u => f u * Complex.exp (stripWeight n δ (g / Real.pi) Q u)) w := by
    intro w hw₀ hw₁
    have hE : DifferentiableAt ℂ (stripWeight n δ (g / Real.pi) Q) w :=
      stripWeight_differentiableAt n δ (g / Real.pi) (hQ w hw₀ hw₁)
    exact (hf w).fun_mul hE.cexp
  have hM : ∀ w : ℂ, 0 < w.re → w.re < 1 / 4 →
      ‖f w * Complex.exp (stripWeight n δ (g / Real.pi) Q w)‖ ≤
        Real.exp (n * K * (1 / 4)) * Real.exp (n * g) := by
    intro w hw₀ hw₁
    rw [hnorm]
    have h2 : Real.exp (n * K * w.re) ≤ Real.exp (n * K * (1 / 4)) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hw₁.le (mul_nonneg hn hK))
    have h3 : Real.exp (n * (-δ * w.re + g / Real.pi * arg (Q w))) ≤ Real.exp (n * g) := by
      apply Real.exp_le_exp.2
      refine mul_le_mul_of_nonneg_left ?_ hn
      have := mul_nonneg hδ hw₀.le
      linarith [harg w]
    exact mul_le_mul ((hlin w hw₀.le).trans h2) h3 (Real.exp_pos _).le (Real.exp_pos _).le
  have hL : ∀ w : ℂ, w.re = 0 → ‖f w * Complex.exp (stripWeight n δ (g / Real.pi) Q w)‖ ≤
      Real.exp (n * (g * θ₀ / Real.pi)) := by
    intro w hw
    have hwt : w = (w.im : ℂ) * I := by
      conv_lhs => rw [← Complex.re_add_im w]
      rw [hw, Complex.ofReal_zero, zero_add]
    obtain ⟨t, rfl⟩ : ∃ t : ℝ, w = t * I := ⟨w.im, hwt⟩
    rw [hnorm, hw]
    by_cases hPt : P t
    · calc ‖f (t * I)‖ * Real.exp (n * (-δ * 0 + g / Real.pi * arg (Q (t * I))))
          ≤ Real.exp (-(n * g)) * Real.exp (n * g) := by
            refine mul_le_mul (hfP t hPt) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
              (Real.exp_pos _).le
            refine mul_le_mul_of_nonneg_left ?_ hn
            linarith [harg (t * I)]
        _ = 1 := by rw [← Real.exp_add]; simp
        _ ≤ Real.exp (n * (g * θ₀ / Real.pi)) :=
            Real.one_le_exp (mul_nonneg hn (div_nonneg (mul_nonneg hg hθ₀) hpi.le))
    · have hf1 : ‖f (t * I)‖ ≤ 1 := by
        have h1 := hlin (t * I) (le_of_eq hw.symm)
        rwa [hw, mul_zero, Real.exp_zero] at h1
      have hΘ := hQleft t hPt
      calc ‖f (t * I)‖ * Real.exp (n * (-δ * 0 + g / Real.pi * arg (Q (t * I))))
          ≤ 1 * Real.exp (n * (g * θ₀ / Real.pi)) := by
            refine mul_le_mul hf1 (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le zero_le_one
            refine mul_le_mul_of_nonneg_left ?_ hn
            have h4 := mul_le_mul_of_nonneg_left hΘ hc0
            have e : g / Real.pi * θ₀ = g * θ₀ / Real.pi := by ring
            linarith
        _ = Real.exp (n * (g * θ₀ / Real.pi)) := one_mul _
  have hR : ∀ w : ℂ, w.re = 1 / 4 → ‖f w * Complex.exp (stripWeight n δ (g / Real.pi) Q w)‖ ≤
      Real.exp (n * (g * θ₀ / Real.pi)) := by
    intro w hw
    have hwy : w = 1 / 4 + (w.im : ℂ) * I := by
      conv_lhs => rw [← Complex.re_add_im w]
      rw [hw, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
    obtain ⟨y, rfl⟩ : ∃ y : ℝ, w = 1 / 4 + y * I := ⟨w.im, hwy⟩
    rw [hnorm, hw]
    have h4 := mul_le_mul_of_nonneg_left (hQright y) hc0
    calc ‖f (1 / 4 + y * I)‖ *
          Real.exp (n * (-δ * (1 / 4) + g / Real.pi * arg (Q (1 / 4 + y * I))))
        ≤ Real.exp (n * δ / 4) * Real.exp (n * (-δ * (1 / 4) + g / Real.pi * θ₀)) := by
          refine mul_le_mul (hright y) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
            (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_left (by linarith) hn
      _ = Real.exp (n * (g * θ₀ / Real.pi)) := by
          rw [← Real.exp_add]
          congr 1
          ring
  have hPL := strip_max (fun u => f u * Complex.exp (stripWeight n δ (g / Real.pi) Q u))
    (Real.exp (n * K * (1 / 4)) * Real.exp (n * g)) (Real.exp (n * (g * θ₀ / Real.pi)))
    hD hM hL hR z h₀ h₁
  rw [hnorm] at hPL
  calc ‖f z‖ ≤ Real.exp (n * (g * θ₀ / Real.pi)) /
        Real.exp (n * (-δ * z.re + g / Real.pi * arg (Q z))) :=
        (le_div_iff₀ (Real.exp_pos _)).2 hPL
    _ = Real.exp (n * (δ * z.re - g / Real.pi * arg (Q z) + g * θ₀ / Real.pi)) := by
        rw [← Real.exp_sub]
        congr 1
        ring

private theorem disc_max (W : ℂ → ℂ) (hW : Differentiable ℂ W) (r : ℝ) (hr : 0 < r)
    (h : ∀ z : ℂ, ‖z‖ = r → ‖W z‖ ≤ 1) : ‖W 0‖ ≤ 1 := by
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := Metric.ball (0 : ℂ) r)
    Metric.isBounded_ball hW.diffContOnCl (fun z hz => ?_)
    (subset_closure (Metric.mem_ball_self hr))
  have hs := Metric.frontier_ball_subset_sphere hz
  exact h z (by simpa using hs)

private def discWeight (n : ℕ) (a₁ a₂ r ε : ℝ) (z : ℂ) : ℂ :=
  -(((n : ℝ) : ℂ) * (-(a₁ : ℂ) * z - (a₂ : ℂ) * (((r ^ 2 : ℝ) : ℂ) + z * z) + (ε : ℂ)))

private theorem re_discWeight (n : ℕ) (a₁ a₂ r ε : ℝ) (z : ℂ) :
    (discWeight n a₁ a₂ r ε z).re =
      -(n * (-a₁ * z.re - a₂ * (r ^ 2 + (z.re * z.re - z.im * z.im)) + ε)) := by
  simp only [discWeight, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

theorem disc_bound (n : ℕ) {d₀ C r ε : ℝ} (hr : 0 < r) (hC : 0 ≤ C) (hCr : C * r ≤ d₀ / 2)
    (hε : 0 ≤ ε) (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (hR : ∀ z : ℂ, ‖z‖ = r → 0 ≤ z.re → ‖f z‖ ≤ Real.exp (n * (-(d₀ * z.re) + ε)))
    (hL : ∀ z : ℂ, ‖z‖ = r → z.re ≤ 0 → ‖f z‖ ≤ Real.exp (n * (C * z.re ^ 2))) :
    ‖f 0‖ ≤ Real.exp (-(n * ((d₀ - C * r) * r / 4 - ε))) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hd₀ : 0 ≤ d₀ - C * r := by nlinarith [mul_nonneg hC hr.le]
  set a₂ := (d₀ - C * r) / (4 * r) with ha₂
  have ha₂0 : 0 ≤ a₂ := by
    rw [ha₂]
    exact div_nonneg hd₀ (by positivity)
  have ha₂r : 4 * r * a₂ = d₀ - C * r := by
    rw [ha₂, mul_div_assoc', div_eq_iff (by positivity)]
    ring
  have hEd : Differentiable ℂ (discWeight n ((d₀ + C * r) / 2) a₂ r ε) := by
    unfold discWeight
    fun_prop
  have hWd : Differentiable ℂ
      (fun z => f z * Complex.exp (discWeight n ((d₀ + C * r) / 2) a₂ r ε z)) :=
    hf.fun_mul hEd.cexp
  have hcirc : ∀ z : ℂ, ‖z‖ = r →
      ‖f z * Complex.exp (discWeight n ((d₀ + C * r) / 2) a₂ r ε z)‖ ≤ 1 := by
    intro z hz
    have hre := Complex.abs_re_le_norm z
    rw [hz] at hre
    have hx := abs_le.1 hre
    have hsq : z.re * z.re + z.im * z.im = r ^ 2 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hz]
    have hkey : r ^ 2 + (z.re * z.re - z.im * z.im) = 2 * (z.re * z.re) := by linarith
    have h3 : 4 * r * a₂ * z.re = (d₀ - C * r) * z.re := by rw [ha₂r]
    have hfz : ‖f z‖ ≤ Real.exp (n * (-((d₀ + C * r) / 2) * z.re -
        a₂ * (r ^ 2 + (z.re * z.re - z.im * z.im)) + ε)) := by
      rw [hkey]
      rcases le_or_gt 0 z.re with h0 | h0
      · refine (hR z hz h0).trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hn))
        have h4 : 0 ≤ a₂ * z.re * (r - z.re) := mul_nonneg (mul_nonneg ha₂0 h0) (by linarith)
        linarith
      · refine (hL z hz h0.le).trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hn))
        have h5 : 0 ≤ (C + 2 * a₂) * (-z.re) * (r + z.re) :=
          mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
        nlinarith
    rw [norm_mul, Complex.norm_exp, re_discWeight]
    refine (mul_le_mul_of_nonneg_right hfz (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [← Real.exp_add]
    simp
  have h0 := disc_max _ hWd r hr hcirc
  rw [norm_mul, Complex.norm_exp, re_discWeight, Complex.zero_re, Complex.zero_im] at h0
  refine ((le_div_iff₀ (Real.exp_pos _)).2 h0).trans (le_of_eq ?_)
  rw [one_div, ← Real.exp_neg]
  congr 1
  linear_combination (-(n : ℝ) * r / 4) * ha₂r

theorem arg_moebius_circle {r τ A₀ ω θ₀ : ℝ} (hτ : 0 < τ) (hτ₁ : τ ≤ 1 / (4 * Real.pi))
    (hω : ω = Real.exp (2 * Real.pi * τ)) (hr : 0 < r) (hr₁ : r ≤ τ / 16) (hA₀ : 1 ≤ A₀)
    (hθ₀ : 0 < θ₀) (hθ₁ : θ₀ ≤ 1 / 4) (z : ℂ) (hz : ‖z‖ = r) (hx : 0 ≤ z.re) :
    8 * Real.pi / 9 * z.re * ((ω ^ 2 - 1) / (A₀ * ω ^ 3)) ≤
      arg (moebius (A₀ * ω) (A₀ * ω ^ 3) (θ₀ * A₀ * (ω - 1)) z) := by
  have hpi := Real.pi_pos
  have hre := Complex.abs_re_le_norm z
  have him := Complex.abs_im_le_norm z
  rw [hz] at hre him
  have hx1 : z.re ≤ r := (le_abs_self z.re).trans hre
  have hy1 : z.im ≤ r := (le_abs_self z.im).trans him
  have h4τ : 4 * Real.pi * τ ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at hτ₁
    linarith
  have hπr : Real.pi * r ≤ Real.pi * (τ / 16) := mul_le_mul_of_nonneg_left hr₁ hpi.le
  have h4r : 4 * Real.pi * r ≤ 1 / 16 := by linarith
  have hu0 : 0 ≤ 4 * Real.pi * r := by positivity
  have hω1 : 1 + 2 * Real.pi * τ ≤ ω := by
    rw [hω]
    linarith [Real.add_one_le_exp (2 * Real.pi * τ)]
  have hπτ : 0 < Real.pi * τ := mul_pos hpi hτ
  have hω0 : 1 < ω := by linarith
  have hωpos : 0 < ω := by linarith
  have hA₀pos : 0 < A₀ := by linarith
  have hη : 0 < θ₀ * A₀ * (ω - 1) := mul_pos (mul_pos hθ₀ hA₀pos) (by linarith)
  have hAω : ω ≤ A₀ * ω := by nlinarith [mul_nonneg (sub_nonneg.2 hA₀) hωpos.le]
  have hs1 : 1 ≤ A₀ * ω := by linarith
  obtain ⟨hω2, hω3', hs⟩ := pow_bounds_of_one_lt hA₀pos hω0
  have hs12 := hs.le
  have hexp : 1 - 4 * Real.pi * r ≤ Real.exp (-4 * Real.pi * z.im) := by
    have h := Real.add_one_le_exp (-4 * Real.pi * z.im)
    have h' : Real.pi * z.im ≤ Real.pi * r := mul_le_mul_of_nonneg_left hy1 hpi.le
    linarith
  have hsin : 4 * Real.pi * z.re * (1 - (4 * Real.pi * r) ^ 2 / 6) ≤
      Real.sin (4 * Real.pi * z.re) := by
    rcases hx.eq_or_lt with h0 | h0
    · rw [← h0]
      simp
    · have hu : 0 < 4 * Real.pi * z.re := by positivity
      have hua : 4 * Real.pi * z.re ≤ 4 * Real.pi * r :=
        mul_le_mul_of_nonneg_left hx1 (by positivity)
      have hsq : (4 * Real.pi * z.re) ^ 2 ≤ (4 * Real.pi * r) ^ 2 := pow_le_pow_left₀ hu.le hua 2
      nlinarith [mul_le_mul_of_nonneg_left hsq hu.le, Real.sin_gt_sub_cube hu]
  have hA : 15 / 16 ≤ 1 - 4 * Real.pi * r := by linarith
  have hB : 1535 / 1536 ≤ 1 - (4 * Real.pi * r) ^ 2 / 6 := by nlinarith
  have hc : 1 / 2 ≤ (1 - 4 * Real.pi * r) * (1 - (4 * Real.pi * r) ^ 2 / 6) := by
    have := mul_le_mul hA hB (by norm_num) (by linarith)
    linarith
  have hzim : 2 * Real.pi * z.re ≤ (B0031.zq z).im := by
    rw [B0031.im_zq]
    have hl : 0 ≤ 4 * Real.pi * z.re * (1 - (4 * Real.pi * r) ^ 2 / 6) :=
      mul_nonneg (by positivity) (by linarith)
    have hm := mul_le_mul hexp hsin hl (Real.exp_pos _).le
    have hx4 : 0 ≤ 4 * Real.pi * z.re := by positivity
    have h5 := mul_le_mul_of_nonneg_left hc hx4
    linarith
  have hwim : 2 * Real.pi * z.re ≤ (shiftedExp (θ₀ * A₀ * (ω - 1)) z).im := by
    rw [im_shiftedExp]
    linarith
  have hwpos : 0 < (shiftedExp (θ₀ * A₀ * (ω - 1)) z).im := by
    rw [im_shiftedExp]
    have : 0 ≤ 2 * Real.pi * z.re := by positivity
    linarith
  have hzq1 : ‖B0031.zq z - 1‖ ≤ 8 * Real.pi * r := by
    have h4 : 4 * (Real.pi : ℂ) = ((4 * Real.pi : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul, Complex.ofReal_ofNat]
    have hn : ‖4 * (Real.pi : ℂ) * I * z‖ = 4 * Real.pi * r := by
      rw [h4, norm_mul, norm_mul, Complex.norm_I,
        Complex.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * Real.pi), hz]
      ring
    have h1 : ‖4 * (Real.pi : ℂ) * I * z‖ ≤ 1 := by
      rw [hn]
      linarith
    calc ‖B0031.zq z - 1‖ = ‖Complex.exp (4 * Real.pi * I * z) - 1‖ := rfl
      _ ≤ 2 * ‖4 * (Real.pi : ℂ) * I * z‖ := Complex.norm_exp_sub_one_le h1
      _ = 8 * Real.pi * r := by rw [hn]; ring
  have hnorm_le : ∀ s : ℝ, 1 ≤ s → ‖shiftedExp (θ₀ * A₀ * (ω - 1)) z - (s : ℂ)‖ ≤
      (s - 1) + 8 * Real.pi * r + θ₀ * A₀ * (ω - 1) := by
    intro s hs
    have he : shiftedExp (θ₀ * A₀ * (ω - 1)) z - (s : ℂ) =
        (B0031.zq z - 1) + ((θ₀ * A₀ * (ω - 1) : ℝ) : ℂ) * I - ((s - 1 : ℝ) : ℂ) := by
      rw [shiftedExp, Complex.ofReal_sub, Complex.ofReal_one]
      ring
    have h1 : ‖((θ₀ * A₀ * (ω - 1) : ℝ) : ℂ) * I‖ = θ₀ * A₀ * (ω - 1) := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_of_nonneg hη.le]
    have h2 : ‖((s - 1 : ℝ) : ℂ)‖ = s - 1 := Complex.norm_of_nonneg (by linarith)
    rw [he]
    linarith [norm_sub_le ((B0031.zq z - 1) + ((θ₀ * A₀ * (ω - 1) : ℝ) : ℂ) * I)
        ((s - 1 : ℝ) : ℂ),
      norm_add_le (B0031.zq z - 1) (((θ₀ * A₀ * (ω - 1) : ℝ) : ℂ) * I), hzq1, h1, h2]
  have h8 : 8 * Real.pi * r ≤ (A₀ * ω - 1) / 4 := by linarith
  have hη4 : θ₀ * A₀ * (ω - 1) ≤ (A₀ * ω - 1) / 4 := by
    have h1 : θ₀ * (A₀ * (ω - 1)) ≤ 1 / 4 * (A₀ * (ω - 1)) :=
      mul_le_mul_of_nonneg_right hθ₁ (mul_nonneg hA₀pos.le (by linarith))
    linarith
  have hN1 : ‖shiftedExp (θ₀ * A₀ * (ω - 1)) z - ((A₀ * ω : ℝ) : ℂ)‖ ≤ 3 / 2 * (A₀ * ω - 1) := by
    have := hnorm_le (A₀ * ω) hs1
    linarith
  have hN2 : ‖shiftedExp (θ₀ * A₀ * (ω - 1)) z - ((A₀ * ω ^ 3 : ℝ) : ℂ)‖ ≤
      3 / 2 * (A₀ * ω ^ 3 - 1) := by
    have := hnorm_le (A₀ * ω ^ 3) (hs1.trans hs12)
    linarith
  have hNpos : 0 < ‖shiftedExp (θ₀ * A₀ * (ω - 1)) z - ((A₀ * ω : ℝ) : ℂ)‖ *
      ‖shiftedExp (θ₀ * A₀ * (ω - 1)) z - ((A₀ * ω ^ 3 : ℝ) : ℂ)‖ :=
    mul_pos (norm_pos_iff.2 (B0031.sub_real_ne_zero _ hwpos))
      (norm_pos_iff.2 (B0031.sub_real_ne_zero _ hwpos))
  have hNN : ‖shiftedExp (θ₀ * A₀ * (ω - 1)) z - ((A₀ * ω : ℝ) : ℂ)‖ *
      ‖shiftedExp (θ₀ * A₀ * (ω - 1)) z - ((A₀ * ω ^ 3 : ℝ) : ℂ)‖ ≤
      9 / 4 * (A₀ * ω * (A₀ * ω ^ 3)) := by
    calc ‖shiftedExp (θ₀ * A₀ * (ω - 1)) z - ((A₀ * ω : ℝ) : ℂ)‖ *
          ‖shiftedExp (θ₀ * A₀ * (ω - 1)) z - ((A₀ * ω ^ 3 : ℝ) : ℂ)‖
        ≤ (3 / 2 * (A₀ * ω - 1)) * (3 / 2 * (A₀ * ω ^ 3 - 1)) :=
          mul_le_mul hN1 hN2 (norm_nonneg _) (by linarith)
      _ ≤ 9 / 4 * (A₀ * ω * (A₀ * ω ^ 3)) := by nlinarith
  have hge := B0031.arg_moebius_ge (s₁ := A₀ * ω) (s₂ := A₀ * ω ^ 3)
    (w := shiftedExp (θ₀ * A₀ * (ω - 1)) z) hwpos hs
  rw [div_le_iff₀ hNpos] at hge
  have hQ0 : 0 ≤ (ω ^ 2 - 1) / (A₀ * ω ^ 3) := div_nonneg (by linarith) (by positivity)
  have hL0 : 0 ≤ 8 * Real.pi / 9 * z.re * ((ω ^ 2 - 1) / (A₀ * ω ^ 3)) :=
    mul_nonneg (mul_nonneg (by positivity) hx) hQ0
  have hQS : (ω ^ 2 - 1) / (A₀ * ω ^ 3) * (A₀ * ω * (A₀ * ω ^ 3)) =
      (ω ^ 2 - 1) * (A₀ * ω) := by
    rw [div_mul_eq_mul_div, div_eq_iff (by positivity)]
    ring
  refine le_of_mul_le_mul_right ?_ hNpos
  calc _ ≤ 8 * Real.pi / 9 * z.re * ((ω ^ 2 - 1) / (A₀ * ω ^ 3)) *
        (9 / 4 * (A₀ * ω * (A₀ * ω ^ 3))) := mul_le_mul_of_nonneg_left hNN hL0
    _ = (A₀ * ω ^ 3 - A₀ * ω) * (2 * Real.pi * z.re) := by
        linear_combination (2 * Real.pi * z.re) * hQS
    _ ≤ (A₀ * ω ^ 3 - A₀ * ω) * (shiftedExp (θ₀ * A₀ * (ω - 1)) z).im :=
        mul_le_mul_of_nonneg_left hwim (by linarith)
    _ ≤ _ := hge

private theorem phragmen_lindelof_bound_of_neg (n : ℕ) (K g δ t₀ τ r γ : ℝ) (hK : 0 < K)
    (hg : 0 < g) (ht₀ : t₀ < 0) (hτ : 0 < τ) (hτ₁ : τ ≤ |t₀| / 2) (hτ₂ : τ ≤ 1 / (4 * Real.pi))
    (hγ : γ = 5 * g * τ * Real.exp (-(4 * Real.pi * |t₀|))) (hδ₀ : 0 ≤ δ) (hδ : δ ≤ γ / 2)
    (hr : 0 < r) (hr₁ : r ≤ τ / 16) (hr₂ : r * K ^ 2 ≤ γ / 4) (hr₃ : 2 * r * K ≤ 1) (f : ℂ → ℂ)
    (hf : Differentiable ℂ f)
    (hlin : ∀ z : ℂ, 0 ≤ z.re → ‖f z‖ ≤ Real.exp (n * K * z.re))
    (hquad : ∀ z : ℂ, z.re ≤ 0 → 2 * |z.re| * K ≤ 1 → ‖f z‖ ≤ Real.exp (n * K ^ 2 * z.re ^ 2))
    (hright : ∀ y : ℝ, ‖f (1 / 4 + y * I)‖ ≤ Real.exp (n * δ / 4))
    (hint : ∀ t : ℝ, |t - t₀| ≤ τ → ‖f (t * I)‖ ≤ Real.exp (-(n * g))) :
    ‖f 0‖ ≤ Real.exp (-(n * (γ * r / 32))) := by
  have habs : |t₀| = -t₀ := abs_of_neg ht₀
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hE0 : 0 < Real.exp (-(4 * Real.pi * |t₀|)) := Real.exp_pos _
  set E := Real.exp (-(4 * Real.pi * |t₀|)) with hE
  set A₀ := Real.exp (4 * Real.pi * (-t₀ - τ)) with hA₀
  set ω := Real.exp (2 * Real.pi * τ) with hω
  set θ₀ := Real.pi * γ * r / (32 * g) with hθ₀
  have hγ0 : 0 < γ := by
    rw [hγ]
    positivity
  have hπτ : Real.pi * τ ≤ 1 / 4 := by
    rw [le_div_iff₀ (by positivity)] at hτ₂
    linarith
  have hτ12 : τ ≤ 1 / 12 := by linarith [mul_lt_mul_of_pos_right hpi3 hτ]
  have hA₀pos : 0 < A₀ := by
    rw [hA₀]
    exact Real.exp_pos _
  have hA₀1 : 1 ≤ A₀ := by
    rw [hA₀]
    exact Real.one_le_exp (mul_nonneg (by positivity) (by rw [habs] at hτ₁; linarith))
  have hω1 : 1 + 2 * Real.pi * τ ≤ ω := by
    rw [hω]
    linarith [Real.add_one_le_exp (2 * Real.pi * τ)]
  have hπτ0 : 0 < Real.pi * τ := mul_pos hpi hτ
  have hω0 : 1 < ω := by linarith
  have hωpos : 0 < ω := by linarith
  have hθpos : 0 < θ₀ := by
    rw [hθ₀]
    positivity
  have hθ' : θ₀ = 5 * (Real.pi * τ) * E * r / 32 := by
    rw [hθ₀, hγ, div_eq_iff (by positivity)]
    ring
  have hE1 : E ≤ 1 := by
    rw [hE]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hθ14 : θ₀ ≤ 1 / 4 := by
    rw [hθ']
    have hr1 : r ≤ 1 := by linarith
    have h1 : Real.pi * τ * E * r ≤ 1 / 4 * 1 * 1 :=
      mul_le_mul (mul_le_mul hπτ hE1 hE0.le (by norm_num)) hr1 hr.le (by norm_num)
    linarith
  have hε : g * θ₀ / Real.pi = γ * r / 32 := by
    rw [hθ₀, mul_div_assoc', div_div, div_eq_iff (by positivity)]
    ring
  have hA₀ω4 : A₀ * ω ^ 4 = Real.exp (4 * Real.pi * (-t₀ + τ)) := by
    rw [hA₀, hω, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  have hEA : E * (A₀ * ω ^ 3) = ω := by
    rw [hE, hA₀, hω, habs, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    congr 1
    push_cast
    ring
  have hη : 0 < θ₀ * A₀ * (ω - 1) := mul_pos (mul_pos hθpos hA₀pos) (by linarith)
  obtain ⟨hω2, hω3', hs⟩ := pow_bounds_of_one_lt hA₀pos hω0
  have hQd : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 / 4 → DifferentiableAt ℂ
      (fun w => Complex.log (moebius (A₀ * ω) (A₀ * ω ^ 3) (θ₀ * A₀ * (ω - 1)) w)) z := by
    intro z h₀ h₁
    have hz : 0 < (shiftedExp (θ₀ * A₀ * (ω - 1)) z).im :=
      lt_of_lt_of_le hη (im_shiftedExp_ge _ z h₀ h₁)
    have hslit : moebius (A₀ * ω) (A₀ * ω ^ 3) (θ₀ * A₀ * (ω - 1)) z ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.2 (Or.inr (B0031.im_moebius_pos hz hs).ne')
    exact (moebius_differentiableAt _ _ _ hz).clog hslit
  have hleft : ∀ t : ℝ, ¬ |t - t₀| ≤ τ →
      arg (moebius (A₀ * ω) (A₀ * ω ^ 3) (θ₀ * A₀ * (ω - 1)) (t * I)) ≤ θ₀ := by
    intro t ht
    rw [not_le] at ht
    apply arg_moebius_left_out hA₀pos hω0 hθpos t
    rcases lt_abs.mp ht with h | h
    · left
      rw [hA₀]
      refine Real.exp_le_exp.2 ?_
      linarith [mul_lt_mul_of_pos_left h hpi]
    · right
      rw [hA₀ω4]
      refine Real.exp_le_exp.2 ?_
      linarith [mul_lt_mul_of_pos_left h hpi]
  have hstrip : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 / 4 → ‖f z‖ ≤ Real.exp (n * (δ * z.re -
      g / Real.pi * arg (moebius (A₀ * ω) (A₀ * ω ^ 3) (θ₀ * A₀ * (ω - 1)) z) +
      g * θ₀ / Real.pi)) :=
    fun z h₀ h₁ => strip_bound n hK.le hg.le hδ₀ hθpos.le _ hQd (fun t => |t - t₀| ≤ τ)
      (arg_moebius_right hA₀pos hω0 hθpos) hleft f hf hlin hright hint z h₀ h₁
  have h2 : 2 * Real.pi * τ * E ≤ (ω ^ 2 - 1) / (A₀ * ω ^ 3) := by
    have e : 2 * Real.pi * τ * E * (A₀ * ω ^ 3) = 2 * Real.pi * τ * ω := by
      calc 2 * Real.pi * τ * E * (A₀ * ω ^ 3) = 2 * Real.pi * τ * (E * (A₀ * ω ^ 3)) := by ring
        _ = 2 * Real.pi * τ * ω := by rw [hEA]
    rw [le_div_iff₀ (by positivity), e]
    nlinarith [mul_nonneg hωpos.le (by linarith : (0 : ℝ) ≤ ω - 1 - 2 * Real.pi * τ)]
  have hcirc : ∀ z : ℂ, ‖z‖ = r → 0 ≤ z.re →
      γ * z.re ≤ g / Real.pi * arg (moebius (A₀ * ω) (A₀ * ω ^ 3) (θ₀ * A₀ * (ω - 1)) z) := by
    intro z hz hx
    have h1 := arg_moebius_circle hτ hτ₂ hω hr hr₁ hA₀1 hθpos hθ14 z hz hx
    set Qv := (ω ^ 2 - 1) / (A₀ * ω ^ 3)
    have hτE : 0 ≤ τ * E := by positivity
    have h4 : 5 * τ * E ≤ 8 / 9 * Qv := by
      have := mul_le_mul_of_nonneg_right hpi3.le hτE
      linarith
    have hgx : 0 ≤ g * z.re := mul_nonneg hg.le hx
    have e : g / Real.pi * (8 * Real.pi / 9 * z.re * Qv) = 8 / 9 * (g * z.re) * Qv := by
      rw [div_mul_eq_mul_div, div_eq_iff hpi.ne']
      ring
    have h3 : γ * z.re ≤ g / Real.pi * (8 * Real.pi / 9 * z.re * Qv) := by
      rw [e, hγ]
      have := mul_le_mul_of_nonneg_left h4 hgx
      linarith
    exact h3.trans (mul_le_mul_of_nonneg_left h1 (div_nonneg hg.le hpi.le))
  have hR : ∀ z : ℂ, ‖z‖ = r → 0 ≤ z.re →
      ‖f z‖ ≤ Real.exp (n * (-((γ - δ) * z.re) + γ * r / 32)) := by
    intro z hz hx
    have hre := Complex.abs_re_le_norm z
    rw [hz] at hre
    have hx1 : z.re ≤ 1 / 4 := by linarith [le_abs_self z.re]
    refine (hstrip z hx hx1).trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hn))
    have := hcirc z hz hx
    rw [hε]
    linarith
  have hL : ∀ z : ℂ, ‖z‖ = r → z.re ≤ 0 → ‖f z‖ ≤ Real.exp (n * (K ^ 2 * z.re ^ 2)) := by
    intro z hz hx
    have hre := Complex.abs_re_le_norm z
    rw [hz] at hre
    have h2' : 2 * |z.re| * K ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hre (by positivity : (0 : ℝ) ≤ 2 * K)
      linarith
    have := hquad z hx h2'
    rwa [mul_assoc] at this
  have hCr : K ^ 2 * r ≤ (γ - δ) / 2 := by linarith
  have hdisc := disc_bound n hr (sq_nonneg K) hCr (by positivity) f hf hR hL
  refine hdisc.trans (Real.exp_le_exp.2 ?_)
  have h5 : γ * r / 32 ≤ (γ - δ - K ^ 2 * r) * r / 4 - γ * r / 32 := by
    have h6 : γ / 4 ≤ γ - δ - K ^ 2 * r := by linarith
    have := mul_le_mul_of_nonneg_right h6 hr.le
    linarith
  have := mul_le_mul_of_nonneg_left h5 hn
  linarith

theorem phragmen_lindelof_bound (n : ℕ) (K g δ t₀ τ r γ : ℝ) (hK : 0 < K) (hg : 0 < g)
    (ht₀ : t₀ ≠ 0) (hτ : 0 < τ) (hτ₁ : τ ≤ |t₀| / 2) (hτ₂ : τ ≤ 1 / (4 * Real.pi))
    (hγ : γ = 5 * g * τ * Real.exp (-(4 * Real.pi * |t₀|))) (hδ₀ : 0 ≤ δ) (hδ : δ ≤ γ / 2)
    (hr : 0 < r) (hr₁ : r ≤ τ / 16) (hr₂ : r * K ^ 2 ≤ γ / 4) (hr₃ : 2 * r * K ≤ 1) (f : ℂ → ℂ)
    (hf : Differentiable ℂ f)
    (hlin : ∀ z : ℂ, 0 ≤ z.re → ‖f z‖ ≤ Real.exp (n * K * z.re))
    (hquad : ∀ z : ℂ, z.re ≤ 0 → 2 * |z.re| * K ≤ 1 → ‖f z‖ ≤ Real.exp (n * K ^ 2 * z.re ^ 2))
    (hright : ∀ y : ℝ, ‖f (1 / 4 + y * I)‖ ≤ Real.exp (n * δ / 4))
    (hint : ∀ t : ℝ, |t - t₀| ≤ τ → ‖f (t * I)‖ ≤ Real.exp (-(n * g))) :
    ‖f 0‖ ≤ Real.exp (-(n * (γ * r / 32))) := by
  rcases lt_or_gt_of_ne ht₀ with hneg | hpos
  · exact phragmen_lindelof_bound_of_neg n K g δ t₀ τ r γ hK hg hneg hτ hτ₁ hτ₂ hγ hδ₀ hδ hr hr₁
      hr₂ hr₃ f hf hlin hquad hright hint
  · have habs : |-t₀| = |t₀| := abs_neg t₀
    have hnorm : ∀ z : ℂ, ‖(starRingEnd ℂ) (f ((starRingEnd ℂ) z))‖ = ‖f ((starRingEnd ℂ) z)‖ :=
      fun z => Complex.norm_conj _
    have hfd : Differentiable ℂ fun z => (starRingEnd ℂ) (f ((starRingEnd ℂ) z)) := by
      intro z
      have h := (hf ((starRingEnd ℂ) z)).conj_conj
      rw [Complex.conj_conj] at h
      exact h
    have hc1 : ∀ y : ℝ, (starRingEnd ℂ) (1 / 4 + (y : ℂ) * I) = 1 / 4 + ((-y : ℝ) : ℂ) * I := by
      intro y
      rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, map_div₀, map_one, map_ofNat]
      push_cast
      ring
    have hc2 : ∀ t : ℝ, (starRingEnd ℂ) ((t : ℂ) * I) = ((-t : ℝ) : ℂ) * I := by
      intro t
      rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
      push_cast
      ring
    have h := phragmen_lindelof_bound_of_neg n K g δ (-t₀) τ r γ hK hg (by linarith) hτ
      (by rw [habs]; exact hτ₁) hτ₂ (by rw [habs]; exact hγ) hδ₀ hδ hr hr₁ hr₂ hr₃
      (fun z => (starRingEnd ℂ) (f ((starRingEnd ℂ) z))) hfd
      (fun z hz => by
        rw [hnorm]
        have h1 := hlin ((starRingEnd ℂ) z) (by rwa [Complex.conj_re])
        rwa [Complex.conj_re] at h1)
      (fun z hz hz2 => by
        rw [hnorm]
        have h1 := hquad ((starRingEnd ℂ) z) (by rwa [Complex.conj_re])
          (by rwa [Complex.conj_re])
        rwa [Complex.conj_re] at h1)
      (fun y => by
        rw [hnorm, hc1]
        exact hright (-y))
      (fun t ht => by
        rw [hnorm, hc2]
        refine hint (-t) ?_
        rw [show -t - t₀ = -(t - -t₀) by ring, abs_neg]
        exact ht)
    simpa only [map_zero, Complex.norm_conj] using h

end

end B0042
