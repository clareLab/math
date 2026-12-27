module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

noncomputable section

open MeasureTheory Complex Real

namespace Selberg.GapTwo.Gauss

def mom (n : ℕ) : ℝ := ∫ u : ℝ, u ^ (2 * n) * Real.exp (-1 * u ^ 2)

theorem integrable_mom {c : ℝ} (hc : 0 < c) (n : ℕ) :
    Integrable (fun t : ℝ => t ^ (2 * n) * Real.exp (-c * t ^ 2)) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq hc (s := ((2 * n : ℕ) : ℝ))
    (lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg _))
  simpa only [Real.rpow_natCast] using h

theorem mom_nonneg (n : ℕ) : 0 ≤ mom n :=
  integral_nonneg fun u => mul_nonneg (by rw [pow_mul]; positivity) (Real.exp_pos _).le

theorem integral_mom {c : ℝ} (hc : 0 < c) (n : ℕ) :
    ∫ t : ℝ, t ^ (2 * n) * Real.exp (-c * t ^ 2) = mom n / (c ^ n * √c) := by
  have h := Measure.integral_comp_mul_left (fun u : ℝ => u ^ (2 * n) * Real.exp (-1 * u ^ 2)) (√c)
  have hs : 0 < √c := Real.sqrt_pos.2 hc
  have e : (fun x : ℝ => (√c * x) ^ (2 * n) * Real.exp (-1 * (√c * x) ^ 2)) =
      fun x => c ^ n * (x ^ (2 * n) * Real.exp (-c * x ^ 2)) := by
    funext x
    rw [mul_pow, pow_mul, Real.sq_sqrt hc.le, mul_pow (√c), Real.sq_sqrt hc.le]
    ring_nf
  simp only [e, integral_const_mul, smul_eq_mul, abs_inv, abs_of_pos hs] at h
  rw [eq_div_iff (by positivity)]
  unfold mom
  field_simp at h ⊢
  linarith

theorem pow_div_le {Λ a₀ c m : ℝ} {j n : ℕ} (hΛ : 1 ≤ Λ) (ha₀ : 0 < a₀) (hc : Λ * a₀ ≤ c)
    (hm : 0 ≤ m) (hj : j + 1 ≤ n) :
    Λ ^ j * (m / (c ^ n * √c)) ≤ m / (a₀ ^ n * √a₀) * (Λ * √Λ)⁻¹ := by
  have hΛ0 : 0 < Λ := by linarith
  have hc0 : 0 < c := lt_of_lt_of_le (by positivity) hc
  have h1 : Λ ^ j * Λ ≤ Λ ^ n := by rw [← pow_succ]; exact pow_le_pow_right₀ hΛ hj
  have h2 : (Λ * a₀) ^ n ≤ c ^ n := pow_le_pow_left₀ (by positivity) hc n
  have h3 : √Λ * √a₀ ≤ √c := by rw [← Real.sqrt_mul hΛ0.le]; exact Real.sqrt_le_sqrt hc
  have hD : Λ ^ j * (a₀ ^ n * √a₀ * (Λ * √Λ)) ≤ c ^ n * √c := by
    calc Λ ^ j * (a₀ ^ n * √a₀ * (Λ * √Λ)) = (Λ ^ j * Λ) * a₀ ^ n * (√Λ * √a₀) := by ring
      _ ≤ Λ ^ n * a₀ ^ n * (√Λ * √a₀) := by gcongr
      _ = (Λ * a₀) ^ n * (√Λ * √a₀) := by ring
      _ ≤ c ^ n * √c := by gcongr
  have hpos : 0 < Λ ^ j * (a₀ ^ n * √a₀ * (Λ * √Λ)) := by positivity
  calc Λ ^ j * (m / (c ^ n * √c)) ≤ Λ ^ j * (m / (Λ ^ j * (a₀ ^ n * √a₀ * (Λ * √Λ)))) := by
        gcongr
    _ = m / (a₀ ^ n * √a₀) * (Λ * √Λ)⁻¹ := by
        field_simp

def Ws (Λ : ℝ) (b v : ℂ) (t : ℝ) : ℂ := I * Λ * (b * ((1 - I) * t) ^ 3) + v * ((1 - I) * t)

def Zs (Ψ : ℝ → ℂ) (Λ c : ℝ) (v : ℂ) (t : ℝ) : ℂ := I * Λ * Ψ t + v * ((1 - I) * t) + c * t ^ 2

def Es (Ψ : ℝ → ℂ) (Λ c : ℝ) (b v : ℂ) (t : ℝ) : ℂ := cexp (Zs Ψ Λ c v t) - 1 - Ws Λ b v t

def Bd (Λ M c t : ℝ) : ℝ :=
  Λ * M * (t ^ (2 * 2) * Real.exp (-c * t ^ 2)) +
    192 * Real.exp (11 * M) * Λ ^ 2 * M ^ 2 * (t ^ (2 * 3) * Real.exp (-c * t ^ 2)) +
    12 * Real.exp (11 * M) * M ^ 2 * (t ^ (2 * 1) * Real.exp (-c * t ^ 2)) +
    3 * Real.exp (11 * M) * Λ ^ 2 * M ^ 2 * (t ^ (2 * 4) * Real.exp (-c * t ^ 2))

theorem split_exp (Ψ : ℝ → ℂ) (Λ c : ℝ) (b v : ℂ) (t : ℝ) :
    cexp (I * Λ * Ψ t + v * ((1 - I) * t)) =
      (Real.exp (-c * t ^ 2) : ℂ) + (Real.exp (-c * t ^ 2) : ℂ) * Ws Λ b v t +
        (Real.exp (-c * t ^ 2) : ℂ) * Es Ψ Λ c b v t := by
  have h : cexp (I * Λ * Ψ t + v * ((1 - I) * t)) =
      (Real.exp (-c * t ^ 2) : ℂ) * cexp (Zs Ψ Λ c v t) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add, Zs]
    congr 1
    push_cast
    ring
  rw [h, Es]
  ring

theorem integral_odd {f : ℝ → ℂ} (hf : ∀ t, f (-t) = -f t) (T : ℝ) :
    ∫ t in (-T)..T, f t = 0 := by
  have h := intervalIntegral.integral_comp_neg (a := -T) (b := T) f
  rw [neg_neg] at h
  simp only [hf, intervalIntegral.integral_neg] at h
  linear_combination (-1 / 2 : ℂ) * h

theorem integral_GW (Λ c : ℝ) (b v : ℂ) (T : ℝ) :
    ∫ t in (-T)..T, (Real.exp (-c * t ^ 2) : ℂ) * Ws Λ b v t = 0 :=
  integral_odd (fun t => by simp only [Ws, neg_sq]; push_cast; ring) T

theorem norm_one_sub_I_le : ‖(1 : ℂ) - I‖ ≤ 2 := by
  calc ‖(1 : ℂ) - I‖ ≤ ‖(1 : ℂ)‖ + ‖I‖ := norm_sub_le _ _
    _ = 2 := by rw [norm_one, Complex.norm_I]; norm_num

theorem norm_E_le {Ψ : ℝ → ℂ} {Λ a c M : ℝ} {b v : ℂ} {t : ℝ} (hc : c = Λ * a) (hΛ : 0 ≤ Λ)
    (hM : 0 ≤ M) (hb : ‖b‖ ≤ M) (hv : ‖v‖ ≤ M) (ht1 : |t| ≤ 1) (ht3 : Λ * |t| ^ 3 ≤ 1)
    (hR : ‖Ψ t - (-(a : ℂ) * ((1 - I) * t) ^ 2 / 2 + b * ((1 - I) * t) ^ 3)‖ ≤ M * t ^ 4) :
    ‖Es Ψ Λ c b v t‖ ≤ Λ * M * t ^ 4 + 3 * Real.exp (11 * M) *
      (64 * Λ ^ 2 * M ^ 2 * t ^ 6 + 4 * M ^ 2 * t ^ 2 + Λ ^ 2 * M ^ 2 * t ^ 8) := by
  subst hc
  have hu0 : 0 ≤ |t| := abs_nonneg t
  have hW : ‖Ws Λ b v t‖ ≤ 8 * Λ * M * |t| ^ 3 + 2 * M * |t| := by
    have h1 := norm_one_sub_I_le
    calc ‖Ws Λ b v t‖ ≤ ‖I * Λ * (b * ((1 - I) * t) ^ 3)‖ + ‖v * ((1 - I) * t)‖ :=
          norm_add_le _ _
      _ = Λ * (‖b‖ * (‖1 - I‖ * |t|) ^ 3) + ‖v‖ * (‖1 - I‖ * |t|) := by
          simp only [norm_mul, norm_pow, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg hΛ, one_mul]
      _ ≤ Λ * (M * (2 * |t|) ^ 3) + M * (2 * |t|) := by gcongr
      _ = 8 * Λ * M * |t| ^ 3 + 2 * M * |t| := by ring
  have hZW : Zs Ψ Λ (Λ * a) v t - Ws Λ b v t =
      I * Λ * (Ψ t - (-(a : ℂ) * ((1 - I) * t) ^ 2 / 2 + b * ((1 - I) * t) ^ 3)) := by
    simp only [Zs, Ws]
    push_cast
    linear_combination ((Λ : ℂ) * a * t ^ 2 - (Λ : ℂ) * a * t ^ 2 * I / 2) * I_sq
  have hD : ‖Zs Ψ Λ (Λ * a) v t - Ws Λ b v t‖ ≤ Λ * M * t ^ 4 := by
    rw [hZW, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hΛ, one_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hR hΛ
  have h4 : t ^ 4 = |t| ^ 4 := (Even.pow_abs ⟨2, rfl⟩ t).symm
  have hZ : ‖Zs Ψ Λ (Λ * a) v t‖ ≤ 8 * Λ * M * |t| ^ 3 + 2 * M * |t| + Λ * M * |t| ^ 4 := by
    have := norm_add_le (Ws Λ b v t) (Zs Ψ Λ (Λ * a) v t - Ws Λ b v t)
    rw [add_sub_cancel] at this
    rw [← h4]
    linarith
  have h43 : Λ * |t| ^ 4 ≤ Λ * |t| ^ 3 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hu0 ht1 (by norm_num)) hΛ
  have hz11 : 8 * Λ * M * |t| ^ 3 + 2 * M * |t| + Λ * M * |t| ^ 4 ≤ 11 * M := by
    nlinarith [mul_le_mul_of_nonneg_left ht3 hM, mul_le_mul_of_nonneg_left ht1 hM,
      mul_le_mul_of_nonneg_left h43 hM]
  have hexp : ‖cexp (Zs Ψ Λ (Λ * a) v t) - 1 - Zs Ψ Λ (Λ * a) v t‖ ≤
      (8 * Λ * M * |t| ^ 3 + 2 * M * |t| + Λ * M * |t| ^ 4) ^ 2 * Real.exp (11 * M) := by
    have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (Zs Ψ Λ (Λ * a) v t) 2
    have e : ∑ m ∈ Finset.range 2, Zs Ψ Λ (Λ * a) v t ^ m / (m.factorial : ℂ) =
        1 + Zs Ψ Λ (Λ * a) v t := by
      simp [Finset.sum_range_succ]
    rw [e, ← sub_sub] at h
    refine h.trans ?_
    gcongr
    exact hZ.trans hz11
  have hsq : (8 * Λ * M * |t| ^ 3 + 2 * M * |t| + Λ * M * |t| ^ 4) ^ 2 ≤
      3 * (64 * Λ ^ 2 * M ^ 2 * t ^ 6 + 4 * M ^ 2 * t ^ 2 + Λ ^ 2 * M ^ 2 * t ^ 8) := by
    have h6 : t ^ 6 = |t| ^ 6 := (Even.pow_abs ⟨3, rfl⟩ t).symm
    have h8 : t ^ 8 = |t| ^ 8 := (Even.pow_abs ⟨4, rfl⟩ t).symm
    have h2 : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
    rw [h6, h8, h2]
    nlinarith [sq_nonneg (8 * Λ * M * |t| ^ 3 - 2 * M * |t|),
      sq_nonneg (2 * M * |t| - Λ * M * |t| ^ 4), sq_nonneg (8 * Λ * M * |t| ^ 3 - Λ * M * |t| ^ 4)]
  have hE : Es Ψ Λ (Λ * a) b v t = (cexp (Zs Ψ Λ (Λ * a) v t) - 1 - Zs Ψ Λ (Λ * a) v t) +
      (Zs Ψ Λ (Λ * a) v t - Ws Λ b v t) := by
    rw [Es]
    ring
  rw [hE]
  have hm := mul_le_mul_of_nonneg_right hsq (Real.exp_pos (11 * M)).le
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ _ := add_le_add hexp hD
    _ ≤ _ := by nlinarith

theorem integrable_Bd {Λ M c : ℝ} (hc : 0 < c) : Integrable (fun t => Bd Λ M c t) := by
  unfold Bd
  exact ((((integrable_mom hc 2).const_mul _).add ((integrable_mom hc 3).const_mul _)).add
    ((integrable_mom hc 1).const_mul _)).add ((integrable_mom hc 4).const_mul _)

theorem integral_Bd {Λ M c : ℝ} (hc : 0 < c) :
    ∫ t, Bd Λ M c t = Λ * M * (mom 2 / (c ^ 2 * √c)) +
      192 * Real.exp (11 * M) * Λ ^ 2 * M ^ 2 * (mom 3 / (c ^ 3 * √c)) +
      12 * Real.exp (11 * M) * M ^ 2 * (mom 1 / (c ^ 1 * √c)) +
      3 * Real.exp (11 * M) * Λ ^ 2 * M ^ 2 * (mom 4 / (c ^ 4 * √c)) := by
  have j1 := (integrable_mom hc 2).const_mul (Λ * M)
  have j2 := (integrable_mom hc 3).const_mul (192 * Real.exp (11 * M) * Λ ^ 2 * M ^ 2)
  have j3 := (integrable_mom hc 1).const_mul (12 * Real.exp (11 * M) * M ^ 2)
  have j4 := (integrable_mom hc 4).const_mul (3 * Real.exp (11 * M) * Λ ^ 2 * M ^ 2)
  unfold Bd
  rw [integral_add ?_ j4, integral_add ?_ j3, integral_add j1 j2,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_mom hc, integral_mom hc, integral_mom hc, integral_mom hc]
  · exact j1.add j2
  · exact (j1.add j2).add j3

theorem Bd_nonneg {Λ M c : ℝ} (hΛ : 0 ≤ Λ) (hM : 0 ≤ M) (t : ℝ) : 0 ≤ Bd Λ M c t := by
  unfold Bd
  simp only [pow_mul]
  positivity

theorem rpow_neg_three_halves {Λ : ℝ} (hΛ : 0 < Λ) : Λ ^ (-(3 / 2 : ℝ)) = (Λ * √Λ)⁻¹ := by
  rw [Real.rpow_neg hΛ.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hΛ,
    Real.rpow_one, Real.sqrt_eq_rpow]

theorem T_pow {Λ : ℝ} (hΛ : 0 < Λ) : (Λ ^ (-(2 / 5 : ℝ))) ^ 5 * Λ ^ 2 = 1 := by
  rw [← Real.rpow_natCast (Λ ^ (-(2 / 5 : ℝ))) 5, ← Real.rpow_mul hΛ.le,
    show -(2 / 5 : ℝ) * ((5 : ℕ) : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hΛ.le,
    Real.rpow_natCast, inv_mul_cancel₀ (by positivity)]

theorem T_facts {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    0 < Λ ^ (-(2 / 5 : ℝ)) ∧ Λ ^ (-(2 / 5 : ℝ)) ≤ 1 ∧ Λ * (Λ ^ (-(2 / 5 : ℝ))) ^ 3 ≤ 1 ∧
      (Λ ^ (-(2 / 5 : ℝ))) ^ 10 * Λ ^ 4 = 1 := by
  have hΛ0 : 0 < Λ := by linarith
  have h5 := T_pow hΛ0
  generalize Λ ^ (-(2 / 5 : ℝ)) = T at h5 ⊢
  have hT0 : 0 < T := by
    rcases lt_trichotomy T 0 with h | h | h
    · nlinarith [pow_pos (neg_pos.2 h) 5, pow_pos hΛ0 2]
    · subst h; norm_num at h5
    · exact h
  refine ⟨hT0, ?_, ?_, ?_⟩
  · by_contra h
    replace h := not_le.1 h
    have h1 : 1 < T ^ 5 := one_lt_pow₀ h (by norm_num)
    have h2 : 1 ≤ Λ ^ 2 := one_le_pow₀ hΛ
    nlinarith
  · have h3 : (Λ * T ^ 3) ^ 5 * Λ = 1 := by
      calc (Λ * T ^ 3) ^ 5 * Λ = (T ^ 5 * Λ ^ 2) ^ 3 := by ring
        _ = 1 := by rw [h5]; norm_num
    have h4 : (Λ * T ^ 3) ^ 5 ≤ 1 := by
      nlinarith [pow_nonneg (mul_nonneg hΛ0.le (pow_nonneg hT0.le 3)) 5]
    exact (pow_le_one_iff_of_nonneg (by positivity) (by norm_num)).1 h4
  · calc T ^ 10 * Λ ^ 4 = (T ^ 5 * Λ ^ 2) ^ 2 := by ring
      _ = 1 := by rw [h5]; norm_num

end Selberg.GapTwo.Gauss

namespace Selberg.GapTwo

open Selberg.GapTwo.Gauss

theorem gauss_approx {a₀ M : ℝ} (ha₀ : 0 < a₀) :
    ∃ C : ℝ, ∀ (Ψ : ℝ → ℂ) (a : ℝ) (b v : ℂ) (Λ : ℝ), a₀ ≤ a → ‖b‖ ≤ M → ‖v‖ ≤ M → 1 ≤ Λ →
      Continuous Ψ →
      (∀ t : ℝ, |t| ≤ 1 →
        ‖Ψ t - (-(a : ℂ) * ((1 - I) * t) ^ 2 / 2 + b * ((1 - I) * t) ^ 3)‖ ≤ M * t ^ 4) →
      ‖(∫ t in (-Λ ^ (-(2/5 : ℝ)))..(Λ ^ (-(2/5 : ℝ))),
          cexp (I * Λ * Ψ t + v * ((1 - I) * t))) - (Real.sqrt (π / (Λ * a)) : ℂ)‖ ≤
        C * Λ ^ (-(3/2 : ℝ)) := by
  refine ⟨mom 5 / (a₀ ^ 5 * √a₀) + M * (mom 2 / (a₀ ^ 2 * √a₀)) +
    192 * Real.exp (11 * M) * M ^ 2 * (mom 3 / (a₀ ^ 3 * √a₀)) +
    12 * Real.exp (11 * M) * M ^ 2 * (mom 1 / (a₀ ^ 1 * √a₀)) +
    3 * Real.exp (11 * M) * M ^ 2 * (mom 4 / (a₀ ^ 4 * √a₀)), ?_⟩
  intro Ψ a b v Λ ha hb hv hΛ hΨ hR
  have hM : 0 ≤ M := (norm_nonneg b).trans hb
  have hΛ0 : 0 < Λ := by linarith
  have ha0 : 0 < a := by linarith
  have hc0 : 0 < Λ * a := by positivity
  have hca : Λ * a₀ ≤ Λ * a := mul_le_mul_of_nonneg_left ha hΛ0.le
  have hfacts := T_facts hΛ
  rw [rpow_neg_three_halves hΛ0]
  generalize Λ ^ (-(2 / 5 : ℝ)) = T at hfacts ⊢
  obtain ⟨hT0, hT1, hT3, hT10⟩ := hfacts
  generalize hc : Λ * a = c at hca hc0 ⊢
  have hTT : -T ≤ T := by linarith
  have cG : Continuous fun t : ℝ => (Real.exp (-c * t ^ 2) : ℂ) := by fun_prop
  have cGW : Continuous fun t : ℝ => (Real.exp (-c * t ^ 2) : ℂ) * Ws Λ b v t := by
    unfold Ws; fun_prop
  have cGE : Continuous fun t : ℝ => (Real.exp (-c * t ^ 2) : ℂ) * Es Ψ Λ c b v t := by
    unfold Es Zs Ws; fun_prop
  have i1 : IntervalIntegrable (fun t : ℝ => (Real.exp (-c * t ^ 2) : ℂ)) volume (-T) T :=
    cG.intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun t : ℝ => (Real.exp (-c * t ^ 2) : ℂ) * Ws Λ b v t)
      volume (-T) T := cGW.intervalIntegrable _ _
  have i3 : IntervalIntegrable (fun t : ℝ => (Real.exp (-c * t ^ 2) : ℂ) * Es Ψ Λ c b v t)
      volume (-T) T := cGE.intervalIntegrable _ _
  have hsplit : (∫ t in (-T)..T, cexp (I * Λ * Ψ t + v * ((1 - I) * t))) =
      ((∫ t in (-T)..T, Real.exp (-c * t ^ 2) : ℝ) : ℂ) +
        ∫ t in (-T)..T, (Real.exp (-c * t ^ 2) : ℂ) * Es Ψ Λ c b v t := by
    simp_rw [split_exp Ψ Λ c b v]
    rw [intervalIntegral.integral_add (i1.add i2) i3, intervalIntegral.integral_add i1 i2,
      integral_GW, add_zero, intervalIntegral.integral_ofReal]
  have hG : Integrable (fun t : ℝ => Real.exp (-c * t ^ 2)) := integrable_exp_neg_mul_sq hc0
  have hcompl : (∫ t in (-T)..T, Real.exp (-c * t ^ 2)) =
      √(π / c) - ∫ t in (Set.Ioc (-T) T)ᶜ, Real.exp (-c * t ^ 2) := by
    rw [intervalIntegral.integral_of_le hTT, ← integral_gaussian c,
      ← integral_add_compl (measurableSet_Ioc (a := -T) (b := T)) hG]
    ring
  have htail : ∫ t in (Set.Ioc (-T) T)ᶜ, Real.exp (-c * t ^ 2) ≤
      Λ ^ 4 * (mom 5 / (c ^ 5 * √c)) := by
    rw [← integral_mom hc0 5, ← integral_const_mul]
    refine (setIntegral_mono_on hG.integrableOn ((integrable_mom hc0 5).const_mul _).integrableOn
      measurableSet_Ioc.compl ?_).trans (setIntegral_le_integral
        ((integrable_mom hc0 5).const_mul _) (Filter.Eventually.of_forall fun t => ?_))
    · intro t ht
      have hTt : T ≤ |t| := by
        simp only [Set.mem_compl_iff, Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
        rcases ht with h | h
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      have h10 : T ^ 10 ≤ t ^ (2 * 5) := by
        rw [show t ^ (2 * 5) = |t| ^ 10 from (Even.pow_abs ⟨5, rfl⟩ t).symm]
        exact pow_le_pow_left₀ hT0.le hTt 10
      have hGp : 0 < Real.exp (-c * t ^ 2) := Real.exp_pos _
      calc Real.exp (-c * t ^ 2) = (T ^ 10 * Λ ^ 4) * Real.exp (-c * t ^ 2) := by
            rw [hT10, one_mul]
        _ ≤ (t ^ (2 * 5) * Λ ^ 4) * Real.exp (-c * t ^ 2) := by gcongr
        _ = Λ ^ 4 * (t ^ (2 * 5) * Real.exp (-c * t ^ 2)) := by ring
    · have h1 : 0 ≤ t ^ (2 * 5) := by rw [pow_mul]; positivity
      exact mul_nonneg (by positivity) (mul_nonneg h1 (Real.exp_pos _).le)
  have hB : ∀ t ∈ Set.Icc (-T) T,
      ‖(Real.exp (-c * t ^ 2) : ℂ) * Es Ψ Λ c b v t‖ ≤ Bd Λ M c t := by
    intro t ht
    have hat : |t| ≤ T := abs_le.2 ⟨ht.1, ht.2⟩
    have ht1 : |t| ≤ 1 := hat.trans hT1
    have ht3 : Λ * |t| ^ 3 ≤ 1 :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg t) hat 3) hΛ0.le).trans hT3
    have h := norm_E_le hc.symm hΛ0.le hM hb hv ht1 ht3 (hR t ht1)
    have hGp : 0 ≤ Real.exp (-c * t ^ 2) := (Real.exp_pos _).le
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hGp]
    refine (mul_le_mul_of_nonneg_left h hGp).trans (le_of_eq ?_)
    unfold Bd
    ring
  have hEI : ‖∫ t in (-T)..T, (Real.exp (-c * t ^ 2) : ℂ) * Es Ψ Λ c b v t‖ ≤
      ∫ t, Bd Λ M c t := by
    calc _ ≤ ∫ t in (-T)..T, ‖(Real.exp (-c * t ^ 2) : ℂ) * Es Ψ Λ c b v t‖ :=
          intervalIntegral.norm_integral_le_integral_norm hTT
      _ ≤ ∫ t in (-T)..T, Bd Λ M c t :=
          intervalIntegral.integral_mono_on hTT (cGE.norm.intervalIntegrable _ _)
            (integrable_Bd hc0).intervalIntegrable hB
      _ ≤ ∫ t, Bd Λ M c t := by
          rw [intervalIntegral.integral_of_le hTT]
          exact setIntegral_le_integral (integrable_Bd hc0)
            (Filter.Eventually.of_forall fun t => Bd_nonneg hΛ0.le hM t)
  rw [integral_Bd hc0] at hEI
  have hnonneg : 0 ≤ ∫ t in (Set.Ioc (-T) T)ᶜ, Real.exp (-c * t ^ 2) :=
    setIntegral_nonneg measurableSet_Ioc.compl fun t _ => (Real.exp_pos _).le
  rw [hsplit, hcompl]
  have p5 := pow_div_le (j := 4) (n := 5) hΛ ha₀ hca (mom_nonneg 5) (by norm_num)
  have p2 := mul_le_mul_of_nonneg_left
    (pow_div_le (j := 1) (n := 2) hΛ ha₀ hca (mom_nonneg 2) (by norm_num)) hM
  have p3 := mul_le_mul_of_nonneg_left
    (pow_div_le (j := 2) (n := 3) hΛ ha₀ hca (mom_nonneg 3) (by norm_num))
    (by positivity : 0 ≤ 192 * Real.exp (11 * M) * M ^ 2)
  have p1 := mul_le_mul_of_nonneg_left
    (pow_div_le (j := 0) (n := 1) hΛ ha₀ hca (mom_nonneg 1) (by norm_num))
    (by positivity : 0 ≤ 12 * Real.exp (11 * M) * M ^ 2)
  have p4 := mul_le_mul_of_nonneg_left
    (pow_div_le (j := 2) (n := 4) hΛ ha₀ hca (mom_nonneg 4) (by norm_num))
    (by positivity : 0 ≤ 3 * Real.exp (11 * M) * M ^ 2)
  calc _ = ‖(∫ t in (-T)..T, (Real.exp (-c * t ^ 2) : ℂ) * Es Ψ Λ c b v t) -
        ((∫ t in (Set.Ioc (-T) T)ᶜ, Real.exp (-c * t ^ 2) : ℝ) : ℂ)‖ := by
        congr 1
        push_cast
        ring
    _ ≤ _ := norm_sub_le _ _
    _ = ‖∫ t in (-T)..T, (Real.exp (-c * t ^ 2) : ℂ) * Es Ψ Λ c b v t‖ +
        ∫ t in (Set.Ioc (-T) T)ᶜ, Real.exp (-c * t ^ 2) := by
        rw [Complex.norm_real, Real.norm_of_nonneg hnonneg]
    _ ≤ _ := add_le_add hEI htail
    _ = Λ ^ 4 * (mom 5 / (c ^ 5 * √c)) + M * (Λ ^ 1 * (mom 2 / (c ^ 2 * √c))) +
        192 * Real.exp (11 * M) * M ^ 2 * (Λ ^ 2 * (mom 3 / (c ^ 3 * √c))) +
        12 * Real.exp (11 * M) * M ^ 2 * (Λ ^ 0 * (mom 1 / (c ^ 1 * √c))) +
        3 * Real.exp (11 * M) * M ^ 2 * (Λ ^ 2 * (mom 4 / (c ^ 4 * √c))) := by ring
    _ ≤ _ := add_le_add (add_le_add (add_le_add (add_le_add p5 p2) p3) p1) p4
    _ = _ := by ring

end Selberg.GapTwo
