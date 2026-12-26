module

public import B0070.Normal.Increments
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

namespace B0129

open Real Set
open B0070

theorem abs_mul_phi_le_one (t : ℝ) : |t| * phi t ≤ 1 := by
  have h1 : |t| ≤ exp (t ^ 2 / 2) := by
    have := add_one_le_exp (t ^ 2 / 2)
    nlinarith [sq_abs t, sq_nonneg (|t| - 1)]
  have h4 : exp ((0 ^ 2 - t ^ 2) / 2) * exp (t ^ 2 / 2) = 1 := by
    rw [← exp_add, show (0 ^ 2 - t ^ 2) / 2 + t ^ 2 / 2 = 0 by ring, exp_zero]
  have h5 : 0 < exp ((0 ^ 2 - t ^ 2) / 2) := exp_pos _
  have h6 : |t| * exp ((0 ^ 2 - t ^ 2) / 2) ≤ 1 :=
    calc |t| * exp ((0 ^ 2 - t ^ 2) / 2) ≤ exp (t ^ 2 / 2) * exp ((0 ^ 2 - t ^ 2) / 2) :=
          mul_le_mul_of_nonneg_right h1 h5.le
      _ = 1 := by rw [mul_comm, h4]
  have h0 := phi_zero_le_half
  have hp0 := phi_pos 0
  calc |t| * phi t = phi 0 * (|t| * exp ((0 ^ 2 - t ^ 2) / 2)) := by
        rw [phi_eq_mul_exp 0 t]
        ring
    _ ≤ phi 0 * 1 := mul_le_mul_of_nonneg_left h6 hp0.le
    _ ≤ 1 := by linarith

theorem phi_le_one (t : ℝ) : phi t ≤ 1 := by
  linarith [phi_le t, phi_zero_le_half]

theorem abs_sub_sub_mul_le {g g' g'' : ℝ → ℝ} {L : ℝ}
    (hg : ∀ t, HasDerivAt g (g' t) t) (hg' : ∀ t, HasDerivAt g' (g'' t) t)
    (hL : ∀ t, |g'' t| ≤ L) (b h : ℝ) :
    |g (b + h) - g b - g' b * h| ≤ L * h ^ 2 := by
  have hL0 : 0 ≤ L := (abs_nonneg _).trans (hL 0)
  have hlip : ∀ t, |g' t - g' b| ≤ L * |t - b| := by
    intro t
    have := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := g') (f' := g'') (fun x _ ↦ (hg' x).hasDerivWithinAt)
      (fun x _ ↦ by rw [Real.norm_eq_abs]; exact hL x) (mem_univ b) (mem_univ t)
    simpa only [Real.norm_eq_abs] using this
  have hF : ∀ t, HasDerivAt (fun t ↦ g t - g b - g' b * (t - b)) (g' t - g' b) t := by
    intro t
    have h1 := ((hg t).sub_const (g b)).sub (((hasDerivAt_id' t).sub_const b).const_mul (g' b))
    convert h1 using 1
    ring
  have := (convex_uIcc b (b + h)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t ↦ g t - g b - g' b * (t - b)) (f' := fun t ↦ g' t - g' b) (C := L * |h|)
    (fun x _ ↦ (hF x).hasDerivWithinAt)
    (fun x hx ↦ by
      rw [Real.norm_eq_abs]
      refine (hlip x).trans (mul_le_mul_of_nonneg_left ?_ hL0)
      have := abs_sub_left_of_mem_uIcc hx
      simpa using this)
    left_mem_uIcc right_mem_uIcc
  simp only [Real.norm_eq_abs, sub_self, mul_zero, sub_zero, add_sub_cancel_left] at this
  calc |g (b + h) - g b - g' b * h| ≤ L * |h| * |h| := this
    _ = L * h ^ 2 := by rw [mul_assoc, abs_mul_abs_self, sq]

theorem abs_normalCdf_sub_sub_le (b h : ℝ) :
    |normalCdf (b + h) - normalCdf b - phi b * h| ≤ h ^ 2 := by
  have := abs_sub_sub_mul_le (g := normalCdf) (g' := phi) (g'' := fun t ↦ -(t * phi t))
    (L := 1) hasDerivAt_normalCdf hasDerivAt_phi (fun t ↦ by
      rw [abs_neg, abs_mul, abs_of_pos (phi_pos t)]
      exact abs_mul_phi_le_one t) b h
  linarith

theorem abs_phi_sub_le (x y : ℝ) : |phi x - phi y| ≤ |x - y| := by
  have := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := phi) (f' := fun t ↦ -(t * phi t)) (C := 1)
    (fun t _ ↦ (hasDerivAt_phi t).hasDerivWithinAt)
    (fun t _ ↦ by
      rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos (phi_pos t)]
      exact abs_mul_phi_le_one t) (mem_univ y) (mem_univ x)
  simpa only [Real.norm_eq_abs, one_mul] using this

theorem phi_mul_sub_le_normalCdf_sub {R x y : ℝ} (hxy : x ≤ y) (hx : -R ≤ x) (hy : y ≤ R) :
    phi R * (y - x) ≤ normalCdf y - normalCdf x := by
  refine (convex_Icc (-R) R).mul_sub_le_image_sub_of_le_deriv
    continuous_normalCdf.continuousOn
    (fun t _ ↦ (hasDerivAt_normalCdf t).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ ?_) x ⟨hx, hxy.trans hy⟩ y ⟨hx.trans hxy, hy⟩ hxy
  rw [interior_Icc] at ht
  rw [(hasDerivAt_normalCdf t).deriv]
  refine phi_le_phi_of_abs_le ?_
  rw [abs_le]
  constructor <;> cases abs_cases R <;> linarith [ht.1, ht.2]

theorem hasDerivAt_normalCdf_sub_div (a s c : ℝ) :
    HasDerivAt (fun c ↦ normalCdf ((a - c) / s)) (-(phi ((a - c) / s) / s)) c := by
  have hw : HasDerivAt (fun c ↦ (a - c) / s) ((0 - 1) / s) c :=
    ((hasDerivAt_const c a).sub (hasDerivAt_id c)).div_const s
  refine ((hasDerivAt_normalCdf ((a - c) / s)).comp c hw).congr_deriv ?_
  ring

theorem hasDerivAt_phi_sub_div (a s c : ℝ) :
    HasDerivAt (fun c ↦ -(phi ((a - c) / s) / s))
      (-((a - c) / s * phi ((a - c) / s) / s ^ 2)) c := by
  have hw : HasDerivAt (fun c ↦ (a - c) / s) ((0 - 1) / s) c :=
    ((hasDerivAt_const c a).sub (hasDerivAt_id c)).div_const s
  refine (((hasDerivAt_phi ((a - c) / s)).comp c hw).div_const s).neg.congr_deriv ?_
  ring

theorem abs_normalCdf_sub_div_sub_le (a : ℝ) {s : ℝ} (hs : 0 < s) (b h : ℝ) :
    |normalCdf ((a - (b + h)) / s) - normalCdf ((a - b) / s) +
        phi ((a - b) / s) / s * h| ≤ h ^ 2 / s ^ 2 := by
  have := abs_sub_sub_mul_le (g := fun c ↦ normalCdf ((a - c) / s))
    (g' := fun c ↦ -(phi ((a - c) / s) / s))
    (g'' := fun c ↦ -((a - c) / s * phi ((a - c) / s) / s ^ 2)) (L := 1 / s ^ 2)
    (hasDerivAt_normalCdf_sub_div a s) (hasDerivAt_phi_sub_div a s) (fun c ↦ by
      rw [abs_neg, abs_div, abs_mul, abs_of_pos (phi_pos _), abs_of_pos (pow_pos hs 2)]
      exact div_le_div_of_nonneg_right (abs_mul_phi_le_one _) (pow_pos hs 2).le) b h
  have e : normalCdf ((a - (b + h)) / s) - normalCdf ((a - b) / s) +
      phi ((a - b) / s) / s * h =
      normalCdf ((a - (b + h)) / s) - normalCdf ((a - b) / s) -
        -(phi ((a - b) / s) / s) * h := by ring
  rw [e]
  calc _ ≤ 1 / s ^ 2 * h ^ 2 := this
    _ = h ^ 2 / s ^ 2 := by ring

theorem one_sub_normalCdf_le_phi_div {x : ℝ} (hx : 0 < x) : 1 - normalCdf x ≤ phi x / x := by
  rw [← integral_Ioi_phi]
  have hi : MeasureTheory.Integrable (fun s : ℝ ↦ s * phi s) := by
    simpa using integrable_pow_mul_phi 1
  have h : ∫ s in Ioi x, phi s ≤ ∫ s in Ioi x, x⁻¹ * (s * phi s) := by
    refine MeasureTheory.setIntegral_mono_on integrable_phi.integrableOn
      (hi.const_mul x⁻¹).integrableOn measurableSet_Ioi fun s hs ↦ ?_
    rw [← mul_assoc]
    refine le_mul_of_one_le_left (phi_nonneg s) ?_
    rw [inv_mul_eq_div, one_le_div hx]
    exact (mem_Ioi.1 hs).le
  rw [MeasureTheory.integral_const_mul, integral_Ioi_mul_phi] at h
  rwa [div_eq_inv_mul]

end B0129
