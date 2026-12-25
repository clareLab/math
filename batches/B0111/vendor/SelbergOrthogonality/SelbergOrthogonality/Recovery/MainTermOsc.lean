module

public import SelbergOrthogonality.Recovery.MainTermStepC
public import SelbergOrthogonality.Recovery.MainTermGammaInt
public import SelbergOrthogonality.Recovery.MainTermLogGauss

@[expose] public section

noncomputable section

open MeasureTheory Real Set Filter Topology
open scoped ComplexConjugate

namespace Selberg

def oscF (h τ c β : ℝ) (x : ℝ) : ℝ := x ^ (-τ) * Real.cos (h * c * x ^ h⁻¹ - β)

def oscFE (h τ c β ε : ℝ) (x : ℝ) : ℝ := oscF h τ c β x * Real.exp (-(ε * x ^ h⁻¹))

def oscMellE (h τ c β ε : ℝ) (z : ℂ) : ℂ :=
  h / 2 * Complex.Gamma (h * (z - τ)) *
    (Complex.exp (-(β * Complex.I)) * (1 / ((ε : ℂ) - h * c * Complex.I)) ^ ((h : ℂ) * (z - τ)) +
      Complex.exp (β * Complex.I) * (1 / ((ε : ℂ) + h * c * Complex.I)) ^ ((h : ℂ) * (z - τ)))

theorem oscMellE_zero {h τ c β : ℝ} (hh : 0 < h) (hc : 0 < c) (z : ℂ) :
    oscMellE h τ c β 0 z = oscMell h τ c β z := by
  have hr : 0 < (h * c)⁻¹ := by positivity
  set w : ℂ := (h : ℂ) * (z - τ) with hw
  have e1 : 1 / ((0 : ℝ) - h * c * Complex.I : ℂ) = Complex.I * (((h * c)⁻¹ : ℝ) : ℂ) := by
    have hh0 : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
    have hc0 : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    push_cast
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring
  have e2 : 1 / ((0 : ℝ) + h * c * Complex.I : ℂ) = -Complex.I * (((h * c)⁻¹ : ℝ) : ℂ) := by
    have hh0 : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
    have hc0 : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    push_cast
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring
  have l1 : Complex.log (Complex.I * (((h * c)⁻¹ : ℝ) : ℂ)) =
      -(Real.log (h * c) : ℂ) + π / 2 * Complex.I := by
    rw [Complex.log_mul_ofReal _ hr _ Complex.I_ne_zero, Complex.log_I, Real.log_inv]
    push_cast; ring
  have l2 : Complex.log (-Complex.I * (((h * c)⁻¹ : ℝ) : ℂ)) =
      -(Real.log (h * c) : ℂ) - π / 2 * Complex.I := by
    rw [Complex.log_mul_ofReal _ hr _ (neg_ne_zero.mpr Complex.I_ne_zero), Complex.log_neg_I,
      Real.log_inv]
    push_cast; ring
  unfold oscMellE oscMell
  rw [← hw, e1, e2, Complex.cpow_def_of_ne_zero (mul_ne_zero Complex.I_ne_zero
    (by exact_mod_cast hr.ne')), Complex.cpow_def_of_ne_zero (mul_ne_zero
    (neg_ne_zero.mpr Complex.I_ne_zero) (by exact_mod_cast hr.ne')), l1, l2]
  have hcos := Complex.two_cos (π * w / 2 - β)
  have k1 : Complex.exp (-(β * Complex.I)) *
      Complex.exp ((-(Real.log (h * c) : ℂ) + π / 2 * Complex.I) * w) =
      Complex.exp (-w * Real.log (h * c)) * Complex.exp ((π * w / 2 - β) * Complex.I) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
  have k2 : Complex.exp (β * Complex.I) *
      Complex.exp ((-(Real.log (h * c) : ℂ) - π / 2 * Complex.I) * w) =
      Complex.exp (-w * Real.log (h * c)) * Complex.exp (-(π * w / 2 - β) * Complex.I) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
  rw [k1, k2]
  linear_combination -(h : ℂ) / 2 * Complex.Gamma w * Complex.exp (-w * Real.log (h * c)) * hcos

theorem oscFE_eq {h τ c β ε x : ℝ} (hh : 0 < h) (hx : 0 < x) :
    (oscFE h τ c β ε x : ℂ) = ((x ^ h⁻¹ : ℝ) : ℂ) ^ (-((h : ℂ) * τ)) •
      (Complex.cos (h * c * (x ^ h⁻¹ : ℝ) - β) * Complex.exp (-(ε * (x ^ h⁻¹ : ℝ)))) := by
  have hy : 0 ≤ x ^ h⁻¹ := (Real.rpow_pos_of_pos hx _).le
  rw [smul_eq_mul, show -((h : ℂ) * τ) = ((-(h * τ) : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow hy, ← Real.rpow_mul hx.le,
    show h⁻¹ * -(h * τ) = -τ by field_simp]
  unfold oscFE oscF
  push_cast
  ring

theorem cos_exp_kernel (h c β ε : ℝ) (w : ℂ) (u : ℝ) :
    (u : ℂ) ^ (w - 1) • (Complex.cos (h * c * u - β) * Complex.exp (-(ε * u))) =
      1 / 2 * Complex.exp (-(β * Complex.I)) *
          ((u : ℂ) ^ (w - 1) * Complex.exp (-(((ε : ℂ) - h * c * Complex.I) * u))) +
        1 / 2 * Complex.exp (β * Complex.I) *
          ((u : ℂ) ^ (w - 1) * Complex.exp (-(((ε : ℂ) + h * c * Complex.I) * u))) := by
  have hcos := Complex.two_cos ((h : ℂ) * c * u - β)
  have k1 : Complex.exp (((h : ℂ) * c * u - β) * Complex.I) * Complex.exp (-(ε * u)) =
      Complex.exp (-(β * Complex.I)) * Complex.exp (-(((ε : ℂ) - h * c * Complex.I) * u)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
  have k2 : Complex.exp (-((h : ℂ) * c * u - β) * Complex.I) * Complex.exp (-(ε * u)) =
      Complex.exp (β * Complex.I) * Complex.exp (-(((ε : ℂ) + h * c * Complex.I) * u)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
  rw [smul_eq_mul]
  linear_combination (u : ℂ) ^ (w - 1) * Complex.exp (-(ε * u)) / 2 * hcos +
    (u : ℂ) ^ (w - 1) / 2 * k1 + (u : ℂ) ^ (w - 1) / 2 * k2

theorem mellin_oscFE {h τ c β ε : ℝ} (hh : 0 < h) (hε : 0 < ε) {z : ℂ} (hz : τ < z.re) :
    mellin (fun x => (oscFE h τ c β ε x : ℂ)) z = oscMellE h τ c β ε z := by
  set φ : ℝ → ℂ := fun u => Complex.cos (h * c * u - β) * Complex.exp (-(ε * u)) with hφ
  set Φ : ℝ → ℂ := fun u => (u : ℂ) ^ (-((h : ℂ) * τ)) • φ u with hΦ
  set w : ℂ := (h : ℂ) * (z - τ) with hw
  have hwre : 0 < w.re := by simp [hw, Complex.mul_re]; nlinarith
  have h1 : mellin (fun x => (oscFE h τ c β ε x : ℂ)) z = mellin (fun x => Φ (x ^ h⁻¹)) z := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    simp only [hΦ, hφ]
    rw [oscFE_eq hh hx]
  have h2 : mellin (fun x => Φ (x ^ h⁻¹)) z = (h : ℂ) * mellin φ w := by
    rw [mellin_comp_rpow, abs_inv, abs_of_pos hh, inv_inv, hΦ, mellin_cpow_smul,
      Complex.real_smul]
    congr 2
    rw [hw]
    have : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
    push_cast
    field_simp
    ring
  have hr1 : 0 < ((ε : ℂ) - h * c * Complex.I).re := by simpa using hε
  have hr2 : 0 < ((ε : ℂ) + h * c * Complex.I).re := by simpa using hε
  have h3 : mellin φ w = 1 / 2 * Complex.exp (-(β * Complex.I)) *
        ((1 / ((ε : ℂ) - h * c * Complex.I)) ^ w * Complex.Gamma w) +
      1 / 2 * Complex.exp (β * Complex.I) *
        ((1 / ((ε : ℂ) + h * c * Complex.I)) ^ w * Complex.Gamma w) := by
    unfold mellin
    simp only [hφ, cos_exp_kernel]
    rw [integral_add ((integrableOn_cgamma_kernel hwre hr1).const_mul _)
      ((integrableOn_cgamma_kernel hwre hr2).const_mul _), integral_const_mul, integral_const_mul,
      integral_cgamma_kernel hwre hr1, integral_cgamma_kernel hwre hr2]
  rw [h1, h2, h3, oscMellE, ← hw]
  ring

theorem oscFE_abs_le {h τ c β ε x : ℝ} (hx : 0 < x) :
    |oscFE h τ c β ε x| ≤ x ^ (-τ) * Real.exp (-(ε * x ^ h⁻¹)) := by
  unfold oscFE oscF
  rw [abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx _), abs_of_pos (Real.exp_pos _)]
  have := Real.abs_cos_le_one (h * c * x ^ h⁻¹ - β)
  have h1 : 0 < x ^ (-τ) := Real.rpow_pos_of_pos hx _
  have h2 := Real.exp_pos (-(ε * x ^ h⁻¹))
  calc x ^ (-τ) * |Real.cos (h * c * x ^ h⁻¹ - β)| * Real.exp (-(ε * x ^ h⁻¹))
      ≤ x ^ (-τ) * 1 * Real.exp (-(ε * x ^ h⁻¹)) := by gcongr
    _ = _ := by ring

theorem oscFE_abs_le' {h τ c β ε x : ℝ} (hx : 0 < x) (hε : 0 ≤ ε) :
    |oscFE h τ c β ε x| ≤ x ^ (-τ) := by
  refine (oscFE_abs_le hx).trans ?_
  have h1 : 0 < x ^ (-τ) := Real.rpow_pos_of_pos hx _
  have h2 : Real.exp (-(ε * x ^ h⁻¹)) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_nonpos]; exact mul_nonneg hε (Real.rpow_pos_of_pos hx _).le
  nlinarith

theorem oscFE_continuousAt {h τ c β ε x : ℝ} (hx : 0 < x) :
    ContinuousAt (oscFE h τ c β ε) x := by
  have hx0 : x ≠ 0 := ne_of_gt hx
  have hr1 : ContinuousAt (fun x : ℝ => x ^ (-τ)) x := Real.continuousAt_rpow_const _ _ (Or.inl hx0)
  have hr2 : ContinuousAt (fun x : ℝ => x ^ h⁻¹) x := Real.continuousAt_rpow_const _ _ (Or.inl hx0)
  unfold oscFE oscF
  exact (hr1.mul (Real.continuous_cos.continuousAt.comp ((continuousAt_const.mul hr2).sub
    continuousAt_const))).mul (Real.continuous_exp.continuousAt.comp (continuousAt_const.mul hr2).neg)

theorem oscFE_mellinConvergent {h τ c β ε σ : ℝ} (hh : 0 < h) (hε : 0 < ε) (hσ : τ < σ) :
    MellinConvergent (fun x => (oscFE h τ c β ε x : ℂ)) (σ : ℂ) := by
  have hint := integrableOn_rpow_mul_exp_neg_mul_rpow (s := σ - 1 - τ) (p := h⁻¹) (b := ε)
    (by linarith) (by positivity) hε
  refine Integrable.mono' hint ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable (fun x hx => ?_) measurableSet_Ioi
    refine ContinuousAt.continuousWithinAt ?_
    exact (Complex.continuousAt_ofReal_cpow_const x _ (Or.inr (ne_of_gt hx))).smul
      (Complex.continuous_ofReal.continuousAt.comp (oscFE_continuousAt hx))
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx => ?_)
    have hx' : (0 : ℝ) < x := hx
    rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hx', Complex.norm_real, Real.norm_eq_abs]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.one_re]
    calc x ^ (σ - 1) * |oscFE h τ c β ε x|
        ≤ x ^ (σ - 1) * (x ^ (-τ) * Real.exp (-(ε * x ^ h⁻¹))) := by
          gcongr; exact oscFE_abs_le hx'
      _ = x ^ (σ - 1 - τ) * Real.exp (-ε * x ^ h⁻¹) := by
          rw [← mul_assoc, ← Real.rpow_add hx', neg_mul]; ring_nf

theorem lgauss_continuousAt (a l : ℝ) {x : ℝ} (hx : 0 < x) :
    ContinuousAt (fun x => (lgauss a l x : ℂ)) x := by
  have hlog : ContinuousAt Real.log x := Real.continuousAt_log (ne_of_gt hx)
  unfold lgauss
  exact Complex.continuous_ofReal.continuousAt.comp (Real.continuous_exp.continuousAt.comp
    ((continuousAt_const.mul ((hlog.sub continuousAt_const).pow 2)).neg))

theorem lgaussMellin_line_integrable (a : ℝ) {l : ℝ} (hl : 0 < l) (σ : ℝ) :
    Integrable fun t : ℝ => lgaussMellin a l (line σ t) := by
  obtain ⟨C, _, hC⟩ := lgaussMellin_line_bound a hl (A := σ) (B := σ)
  refine Integrable.mono' ((integrable_exp_neg_mul_sq (b := 1 / (4 * l)) (by positivity)).const_mul C)
    ((lgaussMellin_differentiable a l).continuous.comp (continuous_line σ)).aestronglyMeasurable
    (ae_of_all _ fun t => ?_)
  refine (hC σ ⟨le_rfl, le_rfl⟩ t).trans (le_of_eq ?_)
  congr 2
  ring

theorem lgauss_eq_vertical (a : ℝ) {l : ℝ} (hl : 0 < l) (σ : ℝ) {x : ℝ} (hx : 0 < x) :
    (lgauss a l x : ℂ) = ∫ t : ℝ, (((1 / (2 * π) : ℝ) : ℂ) * lgaussMellin a l (1 - line σ t)) *
      (x : ℂ) ^ (line σ t - 1) := by
  have hinv := mellinInv_mellin_eq (1 - σ) (fun x => (lgauss a l x : ℂ)) hx
    (lgauss_mellinConvergent a hl _) (by
      have : mellin (fun x => (lgauss a l x : ℂ)) = lgaussMellin a l :=
        funext (lgauss_mellin a hl)
      rw [this]
      have h := lgaussMellin_line_integrable a hl (1 - σ)
      rw [Complex.VerticalIntegrable]
      simpa [line] using h) (lgauss_continuousAt a l hx)
  rw [← hinv, mellinInv_line, funext (lgauss_mellin a hl), ← integral_neg_eq_self,
    ← integral_const_mul]
  congr 1
  ext t
  have h1 : line (1 - σ) (-t) = 1 - line σ t := by
    apply Complex.ext <;> simp [line]
  rw [h1, show -(1 - line σ t) = line σ t - 1 by ring]
  ring

theorem oscFE_pairing {h τ c β ε σ : ℝ} (hh : 0 < h) (hε : 0 < ε) (hσ : τ < σ) (a : ℝ)
    {l : ℝ} (hl : 0 < l) :
    ∫ x in Ioi 0, (lgauss a l x : ℂ) * (oscFE h τ c β ε x : ℂ) =
      ∫ t : ℝ, (((1 / (2 * π) : ℝ) : ℂ) * lgaussMellin a l (1 - line σ t)) *
        oscMellE h τ c β ε (line σ t) := by
  have hΦ : Integrable fun t : ℝ => (((1 / (2 * π) : ℝ) : ℂ) * lgaussMellin a l (1 - line σ t)) := by
    refine Integrable.const_mul ?_ _
    have h := (lgaussMellin_line_integrable a hl (1 - σ)).comp_neg
    refine h.congr (ae_of_all _ fun t => ?_)
    dsimp only
    congr 1
    apply Complex.ext <;> simp [line]
  rw [setIntegral_congr_fun measurableSet_Ioi (fun x hx => by
      rw [lgauss_eq_vertical a hl σ hx]),
    vertical_pairing hΦ (oscFE_mellinConvergent hh hε hσ)]
  congr 1
  ext t
  rw [mellin_oscFE hh hε (by simpa [line] using hσ)]

theorem norm_one_div_cpow_le {r w : ℂ} {M : ℝ} (hM : 0 < M) (hr : M ≤ ‖r‖) (hw : 0 ≤ w.re) :
    ‖(1 / r) ^ w‖ ≤ M⁻¹ ^ w.re * Real.exp (π * |w.im|) := by
  refine (Complex.norm_cpow_le _ _).trans ?_
  rw [div_eq_mul_inv]
  have h1 : ‖1 / r‖ ^ w.re ≤ M⁻¹ ^ w.re := by
    apply Real.rpow_le_rpow (norm_nonneg _) _ hw
    rw [norm_div, norm_one, one_div]; exact inv_anti₀ hM hr
  have h2 : (Real.exp (Complex.arg (1 / r) * w.im))⁻¹ ≤ Real.exp (π * |w.im|) := by
    rw [← Real.exp_neg]
    apply Real.exp_le_exp.mpr
    have := Complex.abs_arg_le_pi (1 / r)
    calc -(Complex.arg (1 / r) * w.im) ≤ |Complex.arg (1 / r) * w.im| := neg_le_abs _
      _ = |Complex.arg (1 / r)| * |w.im| := abs_mul _ _
      _ ≤ π * |w.im| := by gcongr
  exact mul_le_mul h1 h2 (by positivity) (by positivity)

theorem oscMellE_norm_le {h τ c β ε σ : ℝ} (hh : 0 < h) (hc : 0 < c) (hσ : τ < σ) (t : ℝ) :
    ‖oscMellE h τ c β ε (line σ t)‖ ≤
      h * Real.Gamma (h * (σ - τ)) * (h * c)⁻¹ ^ (h * (σ - τ)) * Real.exp (π * (h * |t|)) := by
  set w : ℂ := (h : ℂ) * (line σ t - τ) with hw
  have hwre : w.re = h * (σ - τ) := by simp [hw, line, Complex.mul_re]
  have hwim : w.im = h * t := by simp [hw, line, Complex.mul_im]
  have hwpos : 0 < w.re := by rw [hwre]; nlinarith
  have hhc : 0 < h * c := mul_pos hh hc
  have hr1 : h * c ≤ ‖(ε : ℂ) - h * c * Complex.I‖ := by
    have := Complex.abs_im_le_norm ((ε : ℂ) - h * c * Complex.I)
    have him : ((ε : ℂ) - h * c * Complex.I).im = -(h * c) := by simp
    rw [him, abs_neg, abs_of_pos hhc] at this
    exact this
  have hr2 : h * c ≤ ‖(ε : ℂ) + h * c * Complex.I‖ := by
    have := Complex.abs_im_le_norm ((ε : ℂ) + h * c * Complex.I)
    have him : ((ε : ℂ) + h * c * Complex.I).im = h * c := by simp
    rw [him, abs_of_pos hhc] at this
    exact this
  have hX1 := norm_one_div_cpow_le hhc hr1 hwpos.le (w := w)
  have hX2 := norm_one_div_cpow_le hhc hr2 hwpos.le (w := w)
  rw [hwre, hwim, abs_mul, abs_of_pos hh] at hX1 hX2
  have hΓ := norm_Gamma_le_Gamma_re hwpos
  rw [hwre] at hΓ
  have he1 : ‖Complex.exp (-(β * Complex.I))‖ = 1 := by
    rw [Complex.norm_exp]; simp
  have he2 : ‖Complex.exp (β * Complex.I)‖ = 1 := by
    rw [Complex.norm_exp]; simp
  have hh2 : ‖(h : ℂ) / 2‖ = h / 2 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hh.le, Complex.norm_two]
  unfold oscMellE
  rw [← hw, norm_mul, norm_mul, hh2]
  set X := (h * c)⁻¹ ^ (h * (σ - τ)) * Real.exp (π * (h * |t|))
  have hsum : ‖Complex.exp (-(β * Complex.I)) * (1 / ((ε : ℂ) - h * c * Complex.I)) ^ w +
      Complex.exp (β * Complex.I) * (1 / ((ε : ℂ) + h * c * Complex.I)) ^ w‖ ≤ X + X := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, he1, one_mul]; exact hX1
    · rw [norm_mul, he2, one_mul]; exact hX2
  calc h / 2 * ‖Complex.Gamma w‖ * ‖Complex.exp (-(β * Complex.I)) *
        (1 / ((ε : ℂ) - h * c * Complex.I)) ^ w +
        Complex.exp (β * Complex.I) * (1 / ((ε : ℂ) + h * c * Complex.I)) ^ w‖
      ≤ h / 2 * Real.Gamma (h * (σ - τ)) * (X + X) := by gcongr
    _ = _ := by ring

theorem slit_of_im {r : ℂ} (hr : r.im ≠ 0) : 1 / r ∈ Complex.slitPlane := by
  have hr0 : r ≠ 0 := fun h0 => hr (by rw [h0, Complex.zero_im])
  refine Complex.mem_slitPlane_iff.mpr (Or.inr ?_)
  rw [one_div, Complex.inv_im]
  exact div_ne_zero (neg_ne_zero.mpr hr) (Complex.normSq_pos.mpr hr0).ne'

theorem oscMellE_continuousAt_zero {h τ c β : ℝ} (hh : 0 < h) (hc : 0 < c) (z : ℂ) :
    ContinuousAt (fun ε : ℝ => oscMellE h τ c β ε z) 0 := by
  have hb : ∀ q e : ℂ, q.im ≠ 0 →
      ContinuousAt (fun ε : ℝ => (1 / ((ε : ℂ) + q)) ^ e) 0 := by
    intro q e hq
    have hne : ((0 : ℝ) : ℂ) + q ≠ 0 := by
      intro h0
      apply hq
      have := congrArg Complex.im h0
      simpa using this
    refine ContinuousAt.cpow ?_ continuousAt_const (slit_of_im ?_)
    · exact continuousAt_const.div (Complex.continuous_ofReal.continuousAt.add continuousAt_const)
        hne
    · simpa using hq
  have h1 : (-((h : ℂ) * c * Complex.I)).im ≠ 0 := by
    simp; exact ⟨hh.ne', hc.ne'⟩
  have h2 : ((h : ℂ) * c * Complex.I).im ≠ 0 := by
    simp; exact ⟨hh.ne', hc.ne'⟩
  unfold oscMellE
  simp only [sub_eq_add_neg]
  exact continuousAt_const.mul ((continuousAt_const.mul (hb _ _ h1)).add
    (continuousAt_const.mul (hb _ _ h2)))

theorem oscMellE_line_continuous {h τ c β ε σ : ℝ} (hh : 0 < h) (hc : 0 < c) (hσ : τ < σ) :
    Continuous fun t : ℝ => oscMellE h τ c β ε (line σ t) := by
  have hhc : 0 < h * c := mul_pos hh hc
  have hΓ : Continuous fun t : ℝ => Complex.Gamma ((h : ℂ) * (line σ t - τ)) := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    refine ContinuousAt.comp (g := Complex.Gamma) ?_ (by unfold line; fun_prop)
    refine (Complex.differentiableAt_Gamma _ fun m hm => ?_).continuousAt
    have := congrArg Complex.re hm
    simp [line, Complex.mul_re] at this
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have hw : Continuous fun t : ℝ => (h : ℂ) * (line σ t - τ) := by unfold line; fun_prop
  have hne1 : 1 / ((ε : ℂ) - h * c * Complex.I) ≠ 0 := by
    refine one_div_ne_zero fun h0 => ?_
    have := congrArg Complex.im h0
    simp at this
    rcases this with h1 | h1
    · exact hh.ne' h1
    · exact hc.ne' h1
  have hne2 : 1 / ((ε : ℂ) + h * c * Complex.I) ≠ 0 := by
    refine one_div_ne_zero fun h0 => ?_
    have := congrArg Complex.im h0
    simp at this
    rcases this with h1 | h1
    · exact hh.ne' h1
    · exact hc.ne' h1
  unfold oscMellE
  exact (continuous_const.mul hΓ).mul ((continuous_const.mul (hw.const_cpow (Or.inl hne1))).add
    (continuous_const.mul (hw.const_cpow (Or.inl hne2))))

theorem integrable_gauss_mul_exp_abs {c : ℝ} (hc : 0 < c) (b : ℝ) :
    Integrable fun t : ℝ => Real.exp (-(c * t ^ 2)) * Real.exp (b * |t|) := by
  have hq : ∀ q : ℝ, Integrable fun t : ℝ => Real.exp (-(c * t ^ 2) + q * t) := fun q => by
    have := (integrable_cexp_quadratic (b := (c : ℂ)) (by simpa using hc) (q : ℂ) 0).norm
    refine this.congr (ae_of_all _ fun t => ?_)
    simp only [Complex.norm_exp]
    congr 1
    rw [show -(c : ℂ) * (t : ℂ) ^ 2 + (q : ℂ) * t + 0 = ((-(c * t ^ 2) + q * t : ℝ) : ℂ) by
      push_cast; ring, Complex.ofReal_re]
  refine Integrable.mono' ((hq |b|).add (hq (-|b|))) (by fun_prop) (ae_of_all _ fun t => ?_)
  rw [Real.norm_of_nonneg (by positivity), ← Real.exp_add]
  simp only [Pi.add_apply]
  rcases le_total 0 t with h0 | h0
  · have : b * |t| ≤ |b| * t := by
      rw [abs_of_nonneg h0]; exact mul_le_mul_of_nonneg_right (le_abs_self b) h0
    have h1 : Real.exp (-(c * t ^ 2) + b * |t|) ≤ Real.exp (-(c * t ^ 2) + |b| * t) := by
      gcongr
    have h2 := Real.exp_pos (-(c * t ^ 2) + -|b| * t)
    linarith
  · have : b * |t| ≤ -|b| * t := by
      calc b * |t| = b * (-t) := by rw [abs_of_nonpos h0]
        _ ≤ |b| * (-t) := mul_le_mul_of_nonneg_right (le_abs_self b) (neg_nonneg.mpr h0)
        _ = -|b| * t := by ring
    have h1 : Real.exp (-(c * t ^ 2) + b * |t|) ≤ Real.exp (-(c * t ^ 2) + -|b| * t) := by
      gcongr
    have h2 := Real.exp_pos (-(c * t ^ 2) + |b| * t)
    linarith

theorem oscF_pairing {h τ c β σ : ℝ} (hh : 0 < h) (hc : 0 < c) (hσ : τ < σ) (a : ℝ) {l : ℝ}
    (hl : 0 < l) :
    ∫ x in Ioi 0, (lgauss a l x : ℂ) * (oscF h τ c β x : ℂ) =
      ∫ t : ℝ, (((1 / (2 * π) : ℝ) : ℂ) * lgaussMellin a l (1 - line σ t)) *
        oscMell h τ c β (line σ t) := by
  set Φ : ℝ → ℂ := fun t => ((1 / (2 * π) : ℝ) : ℂ) * lgaussMellin a l (1 - line σ t) with hΦdef
  have hL : Tendsto (fun ε : ℝ => ∫ x in Ioi 0, (lgauss a l x : ℂ) * (oscFE h τ c β ε x : ℂ))
      (𝓝[>] 0) (𝓝 (∫ x in Ioi 0, (lgauss a l x : ℂ) * (oscF h τ c β x : ℂ))) := by
    have hbint := (lgauss_mellinConvergent a hl (((1 - τ : ℝ) : ℂ))).norm
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hbint ?_
    · refine Eventually.of_forall fun ε => ContinuousOn.aestronglyMeasurable (fun x hx => ?_)
        measurableSet_Ioi
      exact ((lgauss_continuousAt a l hx).mul (Complex.continuous_ofReal.continuousAt.comp
        (oscFE_continuousAt hx))).continuousWithinAt
    · refine (eventually_mem_nhdsWithin).mono fun ε hε => ?_
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx => ?_)
      have hx' : (0 : ℝ) < x := hx
      have hε' : (0 : ℝ) ≤ ε := (show (0 : ℝ) < ε from hε).le
      rw [norm_mul, norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hx', Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.one_re, sub_sub_cancel_left]
      rw [mul_comm]
      gcongr
      exact oscFE_abs_le' hx' hε'
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx => ?_)
      have hcont : Continuous fun ε : ℝ => (lgauss a l x : ℂ) * (oscFE h τ c β ε x : ℂ) := by
        unfold oscFE; fun_prop
      have h0 : (lgauss a l x : ℂ) * (oscFE h τ c β 0 x : ℂ) =
          (lgauss a l x : ℂ) * (oscF h τ c β x : ℂ) := by
        simp [oscFE]
      rw [← h0]
      exact (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨Cg, hCg, hCgb⟩ := lgaussMellin_line_bound a hl (A := 1 - σ) (B := 1 - σ)
  set Kb := h * Real.Gamma (h * (σ - τ)) * (h * c)⁻¹ ^ (h * (σ - τ)) with hKb
  have hΦn : ∀ t : ℝ, ‖Φ t‖ ≤ 1 / (2 * π) * Cg * Real.exp (-(1 / (4 * l) * t ^ 2)) := by
    intro t
    have h1 : 1 - line σ t = line (1 - σ) (-t) := by
      apply Complex.ext <;> simp [line]
    rw [hΦdef]
    simp only
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), h1, mul_assoc]
    gcongr
    refine (hCgb (1 - σ) ⟨le_rfl, le_rfl⟩ (-t)).trans (le_of_eq ?_)
    congr 2
    ring
  have hΦc : Continuous Φ := by
    rw [hΦdef]
    exact continuous_const.mul ((lgaussMellin_differentiable a l).continuous.comp
      (by unfold line; fun_prop))
  have hR : Tendsto (fun ε : ℝ => ∫ t : ℝ, Φ t * oscMellE h τ c β ε (line σ t)) (𝓝[>] 0)
      (𝓝 (∫ t : ℝ, Φ t * oscMellE h τ c β 0 (line σ t))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun t => 1 / (2 * π) * Cg * Kb * (Real.exp (-(1 / (4 * l) * t ^ 2)) *
        Real.exp (π * h * |t|))) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun ε =>
        (hΦc.mul (oscMellE_line_continuous hh hc hσ)).aestronglyMeasurable
    · refine Eventually.of_forall fun ε => ae_of_all _ fun t => ?_
      rw [norm_mul]
      have h2 := oscMellE_norm_le (β := β) (ε := ε) hh hc hσ t
      calc ‖Φ t‖ * ‖oscMellE h τ c β ε (line σ t)‖
          ≤ (1 / (2 * π) * Cg * Real.exp (-(1 / (4 * l) * t ^ 2))) *
            (Kb * Real.exp (π * (h * |t|))) := by
            exact mul_le_mul (hΦn t) h2 (norm_nonneg _) (by positivity)
        _ = _ := by ring_nf
    · exact (integrable_gauss_mul_exp_abs (by positivity) (π * h)).const_mul _
    · refine ae_of_all _ fun t => ?_
      exact ((continuousAt_const.mul (oscMellE_continuousAt_zero hh hc _)).tendsto).mono_left
        nhdsWithin_le_nhds
  have heq : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∫ t : ℝ, Φ t * oscMellE h τ c β ε (line σ t) =
        ∫ x in Ioi 0, (lgauss a l x : ℂ) * (oscFE h τ c β ε x : ℂ) :=
    (eventually_mem_nhdsWithin).mono fun ε hε => (oscFE_pairing hh hε hσ a hl).symm
  rw [tendsto_nhds_unique hL (hR.congr' heq)]
  congr 1
  ext t
  rw [oscMellE_zero hh hc]

end Selberg
