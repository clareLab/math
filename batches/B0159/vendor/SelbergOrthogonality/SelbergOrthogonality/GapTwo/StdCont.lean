module

public import SelbergOrthogonality.GapTwo.StdLimit

@[expose] public section

noncomputable section

open Real Finset MeasureTheory Filter Topology Set
open scoped ComplexConjugate

namespace Selberg.GapTwo.Std

open Selberg

def En (A : Archimedean) (α : ℝ) (n : ℕ) (t : ℝ) : ℂ :=
  Complex.exp (wline t / A.degree * rho A α n)

theorem norm_En (A : Archimedean) (α : ℝ) (n : ℕ) (t : ℝ) :
    ‖En A α n t‖ = Real.exp (cLine / A.degree * rho A α n) := by
  unfold En
  rw [Complex.norm_exp]
  congr 1
  rw [show wline t / A.degree * rho A α n = ((cLine / A.degree * rho A α n : ℝ) : ℂ) +
    ((t / A.degree * rho A α n : ℝ) : ℂ) * Complex.I by unfold wline; push_cast; ring]
  simp

theorem continuous_En (A : Archimedean) (α : ℝ) (n : ℕ) : Continuous (En A α n) := by
  unfold En wline; fun_prop

theorem hasDerivAt_En (A : Archimedean) (α : ℝ) (n : ℕ) (t : ℝ) :
    HasDerivAt (En A α n) (Complex.I * (rho A α n / A.degree) * En A α n t) t := by
  unfold En
  have h1 : HasDerivAt (fun t : ℝ => wline t / A.degree * rho A α n)
      (Complex.I / A.degree * rho A α n) t := by
    have : HasDerivAt (fun t : ℝ => wline t) Complex.I t := by
      unfold wline
      simpa using ((hasDerivAt_id t).ofReal_comp.mul_const Complex.I).const_add (cLine : ℂ)
    exact (this.div_const _).mul_const _
  convert h1.cexp using 1
  ring

theorem hasDerivAt_wline (t : ℝ) : HasDerivAt wline Complex.I t := by
  unfold wline
  simpa using ((hasDerivAt_id t).ofReal_comp.mul_const Complex.I).const_add (cLine : ℂ)

theorem wline_mem_slit {t : ℝ} (ht : t ≠ 0) : wline t ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]; right; rw [wline_im]; exact ht

theorem norm_wline_cpow_le (β : ℂ) (t : ℝ) :
    ‖wline t ^ (-β)‖ ≤ ‖wline t‖ ^ (-β.re) * Real.exp (π * |β.im|) :=
  norm_cpow_neg_le (wline_ne_zero t)

theorem integrableOn_wline_rpow {p : ℝ} (hp : 1 < p) {V : ℝ} (hV : 1 ≤ V) :
    IntegrableOn (fun t => ‖wline t‖ ^ (-p)) (Ioi V) := by
  have h : IntegrableOn (fun t : ℝ => t ^ (-p)) (Ioi V) :=
    (integrableOn_Ioi_rpow_iff (by linarith)).mpr (by linarith)
  refine h.mono' (Continuous.aestronglyMeasurable (by
      refine Continuous.rpow_const (continuous_norm.comp (by unfold wline; fun_prop)) fun t => ?_
      left; exact (norm_pos_iff.mpr (wline_ne_zero t)).ne')) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
  have ht0 : 0 < t := by have := mem_Ioi.mp ht; linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  refine Real.rpow_le_rpow_of_nonpos ht0 ?_ (by linarith)
  have := abs_le_norm_wline t
  rwa [abs_of_pos ht0] at this

theorem continuousOn_wline_cpow (β : ℂ) {V : ℝ} (hV : 0 ≤ V) :
    ContinuousOn (fun t => wline t ^ β) (Ioi V) := by
  intro t ht
  have ht0 : t ≠ 0 := by have := mem_Ioi.mp ht; linarith
  exact ((continuousAt_cpow_const (wline_mem_slit ht0)).comp
    (Continuous.continuousAt (by unfold wline; fun_prop))).continuousWithinAt

theorem integrableOn_wline_cpow' {β : ℂ} (hβ : 1 < β.re) {V : ℝ} (hV : 1 ≤ V) :
    IntegrableOn (fun t => wline t ^ (-β)) (Ioi V) :=
  ((integrableOn_wline_rpow hβ hV).mul_const (Real.exp (π * |β.im|))).mono'
    ((continuousOn_wline_cpow (-β) (by linarith)).aestronglyMeasurable measurableSet_Ioi)
    (Eventually.of_forall fun t => norm_wline_cpow_le β t)

theorem integrableOn_wline_cpow {β : ℂ} (hβ : 1 < β.re) {V : ℝ} (hV : 1 ≤ V) (n : ℕ) (A : Archimedean)
    (α : ℝ) : IntegrableOn (fun t => wline t ^ (-β) * En A α n t) (Ioi V) := by
  refine ((integrableOn_wline_rpow hβ hV).mul_const
    (Real.exp (π * |β.im|) * Real.exp (cLine / A.degree * rho A α n))).mono' ?_ ?_
  · exact ((continuousOn_wline_cpow (-β) (by linarith)).mul
      (continuous_En A α n).continuousOn).aestronglyMeasurable measurableSet_Ioi
  · refine Eventually.of_forall fun t => ?_
    rw [norm_mul, norm_En]
    calc ‖wline t ^ (-β)‖ * Real.exp (cLine / A.degree * rho A α n)
        ≤ ‖wline t‖ ^ (-β.re) * Real.exp (π * |β.im|) * Real.exp (cLine / A.degree * rho A α n) :=
          mul_le_mul_of_nonneg_right (norm_wline_cpow_le β t) (by positivity)
      _ = _ := by ring

theorem J_pole {β : ℂ} (hβ : 1 < β.re) {V : ℝ} (hV : 1 ≤ V) :
    ∫ t in Ioi V, wline t ^ (-β) = wline V ^ (1 - β) / (Complex.I * (β - 1)) := by
  have hβ1 : β - 1 ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
  set F : ℝ → ℂ := fun t => wline t ^ (1 - β) / (Complex.I * (1 - β)) with hF
  have hI : Complex.I * (1 - β) ≠ 0 := mul_ne_zero Complex.I_ne_zero (by
    intro h; apply hβ1; linear_combination -h)
  have hderiv : ∀ t ∈ Ioi V, HasDerivAt F (wline t ^ (-β)) t := by
    intro t ht
    have ht0 : t ≠ 0 := by have := mem_Ioi.mp ht; linarith
    have h0 : HasDerivAt (fun x : ℂ => x ^ (1 - β)) ((1 - β) * wline t ^ (1 - β - 1) * 1) (wline t) :=
      (hasDerivAt_id (wline t)).cpow_const (wline_mem_slit ht0)
    have h1 := (h0.comp t (hasDerivAt_wline t)).div_const (Complex.I * (1 - β))
    have h1β : (1 : ℂ) - β ≠ 0 := by intro h; apply hβ1; linear_combination -h
    convert h1 using 1
    · funext x; simp [hF]
    · rw [show (1 - β) - 1 = -β by ring]
      field_simp
  have hint : IntegrableOn (fun t => wline t ^ (-β)) (Ioi V) := integrableOn_wline_cpow' hβ hV
  have hlim : Tendsto F atTop (𝓝 0) := by
    have hb : ∀ t : ℝ, ‖F t‖ ≤ ‖wline t‖ ^ (1 - β.re) * Real.exp (π * |β.im|) / ‖Complex.I * (1 - β)‖ := by
      intro t
      rw [hF, norm_div]
      gcongr
      have := norm_cpow_neg_le (β := β - 1) (wline_ne_zero t)
      have e1 : (β - 1).re = β.re - 1 := by simp
      have e2 : (β - 1).im = β.im := by simp
      rw [neg_sub, e1, e2, neg_sub] at this
      exact this
    refine squeeze_zero_norm' (Eventually.of_forall hb) ?_
    have h1 : Tendsto (fun t : ℝ => ‖wline t‖) atTop atTop := by
      refine tendsto_atTop_mono (fun t => (le_abs_self t).trans (abs_le_norm_wline t)) tendsto_id
    have h2 : Tendsto (fun t : ℝ => ‖wline t‖ ^ (1 - β.re)) atTop (𝓝 0) := by
      have := (tendsto_rpow_neg_atTop (y := β.re - 1) (by linarith)).comp h1
      rw [neg_sub] at this
      exact this
    simpa using (h2.mul_const (Real.exp (π * |β.im|))).div_const ‖Complex.I * (1 - β)‖
  have hcont : ContinuousWithinAt F (Ici V) V := by
    have hV0 : V ≠ 0 := by linarith
    refine ContinuousAt.continuousWithinAt (ContinuousAt.div_const ?_ _)
    exact (continuousAt_cpow_const (wline_mem_slit hV0)).comp
      (Continuous.continuousAt (by unfold wline; fun_prop))
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint hlim, hF]
  simp only [zero_sub]
  have h1β : (1 : ℂ) - β ≠ 0 := by intro h; apply hβ1; linear_combination -h
  field_simp
  ring

def tauN (A : Archimedean) (α : ℝ) (n : ℕ) : ℂ := (rho A α n : ℂ) / A.degree

def Jt (A : Archimedean) (α V : ℝ) (n : ℕ) (β : ℂ) : ℂ :=
  -(wline V ^ (-β) * En A α n V) / (Complex.I * tauN A α n) +
    β / tauN A α n * ∫ t in Ioi V, wline t ^ (-(β + 1)) * En A α n t

theorem J_ibp (A : Archimedean) (α : ℝ) {V : ℝ} (hV : 1 ≤ V) {n : ℕ} {β : ℂ} (hβ : 1 < β.re)
    (hτ : tauN A α n ≠ 0) :
    ∫ t in Ioi V, wline t ^ (-β) * En A α n t = Jt A α V n β := by
  have hIτ : Complex.I * tauN A α n ≠ 0 := mul_ne_zero Complex.I_ne_zero hτ
  have hEn' : ∀ t, HasDerivAt (En A α n) (Complex.I * tauN A α n * En A α n t) t := by
    intro t; have := hasDerivAt_En A α n t; unfold tauN; convert this using 1
  have hu' : ∀ t ∈ Ioi V, HasDerivAt (fun t => wline t ^ (-β))
      (-β * wline t ^ (-(β + 1)) * Complex.I) t := by
    intro t ht
    have ht0 : t ≠ 0 := by have := mem_Ioi.mp ht; linarith
    have h0 : HasDerivAt (fun x : ℂ => x ^ (-β)) ((-β) * wline t ^ (-β - 1) * 1) (wline t) :=
      (hasDerivAt_id (wline t)).cpow_const (wline_mem_slit ht0)
    convert h0.comp t (hasDerivAt_wline t) using 1
    · rfl
    · rw [show -β - 1 = -(β + 1) by ring]
      ring
  have hv' : ∀ t ∈ Ioi V, HasDerivAt (fun t => En A α n t / (Complex.I * tauN A α n))
      (En A α n t) t := by
    intro t _
    convert (hEn' t).div_const (Complex.I * tauN A α n) using 1
    field_simp
  have huv' : IntegrableOn ((fun t => wline t ^ (-β)) * fun t => En A α n t) (Ioi V) :=
    integrableOn_wline_cpow hβ hV n A α
  have hβ1 : 1 < (β + 1).re := by simp; linarith
  have hu'v : IntegrableOn ((fun t => -β * wline t ^ (-(β + 1)) * Complex.I) *
      fun t => En A α n t / (Complex.I * tauN A α n)) (Ioi V) := by
    have := (integrableOn_wline_cpow hβ1 hV n A α).const_mul
      (-β * Complex.I / (Complex.I * tauN A α n))
    refine IntegrableOn.congr_fun this (fun t _ => ?_) measurableSet_Ioi
    simp only [Pi.mul_apply]
    ring
  have hV0 : V ≠ 0 := by linarith
  have hzero : Tendsto ((fun t => wline t ^ (-β)) * fun t => En A α n t / (Complex.I * tauN A α n))
      (𝓝[>] V) (𝓝 (wline V ^ (-β) * (En A α n V / (Complex.I * tauN A α n)))) := by
    have hc : ContinuousAt ((fun t => wline t ^ (-β)) *
        fun t => En A α n t / (Complex.I * tauN A α n)) V := by
      refine ContinuousAt.mul ?_ ((continuous_En A α n).continuousAt.div_const _)
      exact (continuousAt_cpow_const (wline_mem_slit hV0)).comp
        (Continuous.continuousAt (by unfold wline; fun_prop))
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  have hinf : Tendsto ((fun t => wline t ^ (-β)) * fun t => En A α n t / (Complex.I * tauN A α n))
      atTop (𝓝 0) := by
    set K := Real.exp (π * |β.im|) * (Real.exp (cLine / A.degree * rho A α n) /
      ‖Complex.I * tauN A α n‖) with hK
    have hb : ∀ t, ‖((fun t => wline t ^ (-β)) * fun t => En A α n t / (Complex.I * tauN A α n)) t‖ ≤
        ‖wline t‖ ^ (-β.re) * K := by
      intro t
      simp only [Pi.mul_apply]
      rw [norm_mul, norm_div, norm_En]
      calc ‖wline t ^ (-β)‖ * (Real.exp (cLine / A.degree * rho A α n) / ‖Complex.I * tauN A α n‖)
          ≤ (‖wline t‖ ^ (-β.re) * Real.exp (π * |β.im|)) *
              (Real.exp (cLine / A.degree * rho A α n) / ‖Complex.I * tauN A α n‖) :=
            mul_le_mul_of_nonneg_right (norm_wline_cpow_le β t) (by positivity)
        _ = _ := by rw [hK]; ring
    refine squeeze_zero_norm hb ?_
    have h1 : Tendsto (fun t : ℝ => ‖wline t‖) atTop atTop :=
      tendsto_atTop_mono (fun t => (le_abs_self t).trans (abs_le_norm_wline t)) tendsto_id
    simpa using ((tendsto_rpow_neg_atTop (by linarith : 0 < β.re)).comp h1).mul_const K
  have key := integral_Ioi_mul_deriv_eq_deriv_mul hu' hv' huv' hu'v hzero hinf
  unfold Jt
  rw [key]
  have e : ∫ t in Ioi V, -β * wline t ^ (-(β + 1)) * Complex.I *
      (En A α n t / (Complex.I * tauN A α n)) =
      -(β / tauN A α n) * ∫ t in Ioi V, wline t ^ (-(β + 1)) * En A α n t := by
    rw [← integral_const_mul]
    congr 1; funext t
    field_simp
  rw [e]
  field_simp
  ring

def Ap (A : Archimedean) (α V : ℝ) (n : ℕ) (s : ℂ) : ℂ :=
  ∫ t in Iic V, PhiK A α s (wline t) * En A α n t

def Bp (C₀ : ℝ) (A : Archimedean) (α V : ℝ) (n : ℕ) (s : ℂ) : ℂ :=
  ∫ t in Ioi V, (PhiK A α s (wline t) - cS C₀ A s * wline t ^ (-betaS A s)) * En A α n t

def Jf (A : Archimedean) (α V : ℝ) (n : ℕ) (s : ℂ) : ℂ :=
  ∫ t in Ioi V, wline t ^ (-betaS A s) * En A α n t

theorem integrable_phi_En (A : Archimedean) (hθ : theta A = 0) (hd1 : 1 < A.degree)
    (hd2 : A.degree < 2) {α : ℝ} (hα : 0 < α) (n : ℕ) {s : ℂ} (hs1 : 1 < s.re) (hs2 : s.re ≤ 3 / 2)
    (hsS : ‖s‖ ≤ 3) : Integrable fun t => PhiK A α s (wline t) * En A α n t := by
  have hd : 0 < A.degree := by linarith
  have hη : 0 < (A.degree - 1) / 2 := by linarith
  obtain ⟨M, B, hM, hB, hdom⟩ := phi_dom A hθ hd hd2 hα 3 hη
  have hβ : 1 + (A.degree - 1) / 2 ≤ (betaS A s).re := by
    simp only [betaS, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.div_re]
    norm_num
    nlinarith
  refine (((integrable_domF (B := B) hη).const_mul M).mul_const
    (Real.exp (cLine / A.degree * rho A α n))).mono'
    ((continuous_phi_t A hd hd2 α hs2).mul (continuous_En A α n)).aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  rw [norm_mul, norm_En]
  have h1 := hdom s hsS hs2 hβ t
  have h2 : ‖PhiK A α s (wline t)‖ ≤ ‖PhiK A α s (wline t)‖ * Real.exp (π / 2 * max (-t) 0) :=
    le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (by positivity))
  exact mul_le_mul_of_nonneg_right (h2.trans h1) (by positivity)

theorem split_integral {C₀ : ℝ} (A : Archimedean) (hθ : theta A = 0) (hd1 : 1 < A.degree)
    (hd2 : A.degree < 2) {α : ℝ} (hα : 0 < α) {V : ℝ} (hV : 1 ≤ V) (n : ℕ) {s : ℂ}
    (hs1 : 1 < s.re) (hs2 : s.re ≤ 3 / 2) (hsS : ‖s‖ ≤ 3) :
    ∫ t : ℝ, Psi A α 0 n s t = Ap A α V n s + Bp C₀ A α V n s + cS C₀ A s * Jf A α V n s := by
  have hint := integrable_phi_En A hθ hd1 hd2 hα n hs1 hs2 hsS
  have hβ1 : 1 < (betaS A s).re := by
    simp only [betaS, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.div_re]
    norm_num
    nlinarith
  have hJ := integrableOn_wline_cpow hβ1 hV n A α
  have hP : (fun t => Psi A α 0 n s t) = fun t => PhiK A α s (wline t) * En A α n t :=
    funext fun t => psi_zero A α n s t
  rw [show (∫ t : ℝ, Psi A α 0 n s t) = ∫ t : ℝ, PhiK A α s (wline t) * En A α n t by rw [hP]]
  rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := V),
    setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hint.integrableOn hint.integrableOn]
  unfold Ap Bp Jf
  rw [add_assoc]
  congr 1
  rw [← integral_const_mul, ← integral_add]
  · refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    ring
  · refine (hint.integrableOn.sub (hJ.const_mul (cS C₀ A s))).congr_fun (fun t _ => ?_) measurableSet_Ioi
    simp only [Pi.sub_apply]
    ring
  · exact hJ.const_mul _

end Selberg.GapTwo.Std
