module

public import SelbergOrthogonality.TwistGammaFactor
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

@[expose] public section

noncomputable section
open Filter Finset MeasureTheory Real Set
open scoped Classical Convolution

namespace Selberg

def twistGammaKernel (c k μ : ℝ) (x : ℝ) : ℂ :=
  ((2 * x^μ * exp (-c * x^k) : ℝ) : ℂ)

private theorem twist_hasMellin_congr {f g : ℝ → ℂ} {s v : ℂ}
    (h : HasMellin f s v) (he : ∀ t > 0, f t = g t) : HasMellin g s v := by
  have hh (t : ℝ) (ht : t ∈ Ioi (0:ℝ)) : (t:ℂ)^(s-1) • f t = (t:ℂ)^(s-1) • g t := by
    rw [he t ht]
  exact ⟨h.1.congr_fun hh measurableSet_Ioi, (setIntegral_congr_fun measurableSet_Ioi hh).symm.trans h.2⟩

theorem twistGammaKernel_hasMellin {c k μ : ℝ} (hc : 0 < c) (hk : 0 < k)
    {s : ℂ} (hs : 0 < s.re + μ) :
    HasMellin (twistGammaKernel c k μ) s
      (2 * (k:ℂ)⁻¹ * (c:ℂ)^(-((s+(μ:ℂ))/(k:ℂ))) * Complex.Gamma ((s+(μ:ℂ))/(k:ℂ))) := by
  let z := (s+(μ:ℂ))/(k:ℂ)
  let F (x : ℝ) := (exp (-x) : ℂ)
  have hz : 0 < z.re := by
    dsimp only [z]
    rw [Complex.div_ofReal_re, Complex.add_re, Complex.ofReal_re]
    positivity
  have hF : HasMellin F z (Complex.Gamma z) := by
    constructor
    · simpa only [MellinConvergent, Complex.GammaIntegral, F, smul_eq_mul, mul_comm] using
        Complex.GammaIntegral_convergent hz
    · rw [← show Complex.GammaIntegral z = mellin F z from congrFun Complex.GammaIntegral_eq_mellin z,
        Complex.Gamma_eq_integral hz]
  let G (x : ℝ) := F (c*x)
  let H (x : ℝ) := G (x^k)
  have hG : MellinConvergent G z := by
    exact (MellinConvergent.comp_mul_left hc).mpr hF.1
  have hH : MellinConvergent H (s+(μ:ℂ)) := by
    exact (MellinConvergent.comp_rpow hk.ne').mpr hG
  have hHt : MellinConvergent (fun x => (x:ℂ)^(μ:ℂ) • H x) s :=
    MellinConvergent.cpow_smul.mpr hH
  have hM : mellin (fun x => (2:ℂ) • ((x:ℂ)^(μ:ℂ) • H x)) s =
      2 * (k:ℂ)⁻¹ * (c:ℂ)^(-z) * Complex.Gamma z := by
    rw [mellin_const_smul, mellin_cpow_smul]
    change (2:ℂ) • mellin (fun x => G (x^k)) _ = _
    rw [mellin_comp_rpow, abs_of_pos hk]
    change (2:ℂ) • (k⁻¹ • mellin (fun x => F (c*x)) z) = _
    rw [mellin_comp_mul_left _ _ hc, hF.2, smul_eq_mul, Complex.real_smul, Complex.ofReal_inv,
      smul_eq_mul]
    ring
  apply twist_hasMellin_congr ⟨hHt.const_smul (2:ℂ), hM⟩
  intro x hx
  simp only [twistGammaKernel, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cpow hx.le,
    smul_eq_mul, H, G, F, neg_mul, mul_assoc]

theorem twistGammaComplexKernel_hasMellin {μ : ℝ} {s : ℂ} (hs : 0 < s.re + μ) :
    HasMellin (twistGammaKernel (2*π) 1 μ) s (Complex.Gammaℂ (s+μ)) := by
  simpa [Complex.Gammaℂ_def] using twistGammaKernel_hasMellin (by positivity : 0 < 2*π)
    (by norm_num : (0:ℝ) < 1) hs

theorem twistGammaRealKernel_hasMellin {e : ℕ} {s : ℂ} (hs : 0 < s.re + e) :
    HasMellin (twistGammaKernel π 2 (e:ℝ)) s (Complex.Gammaℝ (s+e)) := by
  have h := twistGammaKernel_hasMellin pi_pos (by norm_num : (0:ℝ) < 2) hs
  convert h using 1
  rw [Complex.Gammaℝ_def]
  push_cast
  rw [neg_div]
  ring

private def twistLogTilt (s : ℂ) (f : ℝ → ℂ) (u : ℝ) : ℂ :=
  Complex.exp (s*(u:ℂ)) * f u

private theorem twist_logTilt_exp (s : ℂ) (f : ℝ → ℂ) (u : ℝ) :
    exp u • ((exp u : ℂ)^(s-1) • f u) = twistLogTilt s f u := by
  rw [twistLogTilt, Complex.real_smul, smul_eq_mul, Complex.ofReal_exp,
    Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _),
    Complex.log_exp (by simpa using neg_lt_zero.mpr pi_pos) (by simpa using pi_pos.le),
    ← mul_assoc, ← Complex.exp_add]
  congr 2
  ring

private theorem twist_mellin_log {f : ℝ → ℂ} {s : ℂ} {v : ℂ} :
    HasMellin (fun x => f (log x)) s v ↔
      Integrable (twistLogTilt s f) ∧ (∫ u, twistLogTilt s f u) = v := by
  have he (u : ℝ) : exp u • ((exp u : ℂ)^(s-1) • f (log (exp u))) = twistLogTilt s f u := by
    rw [log_exp, twist_logTilt_exp]
  rw [HasMellin, MellinConvergent, mellin, ← integrable_comp_exp, ← integral_comp_exp]
  simp only [he]

def twistLogConvolution (f g : ℝ → ℂ) : ℝ → ℂ :=
  f ⋆[ContinuousLinearMap.mul ℝ ℂ] g

private theorem twistLogTilt_convolution (s : ℂ) (f g : ℝ → ℂ) :
    twistLogTilt s (twistLogConvolution f g) =
      twistLogConvolution (twistLogTilt s f) (twistLogTilt s g) := by
  funext x
  unfold twistLogConvolution
  rw [twistLogTilt, convolution_def, convolution_def, ← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  simp only [ContinuousLinearMap.mul_apply', twistLogTilt]
  rw [show s*(x:ℂ) = s*(y:ℂ) + s*((x-y:ℝ):ℂ) by push_cast; ring, Complex.exp_add]
  ring

def twistMellinConvolution (f g : ℝ → ℂ) (x : ℝ) : ℂ :=
  twistLogConvolution (fun u => f (exp u)) (fun u => g (exp u)) (log x)

theorem twistMellinConvolution_hasMellin {f g : ℝ → ℂ} {s a b : ℂ}
    (hf : HasMellin f s a) (hg : HasMellin g s b) :
    HasMellin (twistMellinConvolution f g) s (a*b) := by
  have hf' := (twist_mellin_log (f := fun u => f (exp u))).mp
    (twist_hasMellin_congr hf (fun x hx => by rw [exp_log hx]))
  have hg' := (twist_mellin_log (f := fun u => g (exp u))).mp
    (twist_hasMellin_congr hg (fun x hx => by rw [exp_log hx]))
  change HasMellin (fun x => twistLogConvolution (fun u => f (exp u)) (fun u => g (exp u)) (log x)) s (a*b)
  apply twist_mellin_log.mpr
  rw [twistLogTilt_convolution]
  refine ⟨hf'.1.integrable_convolution (ContinuousLinearMap.mul ℝ ℂ) hg'.1, ?_⟩
  unfold twistLogConvolution
  rw [integral_convolution, hf'.2, hg'.2, ContinuousLinearMap.mul_apply']
  · exact hf'.1
  · exact hg'.1

theorem twistMellinConvolution_real {f g : ℝ → ℂ}
    (hf : ∀ x > 0, (f x).im = 0) (hg : ∀ x > 0, (g x).im = 0) (x : ℝ) :
    (twistMellinConvolution f g x).im = 0 := by
  have hf' (u : ℝ) : ((f (exp u)).re : ℂ) = f (exp u) := by
    apply Complex.ext <;> simp [hf (exp u) (exp_pos u)]
  have hg' (u : ℝ) : ((g (exp u)).re : ℂ) = g (exp u) := by
    apply Complex.ext <;> simp [hg (exp u) (exp_pos u)]
  have he (u v : ℝ) : f (exp u) * g (exp v) =
      (((f (exp u)).re * (g (exp v)).re : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, hf', hg']
  rw [twistMellinConvolution, twistLogConvolution, convolution_def]
  simp only [ContinuousLinearMap.mul_apply', he, integral_complex_ofReal, Complex.ofReal_im]

theorem twistMellinConvolution_real_nonneg {f g : ℝ → ℂ}
    (hf : ∀ x > 0, (f x).im = 0) (hg : ∀ x > 0, (g x).im = 0)
    (hf₀ : ∀ x > 0, 0 ≤ (f x).re) (hg₀ : ∀ x > 0, 0 ≤ (g x).re) (x : ℝ) :
    0 ≤ (twistMellinConvolution f g x).re := by
  have hf' (u : ℝ) : ((f (exp u)).re : ℂ) = f (exp u) := by
    apply Complex.ext <;> simp [hf (exp u) (exp_pos u)]
  have hg' (u : ℝ) : ((g (exp u)).re : ℂ) = g (exp u) := by
    apply Complex.ext <;> simp [hg (exp u) (exp_pos u)]
  have he (u v : ℝ) : f (exp u) * g (exp v) =
      (((f (exp u)).re * (g (exp v)).re : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, hf', hg']
  rw [twistMellinConvolution, twistLogConvolution, convolution_def]
  simp only [ContinuousLinearMap.mul_apply', he, integral_complex_ofReal, Complex.ofReal_re]
  exact integral_nonneg (fun u => mul_nonneg (hf₀ _ (exp_pos _)) (hg₀ _ (exp_pos _)))

def twistMellinKernelProduct (f : ℕ → ℝ → ℂ) : ℕ → ℝ → ℂ
  | 0 => f 0
  | n+1 => twistMellinConvolution (twistMellinKernelProduct f n) (f (n+1))

theorem twistMellinKernelProduct_hasMellin (f : ℕ → ℝ → ℂ) (a : ℕ → ℂ) {s : ℂ} {n : ℕ}
    (h : ∀ j ≤ n, HasMellin (f j) s (a j)) :
    HasMellin (twistMellinKernelProduct f n) s (∏ j ∈ range (n+1), a j) := by
  induction n with
  | zero => simpa [twistMellinKernelProduct] using h 0 le_rfl
  | succ n ih =>
      rw [twistMellinKernelProduct, prod_range_succ]
      exact twistMellinConvolution_hasMellin (ih (fun j hj => h j (hj.trans (Nat.le_succ n))))
        (h (n+1) le_rfl)

def twistComplexKernelFamily (d L : ℕ) (j : ℕ) : ℝ → ℂ :=
  if hj : j < d / 2 then twistGammaKernel (2*π) 1 (twistDiscreteShift d L ⟨j,hj⟩) else 0

def twistInverseMellinKernel (d L e : ℕ) : ℝ → ℂ :=
  let G := twistMellinKernelProduct (twistComplexKernelFamily d L) (d / 2 - 1)
  if d % 2 = 0 then G else twistMellinConvolution G (twistGammaKernel π 2 (e:ℝ))

theorem twistInverseMellinKernel_hasMellin {d : ℕ} (hd : 2 ≤ d) (L e : ℕ)
    {s : ℂ} (hs : 0 < s.re) : HasMellin (twistInverseMellinKernel d L e) s (twistGamma d L e s) := by
  have hD : 0 < d/2 := by omega
  let A (j : ℕ) := if h : j < d / 2 then
    Complex.Gammaℂ (s + (twistDiscreteShift d L ⟨j,h⟩ : ℂ)) else 0
  have hBlock (j : ℕ) (hj : j ≤ d/2-1) : HasMellin (twistComplexKernelFamily d L j) s (A j) := by
    have hj' : j < d/2 := by omega
    simp only [twistComplexKernelFamily, A, dite_eq_left hj']
    exact twistGammaComplexKernel_hasMellin (add_pos_of_pos_of_nonneg hs (twistDiscreteShift_nonneg ..))
  have hG := twistMellinKernelProduct_hasMellin (twistComplexKernelFamily d L) A hBlock
  rw [Nat.sub_add_cancel hD] at hG
  have hprod : (∏ j ∈ range (d / 2), A j) = ∏ j : Fin (d / 2),
      Complex.Gammaℂ (s + (twistDiscreteShift d L j : ℂ)) := by
    rw [← Fin.prod_univ_eq_prod_range]
    exact prod_congr rfl (fun j _ => dite_eq_left j.isLt)
  rw [hprod] at hG
  unfold twistInverseMellinKernel twistGamma
  rcases Nat.mod_two_eq_zero_or_one d with h | h
  · simpa only [h, ite_true, pow_zero, one_mul] using hG
  · simp only [h, one_ne_zero, ite_false, pow_one]
    rw [mul_comm]
    exact twistMellinConvolution_hasMellin hG
      (twistGammaRealKernel_hasMellin (add_pos_of_pos_of_nonneg hs (Nat.cast_nonneg e)))

private theorem twistMellinKernelProduct_real (f : ℕ → ℝ → ℂ) (n : ℕ)
    (hf : ∀ j x, 0 < x → (f j x).im = 0 ∧ 0 ≤ (f j x).re) :
    ∀ x, 0 < x → (twistMellinKernelProduct f n x).im = 0 ∧
      0 ≤ (twistMellinKernelProduct f n x).re := by
  induction n with
  | zero => exact hf 0
  | succ n ih =>
      intro x hx
      rw [twistMellinKernelProduct]
      exact ⟨twistMellinConvolution_real (fun _ hy => (ih _ hy).1) (fun _ hy => (hf _ _ hy).1) x,
        twistMellinConvolution_real_nonneg (fun _ hy => (ih _ hy).1) (fun _ hy => (hf _ _ hy).1)
          (fun _ hy => (ih _ hy).2) (fun _ hy => (hf _ _ hy).2) x⟩

theorem twistInverseMellinKernel_real (d L e : ℕ) {x : ℝ} (hx : 0 < x) :
    (twistInverseMellinKernel d L e x).im = 0 ∧ 0 ≤ (twistInverseMellinKernel d L e x).re := by
  have hG := twistMellinKernelProduct_real (twistComplexKernelFamily d L) (d/2-1) (by
    intro j y hy
    unfold twistComplexKernelFamily
    split
    · exact ⟨Complex.ofReal_im _, by rw [twistGammaKernel, Complex.ofReal_re]; positivity⟩
    · simp)
  unfold twistInverseMellinKernel
  split
  · exact hG x hx
  · have hR (y : ℝ) (hy : 0 < y) : (twistGammaKernel π 2 (e:ℝ) y).im = 0 ∧
        0 ≤ (twistGammaKernel π 2 (e:ℝ) y).re :=
      ⟨Complex.ofReal_im _, by rw [twistGammaKernel, Complex.ofReal_re]; positivity⟩
    exact ⟨twistMellinConvolution_real (fun _ hy => (hG _ hy).1) (fun _ hy => (hR _ hy).1) x,
      twistMellinConvolution_real_nonneg (fun _ hy => (hG _ hy).1) (fun _ hy => (hR _ hy).1)
        (fun _ hy => (hG _ hy).2) (fun _ hy => (hR _ hy).2) x⟩

def twistGammaProfile (d L e : ℕ) (x : ℝ) : ℝ := (twistInverseMellinKernel d L e x).re

theorem twistGammaProfile_nonneg (d L e : ℕ) {x : ℝ} (hx : 0 < x) :
    0 ≤ twistGammaProfile d L e x := (twistInverseMellinKernel_real d L e hx).2

theorem twistGammaProfile_measurable (d L e : ℕ) : Measurable (twistGammaProfile d L e) := by
  have hkernel (c k μ : ℝ) : Measurable (twistGammaKernel c k μ) := by
    unfold twistGammaKernel
    exact Complex.continuous_ofReal.measurable.comp
      ((measurable_const.mul (measurable_id.pow_const _)).mul
        (Real.continuous_exp.measurable.comp ((measurable_id.pow_const _).const_mul _)))
  have hconv {f g : ℝ → ℂ} (hf : Measurable f) (hg : Measurable g) :
      Measurable (twistMellinConvolution f g) := by
    unfold twistMellinConvolution twistLogConvolution convolution
    have hi : Measurable (fun p : ℝ × ℝ => f (exp p.2) * g (exp (p.1-p.2))) :=
      (hf.comp (continuous_exp.measurable.comp measurable_snd)).mul
        (hg.comp (continuous_exp.measurable.comp (measurable_fst.sub measurable_snd)))
    simp only [ContinuousLinearMap.mul_apply']
    have hh := (hi.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ))).measurable
    exact hh.comp Real.measurable_log
  have hfamily (j : ℕ) : Measurable (twistComplexKernelFamily d L j) := by
    unfold twistComplexKernelFamily
    split
    · exact hkernel ..
    · exact measurable_const
  have hprod (n : ℕ) : Measurable (twistMellinKernelProduct (twistComplexKernelFamily d L) n) := by
    induction n with
    | zero => exact hfamily _
    | succ n ih => exact hconv ih (hfamily _)
  apply Complex.continuous_re.measurable.comp
  unfold twistInverseMellinKernel
  split
  · exact hprod _
  · exact hconv (hprod _) (hkernel ..)

theorem twistGammaProfile_hasMellin {d : ℕ} (hd : 2 ≤ d) (L e : ℕ) {s : ℂ} (hs : 0 < s.re) :
    HasMellin (fun x => (twistGammaProfile d L e x : ℂ)) s (twistGamma d L e s) := by
  apply twist_hasMellin_congr (twistInverseMellinKernel_hasMellin hd L e hs)
  intro x hx
  apply Complex.ext <;> simp [twistGammaProfile, (twistInverseMellinKernel_real d L e hx).1]

end Selberg
