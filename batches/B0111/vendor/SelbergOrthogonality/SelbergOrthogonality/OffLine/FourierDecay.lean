module

public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import SelbergOrthogonality.OscillationPhaseBounds

@[expose] public section

noncomputable section

open MeasureTheory Real Set Filter

namespace Selberg

theorem iteratedDeriv_phaseUnit (n : ℕ) :
    iteratedDeriv n phaseUnit = fun y => Complex.I^n * phaseUnit y := by
  induction n with
  | zero => funext y; simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext y
    have h : HasDerivAt phaseUnit (Complex.I * phaseUnit y) y := by
      have h₁ := (((hasDerivAt_id' y).ofReal_comp).mul_const Complex.I).cexp
      unfold phaseUnit
      convert h₁ using 1
      push_cast
      ring
    rw [(h.const_mul (Complex.I^n)).deriv, pow_succ]
    ring

theorem contDiff_phaseUnit {N : WithTop ℕ∞} : ContDiff ℝ N phaseUnit := by
  unfold phaseUnit
  exact Complex.contDiff_exp.comp (Complex.ofRealCLM.contDiff.mul contDiff_const)

theorem phaseUnit_norm_one (s : ℝ) : ‖phaseUnit s‖ = 1 := by
  simp [phaseUnit, Complex.norm_exp, Complex.mul_re]

theorem norm_iteratedFDeriv_phaseUnit (i : ℕ) (y : ℝ) :
    ‖iteratedFDeriv ℝ i phaseUnit y‖ = 1 := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_phaseUnit]
  simp [phaseUnit_norm_one]

theorem phase_fourier_decay {A : ℝ → ℝ} (hA : ∀ n : ℕ, ContDiff ℝ n A) {a b : ℝ} (hab : a ≤ b)
    (hsupp : tsupport A ⊆ Ioo a b) (q : ℝ) (n : ℕ) :
    ∃ C : ℝ, ∀ T t : ℝ,
      ‖∫ u in a..b, (A u : ℂ) * phaseUnit (t*u + T*exp (q*u))‖ * |t|^n ≤ C * (1+|T|)^n := by
  have hcs : HasCompactSupport A := IsCompact.of_isClosed_subset isCompact_Icc
    (isClosed_tsupport A) (hsupp.trans Ioo_subset_Icc_self)
  have hM (i : ℕ) : ∃ M : ℝ, ∀ u, ‖iteratedFDeriv ℝ i A u‖ ≤ M :=
    ((hA i).continuous_iteratedFDeriv le_rfl).bounded_above_of_compact_support
      (hcs.iteratedFDeriv i)
  choose M hM using hM
  let E := 1 + exp (|q| * (|a| + |b|))
  let K₀ := (1 + |q|) * E
  have hE : 1 ≤ E := by dsimp [E]; linarith [exp_pos (|q| * (|a| + |b|))]
  have hK₀ : 1 ≤ K₀ := one_le_mul_of_one_le_of_one_le (by linarith [abs_nonneg q]) hE
  let S := ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * |M i| * ((n-i).factorial : ℝ)
  have hS : 0 ≤ S := Finset.sum_nonneg (fun i _ => by positivity)
  let I₀ := ∫ v, |A v|
  have hI₀ : 0 ≤ I₀ := integral_nonneg (fun _ => abs_nonneg _)
  refine ⟨(2*π)^n * (I₀ + ((2*π)^n)⁻¹ * ((b - a) * (S * K₀^n))), fun T t => ?_⟩
  let f₀ : ℝ → ℝ := fun u => T * exp (q*u)
  let G : ℝ → ℂ := fun u => (A u : ℂ) * phaseUnit (f₀ u)
  have hf₀ (N : ℕ) : ContDiff ℝ N f₀ :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have hAc (N : ℕ) : ContDiff ℝ N (fun u => (A u : ℂ)) := Complex.ofRealCLM.contDiff.comp (hA N)
  have hph (N : ℕ) : ContDiff ℝ N (fun u => phaseUnit (f₀ u)) := contDiff_phaseUnit.comp (hf₀ N)
  have hG (N : ℕ) : ContDiff ℝ N G := (hAc N).mul (hph N)
  have hGs : tsupport G ⊆ tsupport A := by
    apply closure_mono
    intro u hu
    change (A u : ℂ) * phaseUnit (f₀ u) ≠ 0 at hu
    intro h0
    apply hu
    rw [h0, Complex.ofReal_zero, zero_mul]
  have hGcs : HasCompactSupport G := hcs.mono' ((subset_tsupport G).trans hGs)
  let D := K₀ * (1+|T|)
  have hD₁ : 1 ≤ D := one_le_mul_of_one_le_of_one_le hK₀ (by linarith [abs_nonneg T])
  have hpt (u : ℝ) : ‖iteratedFDeriv ℝ n G u‖ ≤
      (Icc a b).indicator (fun _ => S * K₀^n * (1+|T|)^n) u := by
    by_cases hu : u ∈ tsupport A
    · have hu' : u ∈ Icc a b := Ioo_subset_Icc_self (hsupp hu)
      rw [indicator_of_mem hu']
      have hf₀d (i : ℕ) (hi : 1 ≤ i) : ‖iteratedFDeriv ℝ i f₀ u‖ ≤ D^i := by
        rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
        have he : iteratedDeriv i f₀ u = T * (q^i * exp (q*u)) := by
          change iteratedDeriv i (fun u => T * exp (q*u)) u = _
          rw [iteratedDeriv_const_mul_field, iteratedDeriv_exp_const_mul]
        rw [he, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_pos (exp_pos _)]
        have hqu : q*u ≤ |q| * (|a| + |b|) := by
          have hu₁ : |u| ≤ |a| + |b| := by
            rw [abs_le]
            constructor <;> cases abs_cases a <;> cases abs_cases b <;> linarith [hu'.1, hu'.2]
          calc q*u ≤ |q*u| := le_abs_self _
            _ = |q| * |u| := abs_mul _ _
            _ ≤ _ := mul_le_mul_of_nonneg_left hu₁ (abs_nonneg _)
        have h1 : exp (q*u) ≤ E^i :=
          (exp_le_exp.mpr hqu).trans ((by dsimp [E]; linarith : exp (|q| * (|a| + |b|)) ≤ E).trans
            (le_self_pow₀ hE (by omega)))
        have h2 : |q|^i ≤ (1+|q|)^i := pow_le_pow_left₀ (abs_nonneg _) (by linarith) i
        have h3 : |T| ≤ (1+|T|)^i := (by linarith : |T| ≤ 1+|T|).trans
          (le_self_pow₀ (by linarith [abs_nonneg T]) (by omega))
        calc |T| * (|q|^i * exp (q*u)) ≤ (1+|T|)^i * ((1+|q|)^i * E^i) :=
              mul_le_mul h3 (mul_le_mul h2 h1 (exp_pos _).le (by positivity)) (by positivity)
                (by positivity)
          _ = D^i := by dsimp [D, K₀]; rw [mul_pow, mul_pow]; ring
      have hphd (j : ℕ) : ‖iteratedFDeriv ℝ j (fun u => phaseUnit (f₀ u)) u‖ ≤
          (j.factorial : ℝ) * D^j := by
        have h := norm_iteratedFDeriv_comp_le (N := j) contDiff_phaseUnit (hf₀ j) le_rfl u
          (C := 1) (D := D) (fun i _ => (norm_iteratedFDeriv_phaseUnit i _).le)
          (fun i hi _ => hf₀d i hi)
        rw [mul_one] at h
        exact h
      have hAd (i : ℕ) : ‖iteratedFDeriv ℝ i (fun u => (A u : ℂ)) u‖ ≤ |M i| := by
        have h := LinearIsometry.norm_iteratedFDeriv_comp_left Complex.ofRealLI
          ((hA i).contDiffAt (x := u)) (i := i) le_rfl
        change ‖iteratedFDeriv ℝ i (Complex.ofRealLI ∘ A) u‖ ≤ _
        rw [h]
        exact (hM i u).trans (le_abs_self _)
      calc ‖iteratedFDeriv ℝ n G u‖ ≤ ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) *
            ‖iteratedFDeriv ℝ i (fun u => (A u : ℂ)) u‖ *
            ‖iteratedFDeriv ℝ (n-i) (fun u => phaseUnit (f₀ u)) u‖ :=
          norm_iteratedFDeriv_mul_le (hAc n) (hph n) u le_rfl
        _ ≤ ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * |M i| *
            (((n-i).factorial : ℝ) * D^n) := by
          apply Finset.sum_le_sum
          intro i hi
          have hDn : D^(n-i) ≤ D^n := pow_le_pow_right₀ hD₁ (Nat.sub_le n i)
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hAd i) (by positivity))
            ((hphd (n-i)).trans (mul_le_mul_of_nonneg_left hDn (by positivity)))
            (norm_nonneg _) (by positivity)
        _ = S * D^n := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ = S * K₀^n * (1+|T|)^n := by dsimp [D]; rw [mul_pow]; ring
    · have hu' : u ∉ tsupport G := fun h => hu (hGs h)
      have h0 : iteratedFDeriv ℝ n G u = 0 :=
        Function.notMem_support.mp (fun h => hu' (support_iteratedFDeriv_subset n h))
      rw [h0, norm_zero]
      exact indicator_nonneg (fun _ _ => by positivity) u
  have hint (k : ℕ) : Integrable (iteratedDeriv k G) := by
    have hc : Continuous (iteratedDeriv k G) := (hG k).continuous_iteratedDeriv k le_rfl
    have hs : HasCompactSupport (iteratedDeriv k G) := by
      have he : iteratedDeriv k G = (fun L => L (fun _ => (1:ℝ))) ∘ iteratedFDeriv ℝ k G := by
        funext u
        exact iteratedDeriv_eq_iteratedFDeriv
      rw [he]
      exact (hGcs.iteratedFDeriv k).comp_left (by simp)
    exact hc.integrable_of_hasCompactSupport hs
  let w := -(t/(2*π))
  have hfour := Real.one_add_pow_mul_norm_fourier_le (hG n) (fun k _ => hint k) w
  have hF : ∫ u in a..b, (A u : ℂ) * phaseUnit (t*u + T*exp (q*u)) = FourierTransform.fourier G w := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    have hH (v : ℝ) : Complex.exp (↑(-2 * π * v * w) * Complex.I) • G v =
        (A v : ℂ) * phaseUnit (t*v + T*exp (q*v)) := by
      have hw : -2 * π * v * w = t*v := by dsimp [w]; field_simp
      rw [hw, smul_eq_mul]
      dsimp [G, f₀]
      unfold phaseUnit
      rw [Complex.ofReal_add, add_mul, Complex.exp_add]
      ring
    simp_rw [hH]
    refine intervalIntegral.integral_eq_integral_of_support_subset ?_
    intro v hv
    have hv' : A v ≠ 0 := by
      intro h0
      apply hv
      simp [h0]
    exact Ioo_subset_Ioc_self (hsupp (subset_tsupport A hv'))
  have hG0 : ∫ v, ‖G v‖ = I₀ := by
    apply integral_congr_ae
    exact ae_of_all _ (fun v => by
      dsimp [G]
      rw [norm_mul, phaseUnit_norm_one, mul_one, Complex.norm_real, Real.norm_eq_abs])
  have hGn : ∫ v, ‖iteratedDeriv n G v‖ ≤ (b - a) * (S * K₀^n * (1+|T|)^n) := by
    have hi : Integrable ((Icc a b).indicator (fun _ => S * K₀^n * (1+|T|)^n)) :=
      (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const measure_Icc_lt_top.ne)
    calc ∫ v, ‖iteratedDeriv n G v‖ = ∫ v, ‖iteratedFDeriv ℝ n G v‖ := by
          simp_rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      _ ≤ ∫ v, (Icc a b).indicator (fun _ => S * K₀^n * (1+|T|)^n) v :=
          integral_mono ((hint n).norm.congr (ae_of_all _ (fun v => by
            simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv]))) hi hpt
      _ = (b - a) * (S * K₀^n * (1+|T|)^n) := by
          rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le hab,
            smul_eq_mul]
  have hT1 : 1 ≤ (1+|T|)^n := one_le_pow₀ (by linarith [abs_nonneg T])
  have hw : |t|^n = (2*π)^n * |w|^n := by
    dsimp [w]
    rw [abs_neg, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2*π), div_pow]
    field_simp
  rw [hF, hw]
  have h2π : 0 < (2*π)^n := by positivity
  have hF0 : 0 ≤ ‖FourierTransform.fourier G w‖ := norm_nonneg _
  calc ‖FourierTransform.fourier G w‖ * ((2*π)^n * |w|^n)
      ≤ (2*π)^n * ((1 + |w|^n) * ‖FourierTransform.fourier G w‖) := by nlinarith
    _ ≤ (2*π)^n * (I₀ + ((2*π)^n)⁻¹ * ((b - a) * (S * K₀^n * (1+|T|)^n))) := by
        rw [← hG0]
        exact mul_le_mul_of_nonneg_left (hfour.trans (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left hGn (by positivity)))) h2π.le
    _ ≤ (2*π)^n * (I₀ * (1+|T|)^n + ((2*π)^n)⁻¹ * ((b - a) * (S * K₀^n)) * (1+|T|)^n) := by
        apply mul_le_mul_of_nonneg_left _ h2π.le
        have : I₀ ≤ I₀ * (1+|T|)^n := le_mul_of_one_le_right hI₀ hT1
        nlinarith
    _ = _ := by ring

end Selberg
