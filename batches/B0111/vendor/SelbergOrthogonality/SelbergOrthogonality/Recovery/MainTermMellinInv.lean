module

public import SelbergOrthogonality.Recovery.MainTermVertical

@[expose] public section

noncomputable section

open MeasureTheory Real Set Filter Asymptotics
open scoped ComplexConjugate Topology FourierTransform

namespace Selberg

theorem cpow_ofReal_pos {y : ℝ} (hy : 0 < y) (w : ℂ) :
    (y : ℂ) ^ w = Complex.exp (Real.log y * w) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne'), ← Complex.ofReal_log hy.le]

theorem rpow_le_add_of_exp_mem {y a b σ : ℝ} (hy : 0 < y) (h1 : a ≤ σ) (h2 : σ ≤ b) :
    y ^ σ ≤ y ^ a + y ^ b := by
  rcases le_or_gt 1 y with hy1 | hy1
  · exact (Real.rpow_le_rpow_of_exponent_le hy1 h2).trans
      (le_add_of_nonneg_left (Real.rpow_nonneg hy.le _))
  · exact (Real.rpow_le_rpow_of_exponent_ge hy hy1.le h1).trans
      (le_add_of_nonneg_right (Real.rpow_nonneg hy.le _))

theorem mellinInv_line (σ : ℝ) (F : ℂ → ℂ) (x : ℝ) :
    mellinInv σ F x = ((1 / (2 * π) : ℝ) : ℂ) * ∫ t : ℝ, F (line σ t) * (x : ℂ) ^ (-line σ t) := by
  simp only [mellinInv, smul_eq_mul, Complex.real_smul]
  congr 1
  congr 1
  ext t
  rw [mul_comm]
  rfl

theorem mellinInv_norm_le {σ x : ℝ} (hx : 0 < x) (F : ℂ → ℂ) :
    ‖mellinInv σ F x‖ ≤ 1 / (2 * π) * (∫ t : ℝ, ‖F (line σ t)‖) * x ^ (-σ) := by
  rw [mellinInv_line, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h := vertical_norm_le' (e := fun t => -line σ t) (r := -σ) (fun t => by simp) hx
    (fun t => F (line σ t))
  calc 1 / (2 * π) * ‖∫ t : ℝ, F (line σ t) * (x : ℂ) ^ (-line σ t)‖
      ≤ 1 / (2 * π) * (x ^ (-σ) * ∫ t : ℝ, ‖F (line σ t)‖) := by gcongr
    _ = _ := by ring

theorem mellinInv_continuousOn {σ : ℝ} {F : ℂ → ℂ} (hF : Integrable fun t : ℝ => F (line σ t)) :
    ContinuousOn (mellinInv σ F) (Ioi 0) := by
  have h := vertical_continuousOn' (e := fun t => -line σ t) (r := -σ)
    (by unfold line; fun_prop) (fun t => by simp) hF
  have heq : mellinInv σ F = fun x : ℝ =>
      ((1 / (2 * π) : ℝ) : ℂ) * ∫ t : ℝ, F (line σ t) * (x : ℂ) ^ (-line σ t) :=
    funext fun x => mellinInv_line σ F x
  rw [heq]
  exact continuousOn_const.mul h

theorem hasMellin_mellinInv {F : ℂ → ℂ} {a b σ : ℝ} (ha : a < σ) (hb : σ < b)
    (hint : ∀ σ' ∈ Icc a b, Integrable fun t : ℝ => F (line σ' t))
    (hshift : ∀ σ' ∈ Icc a b, ∀ x : ℝ, 0 < x → mellinInv σ' F x = mellinInv σ F x)
    (hcont : Continuous fun t : ℝ => F (line σ t)) {s : ℂ} (hs : s.re = σ) :
    HasMellin (mellinInv σ F) s (F s) := by
  have haσ : a ∈ Icc a b := ⟨le_rfl, by linarith⟩
  have hbσ : b ∈ Icc a b := ⟨by linarith, le_rfl⟩
  have hσσ : σ ∈ Icc a b := ⟨ha.le, hb.le⟩
  set Ka := 1 / (2 * π) * ∫ t : ℝ, ‖F (line a t)‖ with hKa
  set Kb := 1 / (2 * π) * ∫ t : ℝ, ‖F (line b t)‖ with hKb
  have hKa0 : 0 ≤ Ka := by rw [hKa]; exact mul_nonneg (by positivity) (integral_nonneg fun _ => norm_nonneg _)
  have hKb0 : 0 ≤ Kb := by rw [hKb]; exact mul_nonneg (by positivity) (integral_nonneg fun _ => norm_nonneg _)
  have hbndA (x : ℝ) (hx : 0 < x) : ‖mellinInv σ F x‖ ≤ Ka * x ^ (-a) := by
    rw [← hshift a haσ x hx]; exact mellinInv_norm_le hx F
  have hbndB (x : ℝ) (hx : 0 < x) : ‖mellinInv σ F x‖ ≤ Kb * x ^ (-b) := by
    rw [← hshift b hbσ x hx]; exact mellinInv_norm_le hx F
  have hcontF := mellinInv_continuousOn (hint σ hσσ)
  have hconv : MellinConvergent (mellinInv σ F) s := by
    refine mellinConvergent_of_isBigO_rpow (a := b) (b := a)
      (hcontF.locallyIntegrableOn measurableSet_Ioi) ?_ (by rw [hs]; exact hb) ?_ (by rw [hs]; exact ha)
    · refine IsBigO.of_bound Kb ?_
      filter_upwards [eventually_gt_atTop 0] with x hx
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hx.le _)]
      exact hbndB x hx
    · refine IsBigO.of_bound Ka ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (le_of_lt hx) _)]
      exact hbndA x hx
  refine ⟨hconv, ?_⟩
  set g : ℝ → ℂ := fun y => F (σ + 2 * π * y * Complex.I) with hg
  have hgline : g = fun y => F (line σ (2 * π * y)) := by
    ext y; simp only [hg, line]; push_cast; ring_nf
  have hgi : Integrable g := by
    rw [hgline]
    exact (hint σ hσσ).comp_mul_left' (by positivity)
  set φ : ℝ → ℂ := fun v => Complex.exp (-(v : ℂ) * σ) * mellinInv σ F (Real.exp (-v)) with hφ
  have hinv (v : ℝ) : 𝓕⁻ g v = φ v := by
    have h := mellinInv_eq_fourierInv σ F (Real.exp_pos (-v))
    rw [Real.log_exp, neg_neg, cpow_ofReal_pos (Real.exp_pos _), Real.log_exp] at h
    show 𝓕⁻ g v = Complex.exp (-(v : ℂ) * σ) * mellinInv σ F (Real.exp (-v))
    rw [h, smul_eq_mul, ← mul_assoc, ← Complex.exp_add,
      show -(v : ℂ) * σ + ((-v : ℝ) : ℂ) * -(σ : ℂ) = 0 by push_cast; ring, Complex.exp_zero, one_mul]
  have hφc : Continuous φ := by
    rw [hφ]
    refine Continuous.mul (by fun_prop) ?_
    exact hcontF.comp_continuous (by fun_prop) fun v => Real.exp_pos _
  set δ := min (σ - a) (b - σ) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (by linarith)
  have hφb (v : ℝ) : ‖φ v‖ ≤ (Ka + Kb) * Real.exp (-(δ * |v|)) := by
    have hx := Real.exp_pos (-v)
    have hpow (r : ℝ) : Real.exp (-v) ^ r = Real.exp (-(v * r)) := by
      rw [← Real.exp_mul]; ring_nf
    have hn : ‖Complex.exp (-(v : ℂ) * σ)‖ = Real.exp (-v) ^ σ := by
      rw [Complex.norm_exp, hpow]; congr 1; simp
    rw [hφ, norm_mul, hn]
    rcases le_or_gt 0 v with hv | hv
    · have h1 := hbndA _ hx
      rw [hpow] at h1
      calc Real.exp (-v) ^ σ * ‖mellinInv σ F (Real.exp (-v))‖
          ≤ Real.exp (-v) ^ σ * (Ka * Real.exp (-(v * -a))) := by gcongr
        _ = Ka * Real.exp (-((σ - a) * v)) := by
            rw [hpow, mul_left_comm, ← Real.exp_add]; congr 2; ring
        _ ≤ Ka * Real.exp (-(δ * |v|)) := by
            rw [abs_of_nonneg hv]
            gcongr
            exact min_le_left _ _
        _ ≤ _ := by gcongr; linarith
    · have h1 := hbndB _ hx
      rw [hpow] at h1
      calc Real.exp (-v) ^ σ * ‖mellinInv σ F (Real.exp (-v))‖
          ≤ Real.exp (-v) ^ σ * (Kb * Real.exp (-(v * -b))) := by gcongr
        _ = Kb * Real.exp (-((b - σ) * -v)) := by
            rw [hpow, mul_left_comm, ← Real.exp_add]; congr 2; ring
        _ ≤ Kb * Real.exp (-(δ * |v|)) := by
            rw [abs_of_neg hv]
            gcongr
            · linarith
            · exact min_le_right _ _
        _ ≤ _ := by gcongr; linarith
  obtain ⟨Cd, hCd, hdecay⟩ := exp_decay_le (p := 0) hδ0
  have hφi : Integrable φ := by
    refine ((integrable_decay.const_mul ((Ka + Kb) * Cd))).mono' hφc.aestronglyMeasurable
      (Eventually.of_forall fun v => (hφb v).trans ?_)
    have := hdecay v
    rw [Real.rpow_zero, one_mul] at this
    calc (Ka + Kb) * Real.exp (-(δ * |v|)) ≤ (Ka + Kb) * (Cd * (1 + |v|) ^ (-2 : ℝ)) := by gcongr
      _ = _ := by ring
  have hFg : Integrable (𝓕 g) := by
    have heq : 𝓕 g = fun ξ => φ (-ξ) := by
      ext ξ
      rw [← hinv, Real.fourierInv_eq_fourier_neg, neg_neg]
    rw [heq]
    exact hφi.comp_neg
  have hgc : ContinuousAt g (s.im / (2 * π)) := by
    rw [hgline]
    exact (hcont.comp (by fun_prop : Continuous fun y : ℝ => 2 * π * y)).continuousAt
  have hfun : (fun u : ℝ => Real.exp (-σ * u) • mellinInv σ F (Real.exp (-u))) = 𝓕⁻ g := by
    ext u
    rw [hinv, hφ]
    simp only [Complex.real_smul]
    congr 1
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  rw [mellin_eq_fourier, hs, hfun, hgi.fourier_fourierInv_eq hFg hgc, hg]
  have harg : (σ : ℂ) + 2 * π * ((s.im / (2 * π) : ℝ) : ℂ) * Complex.I = s := by
    conv_rhs => rw [← Complex.re_add_im s]
    rw [hs]
    push_cast
    field_simp
  simp only [harg]

end Selberg
