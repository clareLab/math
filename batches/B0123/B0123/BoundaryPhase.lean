module

public import B0123.EulerFactorLogarithm
public import SelbergOrthogonality.ZeroCount.RvMLocal
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

@[expose] public section

noncomputable section

namespace B0123

open Complex Filter Topology Metric Set

def orderDifference (F₁ F₂ : ℂ → ℂ) (z : ℂ) : ℤ :=
  (analyticOrderNatAt F₁ z : ℤ) - analyticOrderNatAt F₂ z

theorem analyticOrderAt_ne_top_of_ne_zero {F : ℂ → ℂ} (hF : Differentiable ℂ F) {c : ℂ}
    (hc : F c ≠ 0) (z : ℂ) : analyticOrderAt F z ≠ ⊤ :=
  AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected (f := F) (fun w _ => hF.analyticAt w)
    isPreconnected_univ (mem_univ c) (mem_univ z)
    (by rw [(hF.analyticAt c).analyticOrderAt_eq_zero.mpr hc]; exact ENat.zero_ne_top)

theorem exists_eq_pow_mul {F : ℂ → ℂ} (hF : Differentiable ℂ F) {c : ℂ} (hc : F c ≠ 0)
    (z₀ : ℂ) : ∃ q : ℂ → ℂ, AnalyticAt ℂ q z₀ ∧ q z₀ ≠ 0 ∧
      ∀ᶠ z in 𝓝 z₀, F z = (z - z₀) ^ analyticOrderNatAt F z₀ * q z := by
  obtain ⟨q, h1, h2, h3⟩ := ((hF.analyticAt z₀).analyticOrderNatAt_eq_iff
    (analyticOrderAt_ne_top_of_ne_zero hF hc z₀)).mp rfl
  exact ⟨q, h1, h2, by simpa using h3⟩

theorem exists_eq_add_const_of_exp_eq {U : Set ℂ} {L F : ℂ → ℂ} (hU : IsOpen U)
    (hU' : IsPreconnected U) (hL : DifferentiableOn ℂ L U) (hF : DifferentiableOn ℂ F U)
    (he : ∀ z ∈ U, cexp (L z) = cexp (F z)) {z₀ : ℂ} (hz₀ : z₀ ∈ U) :
    ∀ z ∈ U, L z = F z + (L z₀ - F z₀) := by
  have h1 : cexp (L z₀ - F z₀) = 1 := by
    rw [Complex.exp_sub, he z₀ hz₀, div_self (Complex.exp_ne_zero _)]
  exact eqOn_of_exp_eq hU hU' hL (hF.add_const _) (fun z hz => by
    rw [Complex.exp_add, h1, mul_one, he z hz]) hz₀ (by ring)

theorem exists_local_log {ℓ F₁ F₂ : ℂ → ℂ} (hℓ : DifferentiableOn ℂ ℓ {s | 1 / 2 < s.re})
    (hF₁ : Differentiable ℂ F₁) (hF₂ : Differentiable ℂ F₂)
    (hid : ∀ s : ℂ, 1 / 2 < s.re → F₁ s = cexp (ℓ s) * F₂ s)
    (hF₂1 : ∀ s : ℂ, 1 < s.re → F₂ s ≠ 0) (ρ : ℂ) (hρ : ρ.re = 1 / 2) :
    ∃ δ > 0, ∃ lg : ℂ → ℂ, DifferentiableOn ℂ lg (ball ρ δ) ∧ ∀ s ∈ ball ρ δ, 1 / 2 < s.re →
      ℓ s = (orderDifference F₁ F₂ ρ : ℂ) * Complex.log (s - ρ) + lg s := by
  have h2 : F₂ 2 ≠ 0 := hF₂1 2 (by norm_num)
  have h1 : F₁ 2 ≠ 0 := by
    rw [hid 2 (by norm_num)]
    exact mul_ne_zero (Complex.exp_ne_zero _) h2
  obtain ⟨q₁, hq₁a, hq₁0, hq₁e⟩ := exists_eq_pow_mul hF₁ h1 ρ
  obtain ⟨q₂, hq₂a, hq₂0, hq₂e⟩ := exists_eq_pow_mul hF₂ h2 ρ
  set n₁ := analyticOrderNatAt F₁ ρ with hn₁
  set n₂ := analyticOrderNatAt F₂ ρ with hn₂
  set q : ℂ → ℂ := fun z => q₁ z / q₂ z with hq
  have hqa : AnalyticAt ℂ q ρ := hq₁a.div hq₂a hq₂0
  have hq0 : q ρ ≠ 0 := div_ne_zero hq₁0 hq₂0
  have hcont : ContinuousAt (fun z => q z / q ρ) ρ := hqa.continuousAt.div_const _
  have hev : ∀ᶠ z in 𝓝 ρ, F₁ z = (z - ρ) ^ n₁ * q₁ z ∧ F₂ z = (z - ρ) ^ n₂ * q₂ z ∧
      AnalyticAt ℂ q₁ z ∧ AnalyticAt ℂ q₂ z ∧ q₂ z ≠ 0 ∧ q z / q ρ ∈ ball (1 : ℂ) 1 := by
    have hb : ∀ᶠ z in 𝓝 ρ, q z / q ρ ∈ ball (1 : ℂ) 1 := by
      have := hcont.eventually (ball_mem_nhds (q ρ / q ρ) one_pos)
      rwa [div_self hq0] at this
    filter_upwards [hq₁e, hq₂e, hq₁a.eventually_analyticAt, hq₂a.eventually_analyticAt,
      hq₂a.continuousAt.eventually_ne hq₂0, hb] with z e1 e2 e3 e4 e5 e6
    exact ⟨e1, e2, e3, e4, e5, e6⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
  have hslit : ∀ z ∈ ball ρ δ, q z / q ρ ∈ slitPlane := by
    intro z hz
    have h := (hball z hz).2.2.2.2.2
    rw [mem_ball, dist_eq_norm] at h
    have h3 := (abs_le.mp (Complex.abs_re_le_norm (q z / q ρ - 1))).1
    rw [Complex.sub_re, Complex.one_re] at h3
    exact Or.inl (by linarith)
  set lg₀ : ℂ → ℂ := fun z => Complex.log (q ρ) + Complex.log (q z / q ρ) with hlg₀
  have hlg₀d : DifferentiableOn ℂ lg₀ (ball ρ δ) := by
    intro z hz
    have hqz : DifferentiableAt ℂ q z :=
      ((hball z hz).2.2.1.differentiableAt).div ((hball z hz).2.2.2.1.differentiableAt)
        (hball z hz).2.2.2.2.1
    exact ((hqz.div_const _).clog (hslit z hz)).const_add _ |>.differentiableWithinAt
  have hexp₀ : ∀ z ∈ ball ρ δ, cexp (lg₀ z) = q z := by
    intro z hz
    rw [hlg₀]
    simp only
    rw [Complex.exp_add, Complex.exp_log hq0, Complex.exp_log (slitPlane_ne_zero (hslit z hz)),
      mul_div_cancel₀ _ hq0]
  set U := ball ρ δ ∩ {s : ℂ | 1 / 2 < s.re} with hU
  have hUo : IsOpen U := isOpen_ball.inter (isOpen_lt continuous_const continuous_re)
  have hUc : IsPreconnected U :=
    ((convex_ball ρ δ).inter (convex_halfSpace_re_gt (1 / 2))).isPreconnected
  set z₀ : ℂ := ρ + (δ / 2 : ℝ) with hz₀
  have hz₀U : z₀ ∈ U := by
    refine ⟨?_, ?_⟩
    · rw [mem_ball, dist_eq_norm, hz₀, add_sub_cancel_left, norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
      linarith
    · simp only [mem_ofPred_eq, hz₀, add_re, ofReal_re, hρ]
      linarith
  have hsub : ∀ z ∈ U, z - ρ ∈ slitPlane := fun z hz => Or.inl (by
    simp only [sub_re, hρ]
    linarith [hz.2.out])
  set R : ℂ → ℂ := fun z => ((n₁ : ℤ) - n₂ : ℤ) * Complex.log (z - ρ) + lg₀ z with hR
  have hRd : DifferentiableOn ℂ R U := by
    intro z hz
    exact ((((differentiableAt_id.sub_const ρ).clog (hsub z hz)).const_mul _).add
      (hlg₀d.differentiableAt (isOpen_ball.mem_nhds hz.1))).differentiableWithinAt
  have hexpR : ∀ z ∈ U, cexp (ℓ z) = cexp (R z) := by
    intro z hz
    obtain ⟨e1, e2, -, -, e5, -⟩ := hball z hz.1
    have hzρ : z - ρ ≠ 0 := slitPlane_ne_zero (hsub z hz)
    have hF₂z : F₂ z ≠ 0 := by rw [e2]; exact mul_ne_zero (pow_ne_zero _ hzρ) e5
    have hl : cexp (ℓ z) = F₁ z / F₂ z := by
      rw [hid z hz.2, mul_div_cancel_right₀ _ hF₂z]
    rw [hl, hR]
    simp only
    rw [Complex.exp_add, Complex.exp_int_mul, Complex.exp_log hzρ, hexp₀ z hz.1, e1, e2,
      zpow_sub₀ hzρ, zpow_natCast, zpow_natCast, hq]
    field_simp
  have hmain := exists_eq_add_const_of_exp_eq hUo hUc (hℓ.mono fun z hz => hz.2) hRd hexpR hz₀U
  refine ⟨δ, hδ, fun z => lg₀ z + (ℓ z₀ - R z₀), hlg₀d.add_const _, fun s hs hsre => ?_⟩
  rw [hmain s ⟨hs, hsre⟩, hR]
  simp only [orderDifference, ← hn₁, ← hn₂]
  push_cast
  ring

theorem tendsto_im_of_local_log {ℓ lg : ℂ → ℂ} {ρ : ℂ} {δ : ℝ} {m : ℤ}
    (hlg : DifferentiableOn ℂ lg (ball ρ δ))
    (heq : ∀ s ∈ ball ρ δ, 1 / 2 < s.re → ℓ s = m * Complex.log (s - ρ) + lg s) {t : ℝ}
    (ht : ((1 / 2 : ℂ) + t * I) ∈ ball ρ δ)
    (hslit : ((1 / 2 : ℂ) + t * I) - ρ ∈ slitPlane ∨ m = 0) :
    Tendsto (fun x : ℝ => (ℓ (((1 / 2 + x : ℝ) : ℂ) + t * I)).im) (𝓝[>] 0)
      (𝓝 (m * Complex.arg (((1 / 2 : ℂ) + t * I) - ρ) + (lg ((1 / 2 : ℂ) + t * I)).im)) := by
  set s₀ : ℂ := (1 / 2 : ℂ) + t * I with hs₀
  have hpath : Continuous fun x : ℝ => (((1 / 2 + x : ℝ) : ℂ) + t * I) := by fun_prop
  have hpath0 : (((1 / 2 + 0 : ℝ) : ℂ) + t * I) = s₀ := by
    simp [hs₀]
  have hball : ∀ᶠ x in 𝓝[>] (0 : ℝ), (((1 / 2 + x : ℝ) : ℂ) + t * I) ∈ ball ρ δ := by
    have := (hpath.tendsto 0).eventually (isOpen_ball.mem_nhds (by rw [hpath0]; exact ht))
    exact nhdsWithin_le_nhds this
  have hev : ∀ᶠ x in 𝓝[>] (0 : ℝ), (ℓ (((1 / 2 + x : ℝ) : ℂ) + t * I)).im =
      m * Complex.arg ((((1 / 2 + x : ℝ) : ℂ) + t * I) - ρ) +
        (lg (((1 / 2 + x : ℝ) : ℂ) + t * I)).im := by
    filter_upwards [hball, self_mem_nhdsWithin] with x hx hx0
    have hre : 1 / 2 < ((((1 / 2 + x : ℝ) : ℂ) + t * I)).re := by
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero]
      linarith [hx0.out]
    rw [heq _ hx hre, add_im]
    simp only [mul_im, intCast_re, intCast_im, zero_mul, add_zero, Complex.log_im]
  have hp0 : Tendsto (fun x : ℝ => (((1 / 2 + x : ℝ) : ℂ) + t * I)) (𝓝 0) (𝓝 s₀) := by
    have := hpath.tendsto 0
    rwa [hpath0] at this
  have hlgc : Tendsto (fun x : ℝ => (lg (((1 / 2 + x : ℝ) : ℂ) + t * I)).im) (𝓝[>] 0)
      (𝓝 (lg s₀).im) :=
    ((Complex.continuous_im.tendsto _).comp ((hlg.continuousOn.continuousAt
      (isOpen_ball.mem_nhds ht)).tendsto.comp hp0)).mono_left nhdsWithin_le_nhds
  refine Tendsto.congr' (hev.mono fun x hx => hx.symm) ?_
  rcases hslit with hs | hm
  · have harg : Tendsto (fun x : ℝ => Complex.arg ((((1 / 2 + x : ℝ) : ℂ) + t * I) - ρ)) (𝓝 0)
        (𝓝 (Complex.arg (s₀ - ρ))) :=
      (Complex.continuousAt_arg hs).tendsto.comp (hp0.sub_const ρ)
    exact ((harg.mono_left nhdsWithin_le_nhds).const_mul (m : ℝ)).add hlgc
  · subst hm
    simpa using hlgc

end B0123
