module

public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

noncomputable section

open Filter Topology Complex Set

namespace Selberg.Boundary

theorem linePoint_tendsto (h : ℝ) :
    Tendsto (fun σ : ℝ => (σ : ℂ) + h * I) (𝓝[>] 1) (𝓝 (1 + h * I)) := by
  have ht : Tendsto (fun σ : ℝ => (σ : ℂ) + h * I) (𝓝 1) (𝓝 (((1 : ℝ) : ℂ) + h * I)) :=
    (continuous_ofReal.add continuous_const).tendsto 1
  rw [ofReal_one] at ht
  exact ht.mono_left nhdsWithin_le_nhds

theorem linePoint_re_eventually (h : ℝ) :
    ∀ᶠ σ : ℝ in 𝓝[>] 1, 1 < ((σ : ℂ) + h * I).re := by
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  simpa using hσ

theorem logDeriv_pow_mul_re_le {m : ℕ} {u P Q : ℂ} {t : ℝ} (ht : 0 < t) (hu : u = (t : ℂ))
    (hP : P ≠ 0) :
    (-(↑m * u ^ (m - 1) * 1 * P + u ^ m * Q) / (u ^ m * P)).re ≤ ‖Q / P‖ := by
  have hu0 : u ≠ 0 := by
    rw [hu]
    exact_mod_cast ht.ne'
  have he : -(↑m * u ^ (m - 1) * 1 * P + u ^ m * Q) / (u ^ m * P) = -((m : ℂ) / u) - Q / P := by
    cases m with
    | zero => simp [neg_div]
    | succ n =>
      rw [Nat.add_sub_cancel]
      field_simp
      ring
  rw [he, sub_re, neg_re, hu, ← ofReal_natCast, ← ofReal_div, ofReal_re]
  have h1 : 0 ≤ (m : ℝ) / t := div_nonneg (Nat.cast_nonneg m) ht.le
  have h2 : -(Q / P).re ≤ ‖Q / P‖ := (neg_le_abs _).trans (abs_re_le_norm _)
  linarith

theorem not_meromorphic_of_logDeriv {D Dsm Dlg : ℂ → ℂ} {S : Set ℝ} (hS : Dense S)
    (hD : ∀ s : ℂ, 1 < s.re → D s = Dsm s * Dlg s)
    (hsm : ∀ z : ℂ, z.re = 1 → AnalyticAt ℂ Dsm z ∧ ¬ ∀ᶠ s in 𝓝 z, Dsm s = 0)
    (hlg : ∀ s : ℂ, 1 < s.re → Dlg s ≠ 0)
    (hlim : ∀ h ∈ S, Tendsto (fun σ : ℝ => (-deriv Dlg ((σ : ℂ) + h * I) /
      Dlg ((σ : ℂ) + h * I)).re) (𝓝[>] 1) atTop)
    (z : ℂ) (hz : z.re = 1) :
    ¬ ∃ r > 0, ∃ G : ℂ → ℂ, MeromorphicAt G z ∧
      ∀ w ∈ Metric.ball z r, 1 < w.re → G w = D w := by
  rintro ⟨r, hr, G, hG, hGD⟩
  obtain ⟨hza, hzn⟩ := hsm z hz
  obtain ⟨k, φ, hφa, hφ0, hφeq⟩ := hza.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hzn
  have hφne : ∀ᶠ s in 𝓝 z, φ s ≠ 0 := hφa.continuousAt.eventually_ne hφ0
  have hsma : ∀ᶠ s in 𝓝 z, AnalyticAt ℂ Dsm s := hza.eventually_analyticAt
  have hGa := eventually_nhdsWithin_iff.mp hG.eventually_analyticAt
  have hall : ∀ᶠ s in 𝓝 z, s ≠ z → (AnalyticAt ℂ G s ∧ AnalyticAt ℂ Dsm s ∧ Dsm s ≠ 0) := by
    filter_upwards [hGa, hsma, hφne, hφeq] with s h1 h2 h3 h4 hs
    refine ⟨h1 hs, h2, ?_⟩
    rw [h4, smul_eq_mul]
    exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr hs)) h3
  obtain ⟨ρ, hρ, hρs⟩ := Metric.eventually_nhds_iff_ball.mp hall
  set δ := min r ρ with hδdef
  have hδ : 0 < δ := lt_min hr hρ
  obtain ⟨h, hhS, hh⟩ := hS.exists_between (lt_add_of_pos_right z.im (half_pos hδ))
  set w : ℂ := 1 + h * I with hwdef
  have hwz : dist w z < δ := by
    rw [dist_eq_norm]
    have he : w - z = ((h - z.im : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp [hwdef, hz]
    rw [he, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs,
      abs_of_pos (sub_pos.mpr hh.1)]
    linarith [hh.2]
  have hwne : w ≠ z := by
    intro he
    have := congrArg Complex.im he
    simp [hwdef] at this
    linarith [hh.1]
  have hwρ : w ∈ Metric.ball z ρ := Metric.mem_ball.mpr (lt_of_lt_of_le hwz (min_le_right _ _))
  obtain ⟨hGw, hDw, hDw0⟩ := hρs w hwρ hwne
  set H : ℂ → ℂ := fun s => G s / Dsm s with hHdef
  have hHa : AnalyticAt ℂ H w := hGw.div hDw hDw0
  have hopen : IsOpen {t : ℂ | t ∈ Metric.ball z δ ∧ 1 < t.re} :=
    Metric.isOpen_ball.inter (isOpen_lt continuous_const continuous_re)
  have hHeqpt : ∀ t : ℂ, t ∈ Metric.ball z δ → 1 < t.re → H t = Dlg t := by
    intro t ht htr
    have htz : t ≠ z := by
      intro he
      rw [he, hz] at htr
      exact lt_irrefl _ htr
    have htρ : t ∈ Metric.ball z ρ :=
      Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp ht) (min_le_right _ _))
    have htr' : t ∈ Metric.ball z r :=
      Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp ht) (min_le_left _ _))
    have h0 := (hρs t htρ htz).2.2
    simp only [hHdef]
    rw [hGD t htr' htr, hD t htr]
    field_simp
  have hball : ∀ᶠ s in 𝓝 w, s ∈ Metric.ball z δ :=
    Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr hwz)
  have hHnz : ¬ ∀ᶠ s in 𝓝 w, H s = 0 := by
    intro h0
    have ht := linePoint_tendsto h
    obtain ⟨σ, h1, h2, h3⟩ := ((ht.eventually h0).and
      ((ht.eventually hball).and (linePoint_re_eventually h))).exists
    exact hlg _ h3 ((hHeqpt _ h2 h3).symm.trans h1)
  obtain ⟨m, ψ, hψa, hψ0, hψeq⟩ := hHa.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hHnz
  have hq : ContinuousAt (fun s => deriv ψ s / ψ s) w :=
    hψa.deriv.continuousAt.div hψa.continuousAt hψ0
  set B := ‖deriv ψ w / ψ w‖ + 1
  have hqB : ∀ᶠ s in 𝓝 w, ‖deriv ψ s / ψ s‖ ≤ B := by
    have := hq.norm.eventually (gt_mem_nhds (lt_add_one ‖deriv ψ w / ψ w‖))
    filter_upwards [this] with s hs
    exact hs.le
  have hnear : ∀ᶠ s in 𝓝 w, s ∈ Metric.ball z δ ∧ (∀ᶠ t in 𝓝 s, H t = (t - w) ^ m • ψ t) ∧
      AnalyticAt ℂ ψ s ∧ ψ s ≠ 0 ∧ ‖deriv ψ s / ψ s‖ ≤ B := by
    filter_upwards [hball, hψeq.eventually_nhds, hψa.eventually_analyticAt,
      hψa.continuousAt.eventually_ne hψ0, hqB] with s h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  have hev : ∀ᶠ σ : ℝ in 𝓝[>] 1, (-deriv Dlg ((σ : ℂ) + h * I) /
      Dlg ((σ : ℂ) + h * I)).re ≤ B := by
    filter_upwards [(linePoint_tendsto h).eventually hnear, linePoint_re_eventually h,
      self_mem_nhdsWithin] with σ ⟨h1, h2, h3, h4, h5⟩ hre hσ
    set s : ℂ := (σ : ℂ) + h * I with hsdef
    have hloc : Dlg =ᶠ[𝓝 s] fun t => (t - w) ^ m * ψ t := by
      have hU : ∀ᶠ t in 𝓝 s, t ∈ Metric.ball z δ ∧ 1 < t.re := hopen.mem_nhds ⟨h1, hre⟩
      filter_upwards [hU, h2] with t ⟨ht1, ht2⟩ ht3
      rw [← hHeqpt t ht1 ht2, ht3, smul_eq_mul]
    have hder : HasDerivAt (fun t => (t - w) ^ m * ψ t)
        (↑m * (s - w) ^ (m - 1) * 1 * ψ s + (s - w) ^ m * deriv ψ s) s :=
      (((hasDerivAt_id s).sub_const w).fun_pow m).mul h3.differentiableAt.hasDerivAt
    rw [hloc.deriv_eq, hder.deriv, hloc.eq_of_nhds]
    have hsw : s - w = ((σ - 1 : ℝ) : ℂ) := by
      rw [hsdef, hwdef]
      push_cast
      ring
    exact (logDeriv_pow_mul_re_le (sub_pos.mpr hσ) hsw h4).trans h5
  obtain ⟨σ, h1, h2⟩ := (hev.and ((hlim h hhS).eventually (eventually_gt_atTop B))).exists
  exact lt_irrefl _ (h2.trans_le h1)

end Selberg.Boundary
