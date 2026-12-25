module

public import SelbergOrthogonality.DensityUpper.ZeroArea
public import SelbergDefinitions.Statement.Basic
public import SelbergOrthogonality.Line

@[expose] public section

noncomputable section
open Real Filter Set Metric MeasureTheory
open scoped ENNReal
namespace Selberg

theorem zeroCount_le_of {g : ℂ → ℂ} {σ T B : ℝ} (hB : 0 ≤ B)
    (h : ∀ S : Finset ℂ, (∀ ρ ∈ S, g ρ = 0 ∧ σ ≤ ρ.re ∧ T ≤ ρ.im ∧ ρ.im ≤ 2 * T) →
      ((∑ ρ ∈ S, analyticOrderNatAt g ρ : ℕ) : ℝ) ≤ B) :
    zeroCount g σ T ≤ B := by
  classical
  unfold zeroCount
  change ∑ᶠ ρ ∈ {ρ : ℂ | g ρ = 0 ∧ σ ≤ ρ.re ∧ T ≤ ρ.im ∧ ρ.im ≤ 2 * T},
    (analyticOrderNatAt g ρ : ℝ) ≤ B
  set s := {ρ : ℂ | g ρ = 0 ∧ σ ≤ ρ.re ∧ T ≤ ρ.im ∧ ρ.im ≤ 2 * T}
  by_cases hfin : (s ∩ Function.support fun ρ => (analyticOrderNatAt g ρ : ℝ)).Finite
  · rw [← finsum_mem_inter_support, finsum_mem_eq_finite_toFinset_sum _ hfin]
    have e : ∑ i ∈ hfin.toFinset, (analyticOrderNatAt g i : ℝ) =
        ((∑ i ∈ hfin.toFinset, analyticOrderNatAt g i : ℕ) : ℝ) := by push_cast; rfl
    rw [e]
    apply h
    intro ρ hρ
    rw [Set.Finite.mem_toFinset] at hρ
    exact hρ.1
  · rw [finsum_mem_eq_zero_of_infinite hfin]
    exact hB

theorem line_eq_mk (x t : ℝ) : line x t = ⟨x, t⟩ := by
  apply Complex.ext <;> simp

theorem volume_le_of_slices {E : Set ℂ} (hE : MeasurableSet E) {u w B : ℝ}
    (hB : 0 ≤ B) (hre : ∀ z ∈ E, u ≤ z.re ∧ z.re ≤ w)
    (hs : ∀ x ∈ Icc u w, volume {t : ℝ | line x t ∈ E} ≤ ENNReal.ofReal B) :
    volume E ≤ ENNReal.ofReal ((w - u) * B) := by
  have hpres := Complex.volume_preserving_equiv_real_prod
  set e := Complex.measurableEquivRealProd
  have hE' : MeasurableSet (e.symm ⁻¹' E) := e.symm.measurable hE
  have h1 : volume E = (volume.prod volume) (e.symm ⁻¹' E) := by
    have he : e ⁻¹' (e.symm ⁻¹' E) = E := by
      ext z
      simp
    rw [← he, hpres.measure_preimage hE'.nullMeasurableSet]
    rfl
  rw [h1, Measure.prod_apply hE']
  have hsl : ∀ x : ℝ, volume (Prod.mk x ⁻¹' (e.symm ⁻¹' E)) ≤
      (Icc u w).indicator (fun _ => ENNReal.ofReal B) x := by
    intro x
    have hset : Prod.mk x ⁻¹' (e.symm ⁻¹' E) = {t : ℝ | line x t ∈ E} := by
      ext t
      simp only [mem_preimage, Set.mem_ofPred_eq, line_eq_mk]
      rfl
    rw [hset]
    by_cases hx : x ∈ Icc u w
    · rw [indicator_of_mem hx]
      exact hs x hx
    · rw [indicator_of_notMem hx]
      have : {t : ℝ | line x t ∈ E} = ∅ := by
        ext t
        simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false]
        intro ht
        have := hre _ ht
        simp only [line_re] at this
        exact hx this
      rw [this, measure_empty]
  calc ∫⁻ x, volume (Prod.mk x ⁻¹' (e.symm ⁻¹' E))
      ≤ ∫⁻ x, (Icc u w).indicator (fun _ => ENNReal.ofReal B) x := lintegral_mono hsl
    _ = ENNReal.ofReal B * volume (Icc u w) := by
        rw [lintegral_indicator measurableSet_Icc, setLIntegral_const]
    _ = ENNReal.ofReal ((w - u) * B) := by
        rw [Real.volume_Icc, ← ENNReal.ofReal_mul hB, mul_comm]

theorem cheb {f : ℝ → ℝ} {a b c I : ℝ} (hab : a ≤ b) (hc : 0 < c)
    (hf : ContinuousOn f (Icc a b)) (hf0 : ∀ t, 0 ≤ f t) (hI : ∫ t in a..b, f t ≤ I) :
    volume {t | t ∈ Ioc a b ∧ c ≤ f t} ≤ ENNReal.ofReal (I / c) := by
  set μ := volume.restrict (Ioc a b)
  have hint : Integrable f μ :=
    (hf.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have h1 := mul_meas_ge_le_integral_of_nonneg (μ := μ) (Eventually.of_forall hf0) hint c
  rw [← intervalIntegral.integral_of_le hab] at h1
  have hset : μ {x | c ≤ f x} = volume {t | t ∈ Ioc a b ∧ c ≤ f t} := by
    rw [Measure.restrict_apply' measurableSet_Ioc]
    congr 1
    ext t
    simp [and_comm]
  have hfin : volume {t | t ∈ Ioc a b ∧ c ≤ f t} ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
      (measure_mono fun t ht => ht.1)
  rw [measureReal_def, hset] at h1
  rw [← ENNReal.ofReal_toReal hfin]
  apply ENNReal.ofReal_le_ofReal
  rw [le_div_iff₀ hc, mul_comm]
  linarith

theorem count_detect {g : ℂ → ℂ} (hg : Differentiable ℂ g) {K₀ : ℝ} (hK₀ : 0 ≤ K₀)
    (hdisc : ∀ t : ℝ, ((∑ᶠ w, MeromorphicOn.divisor g (closedBall ((2 : ℂ) + t * Complex.I) 2) w : ℤ) : ℝ) ≤
      K₀ * Real.log (4 + |t|))
    (hright : ∀ s : ℂ, 1 < s.re → g s ≠ 0)
    {R : ℂ → ℂ} {σ u T r L δ V : ℝ} (hr : 0 < r) (hru : u + 2 * r ≤ σ) (hu : r ≤ u)
    (hT : 4 ≤ T) (hδ : 0 < δ) (hL : 0 ≤ L) (hV : 0 ≤ V)
    (han : AnalyticOnNhd ℂ R {z | 0 < z.im})
    (h1 : ∀ ρ, g ρ = 0 → 1 ≤ ‖R ρ‖)
    (hb : ∀ z : ℂ, u ≤ z.re → z.re ≤ 2 → T / 2 < z.im → z.im ≤ 4 * T → ‖R z‖ ≤ Real.exp L)
    (hvol : volume {z : ℂ | u ≤ z.re ∧ z.re ≤ 2 ∧ T / 2 < z.im ∧ z.im ≤ 4 * T ∧
      Real.exp (-δ) < ‖R z‖} ≤ ENNReal.ofReal V) :
    zeroCount g σ T ≤ K₀ * Real.log (4 + 4 * T) * V / (π * r ^ 2 * δ / (L + δ)) := by
  have hc₀ : 0 < π * r ^ 2 * δ / (L + δ) := by positivity
  have hlog : 0 ≤ Real.log (4 + 4 * T) := Real.log_nonneg (by linarith)
  apply zeroCount_le_of (by positivity)
  intro S hS
  set E := {z : ℂ | u ≤ z.re ∧ z.re ≤ 2 ∧ T / 2 < z.im ∧ z.im ≤ 4 * T ∧
      Real.exp (-δ) < ‖R z‖} with hEdef
  have hE : ∀ z ∈ E, u ≤ z.re ∧ z.re ≤ 2 ∧ |z.im| ≤ 4 * T := by
    intro z hz
    obtain ⟨h1, h2, h3, h4, _⟩ := hz
    refine ⟨h1, h2, ?_⟩
    rw [abs_of_pos (by linarith)]
    exact h4
  have hreg : ∀ ρ ∈ S, ∀ z ∈ closedBall ρ r, u ≤ z.re ∧ z.re ≤ 2 ∧ T / 2 < z.im ∧ z.im ≤ 4 * T := by
    intro ρ hρ z hz
    obtain ⟨hg0, hσ, hT1, hT2⟩ := hS ρ hρ
    have hre1 : ρ.re ≤ 1 := by
      by_contra hc
      exact hright ρ (by linarith) hg0
    rw [mem_closedBall, dist_eq_norm] at hz
    have ha := Complex.abs_re_le_norm (z - ρ)
    have hb' := Complex.abs_im_le_norm (z - ρ)
    rw [Complex.sub_re] at ha
    rw [Complex.sub_im] at hb'
    have ha' := abs_le.mp (ha.trans hz)
    have hb'' := abs_le.mp (hb'.trans hz)
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hS' : ∀ ρ ∈ S, ENNReal.ofReal (π * r ^ 2 * δ / (L + δ)) ≤ volume (ball ρ r ∩ E) := by
    intro ρ hρ
    have hsub : closedBall ρ r ⊆ {z : ℂ | 0 < z.im} := by
      intro z hz
      have := (hreg ρ hρ z hz).2.2.1
      change 0 < z.im
      linarith
    refine (disc_large_measure hr hδ hL (han.mono hsub) (h1 ρ (hS ρ hρ).1) ?_).trans ?_
    · intro z hz
      obtain ⟨a1, a2, a3, a4⟩ := hreg ρ hρ z hz
      exact hb z a1 a2 a3 a4
    · apply measure_mono
      intro z ⟨hz1, hz2⟩
      obtain ⟨a1, a2, a3, a4⟩ := hreg ρ hρ z (ball_subset_closedBall hz1)
      exact ⟨hz1, a1, a2, a3, a4, hz2⟩
  have key := count_area (fun z _ => hg.analyticAt z) hK₀ hdisc S hu E hE hS'
  have key2 : ENNReal.ofReal (((∑ ρ ∈ S, analyticOrderNatAt g ρ : ℕ) : ℝ) * (π * r ^ 2 * δ / (L + δ))) ≤
      ENNReal.ofReal (K₀ * Real.log (4 + 4 * T) * V) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_mul (by positivity)]
    exact key.trans (by gcongr)
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at key2
  rw [le_div_iff₀ hc₀]
  exact key2

end Selberg
