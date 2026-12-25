module

public import B0123.BoundaryPhase
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

noncomputable section

namespace B0123

open Complex Filter Topology Metric Set
open scoped ComplexConjugate

def criticalPoint (t : ℝ) : ℂ := (1 / 2 : ℂ) + t * I

theorem criticalPoint_injective : Function.Injective criticalPoint := fun x y e => by
  have := congrArg Complex.im e
  simpa [criticalPoint] using this

def boundaryValue (ℓ : ℂ → ℂ) (t : ℝ) : ℝ :=
  limsup (fun n : ℕ => (ℓ (((1 / 2 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ) + t * I)).im) atTop

theorem criticalPoint_re (t : ℝ) : (criticalPoint t).re = 1 / 2 := by
  simp [criticalPoint]

theorem criticalPoint_sub (t t₁ : ℝ) :
    criticalPoint t - criticalPoint t₁ = ((t - t₁ : ℝ) : ℂ) * I := by
  simp only [criticalPoint]
  push_cast
  ring

theorem dist_criticalPoint (t t₁ : ℝ) :
    dist (criticalPoint t) (criticalPoint t₁) = |t - t₁| := by
  rw [Complex.dist_eq, criticalPoint_sub, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs]

theorem one_sub_conj_criticalPoint (t : ℝ) : 1 - conj (criticalPoint t) = criticalPoint t := by
  apply Complex.ext <;> simp [criticalPoint]
  norm_num

theorem arg_criticalPoint_sub_of_lt {t t₁ : ℝ} (h : t₁ < t) :
    arg (criticalPoint t - criticalPoint t₁) = Real.pi / 2 := by
  rw [criticalPoint_sub, Complex.arg_real_mul _ (sub_pos.mpr h), Complex.arg_I]

theorem arg_criticalPoint_sub_of_gt {t t₁ : ℝ} (h : t < t₁) :
    arg (criticalPoint t - criticalPoint t₁) = -(Real.pi / 2) := by
  rw [criticalPoint_sub, show ((t - t₁ : ℝ) : ℂ) * I = ((t₁ - t : ℝ) : ℂ) * (-I) by
    push_cast; ring, Complex.arg_real_mul _ (sub_pos.mpr h), Complex.arg_neg_I]

theorem criticalPoint_sub_mem_slitPlane {t t₁ : ℝ} (h : t ≠ t₁) :
    criticalPoint t - criticalPoint t₁ ∈ slitPlane := by
  rw [criticalPoint_sub, Complex.mem_slitPlane_iff]
  right
  simpa using sub_ne_zero.mpr h

theorem measurable_boundaryValue {ℓ : ℂ → ℂ} (hℓ : ContinuousOn ℓ {s | 1 / 2 < s.re}) :
    Measurable (boundaryValue ℓ) := by
  refine Measurable.limsup fun n => ?_
  refine Continuous.measurable ?_
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  refine Complex.continuous_im.comp (hℓ.comp_continuous
    (f := fun t : ℝ => (((1 / 2 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ) + t * I)) (by fun_prop) fun t => ?_)
  simp only [mem_ofPred_eq, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
    sub_self, add_zero]
  linarith

theorem boundaryValue_eq_of_tendsto {ℓ : ℂ → ℂ} {t L : ℝ}
    (h : Tendsto (fun x : ℝ => (ℓ (((1 / 2 + x : ℝ) : ℂ) + t * I)).im) (𝓝[>] 0) (𝓝 L)) :
    boundaryValue ℓ t = L := by
  have hx : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => by simp only [mem_Ioi]; positivity⟩
  exact (h.comp hx).limsup_eq

theorem abs_boundaryValue_le {ℓ : ℂ → ℂ} {t M : ℝ}
    (h : ∀ σ : ℝ, 1 / 2 < σ → |(ℓ (σ + t * I)).im| ≤ M) : |boundaryValue ℓ t| ≤ M := by
  have hb : ∀ n : ℕ, |(ℓ (((1 / 2 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ) + t * I)).im| ≤ M := fun n =>
    h _ (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
  rw [abs_le]
  constructor
  · refine le_limsup_of_frequently_le (Frequently.of_forall fun n => (abs_le.mp (hb n)).1) ?_
    exact isBoundedUnder_of ⟨M, fun n => (abs_le.mp (hb n)).2⟩
  · refine limsup_le_of_le ?_ (Eventually.of_forall fun n => (abs_le.mp (hb n)).2)
    exact isCoboundedUnder_le_of_le atTop (x := -M) fun n => (abs_le.mp (hb n)).1

theorem eventually_ne_zero_punctured {F : ℂ → ℂ} (hF : Differentiable ℂ F) {c : ℂ}
    (hc : F c ≠ 0) (z₀ : ℂ) : ∀ᶠ z in 𝓝[≠] z₀, F z ≠ 0 := by
  rcases (hF.analyticAt z₀).eventually_eq_zero_or_eventually_ne_zero with h | h
  · exfalso
    have := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (f := F) (fun w _ => hF.analyticAt w) isPreconnected_univ (mem_univ z₀) h (mem_univ c)
    exact hc this
  · exact h

variable {ℓ A B : ℂ → ℂ}

theorem exists_boundaryValue_local (hℓ : DifferentiableOn ℂ ℓ {s | 1 / 2 < s.re})
    (hA : Differentiable ℂ A) (hB : Differentiable ℂ B)
    (hid : ∀ s : ℂ, 1 / 2 < s.re → A s = cexp (ℓ s) * B s)
    (hB1 : ∀ s : ℂ, 1 < s.re → B s ≠ 0) (t₁ : ℝ) :
    ∃ δ > 0, ∃ lg : ℂ → ℂ, DifferentiableOn ℂ lg (ball (criticalPoint t₁) δ) ∧
      (∀ s ∈ ball (criticalPoint t₁) δ, 1 / 2 < s.re →
        ℓ s = (orderDifference A B (criticalPoint t₁) : ℂ) *
          Complex.log (s - criticalPoint t₁) + lg s) ∧
      (∀ t : ℝ, t ≠ t₁ → |t - t₁| < δ → A (criticalPoint t) ≠ 0 ∧ B (criticalPoint t) ≠ 0) ∧
      ∀ t : ℝ, |t - t₁| < δ → (t ≠ t₁ ∨ orderDifference A B (criticalPoint t₁) = 0) →
        boundaryValue ℓ t = orderDifference A B (criticalPoint t₁) *
          arg (criticalPoint t - criticalPoint t₁) + (lg (criticalPoint t)).im := by
  set ρ := criticalPoint t₁ with hρ
  obtain ⟨δ₁, hδ₁, lg, hlg, heq⟩ := exists_local_log hℓ hA hB hid hB1 ρ (criticalPoint_re t₁)
  have h2B : B 2 ≠ 0 := hB1 2 (by norm_num)
  have h2A : A 2 ≠ 0 := by
    rw [hid 2 (by norm_num)]
    exact mul_ne_zero (Complex.exp_ne_zero _) h2B
  have hAB : Differentiable ℂ fun z => A z * B z := hA.mul hB
  have hev := eventually_ne_zero_punctured hAB (mul_ne_zero h2A h2B) ρ
  obtain ⟨δ₂, hδ₂, hball⟩ := Metric.eventually_nhds_iff_ball.mp (eventually_nhdsWithin_iff.mp hev)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, lg, hlg.mono (ball_subset_ball (min_le_left _ _)),
    fun s hs hsre => heq s (ball_subset_ball (min_le_left _ _) hs) hsre, fun t ht htδ => ?_,
    fun t htδ hor => ?_⟩
  · have hmem : criticalPoint t ∈ ball ρ δ₂ := by
      rw [mem_ball, hρ, dist_criticalPoint]
      exact htδ.trans_le (min_le_right _ _)
    have hne : criticalPoint t ≠ ρ := fun e => ht (by
      have := congrArg Complex.im e
      simpa [criticalPoint, hρ] using this)
    have := hball _ hmem hne
    exact ⟨left_ne_zero_of_mul this, right_ne_zero_of_mul this⟩
  · have hmem : criticalPoint t ∈ ball ρ δ₁ := by
      rw [mem_ball, hρ, dist_criticalPoint]
      exact htδ.trans_le (min_le_left _ _)
    apply boundaryValue_eq_of_tendsto
    have hslit : criticalPoint t - ρ ∈ slitPlane ∨ orderDifference A B ρ = 0 := by
      rcases hor with h | h
      · exact Or.inl (criticalPoint_sub_mem_slitPlane h)
      · exact Or.inr h
    exact tendsto_im_of_local_log hlg heq hmem hslit

theorem div_eq_norm_mul_exp_boundaryValue (hℓ : DifferentiableOn ℂ ℓ {s | 1 / 2 < s.re})
    (hA : Differentiable ℂ A) (hB : Differentiable ℂ B)
    (hid : ∀ s : ℂ, 1 / 2 < s.re → A s = cexp (ℓ s) * B s)
    (hB1 : ∀ s : ℂ, 1 < s.re → B s ≠ 0) {t : ℝ} (hAt : A (criticalPoint t) ≠ 0)
    (hBt : B (criticalPoint t) ≠ 0) :
    A (criticalPoint t) / B (criticalPoint t) =
      (‖A (criticalPoint t) / B (criticalPoint t)‖ : ℂ) * cexp (boundaryValue ℓ t * I) := by
  obtain ⟨δ, hδ, lg, hlg, heq, -, hval⟩ := exists_boundaryValue_local hℓ hA hB hid hB1 t
  set ρ := criticalPoint t with hρ
  have hm : orderDifference A B ρ = 0 := by
    have h1 : analyticOrderNatAt A ρ = 0 := by
      simp [analyticOrderNatAt, (hA.analyticAt ρ).analyticOrderAt_eq_zero.mpr hAt]
    have h2 : analyticOrderNatAt B ρ = 0 := by
      simp [analyticOrderNatAt, (hB.analyticAt ρ).analyticOrderAt_eq_zero.mpr hBt]
    simp [orderDifference, h1, h2]
  have hu : boundaryValue ℓ t = (lg ρ).im := by
    rw [hval t (by simp [hδ]) (Or.inr hm), hm]
    simp [hρ]
  have hρb : ρ ∈ ball ρ δ := mem_ball_self hδ
  have hcont : ContinuousAt (fun z => cexp (lg z) * B z - A z) ρ :=
    (((hlg.continuousOn.continuousAt (isOpen_ball.mem_nhds hρb)).cexp).mul
      hB.continuous.continuousAt).sub hA.continuous.continuousAt
  have hpath : Tendsto (fun x : ℝ => ρ + x) (𝓝[>] 0) (𝓝 ρ) := by
    have : Tendsto (fun x : ℝ => ρ + x) (𝓝 0) (𝓝 (ρ + ((0 : ℝ) : ℂ))) :=
      (continuous_const.add Complex.continuous_ofReal).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  have hzero : ∀ᶠ x : ℝ in 𝓝[>] 0, cexp (lg (ρ + x)) * B (ρ + x) - A (ρ + x) = 0 := by
    filter_upwards [hpath.eventually (isOpen_ball.mem_nhds hρb), self_mem_nhdsWithin]
      with x hx hx0
    have hre : 1 / 2 < (ρ + x).re := by
      simp only [hρ, add_re, criticalPoint_re, ofReal_re]
      linarith [hx0.out]
    have e := heq _ hx hre
    rw [hm] at e
    simp only [Int.cast_zero, zero_mul, zero_add] at e
    rw [hid _ hre, e, sub_self]
  have hlim := (hcont.tendsto.comp hpath)
  have h0 : cexp (lg ρ) * B ρ - A ρ = 0 :=
    tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hzero.mono fun x hx => hx.symm))
  have hexp : A ρ / B ρ = cexp (lg ρ) := by
    rw [div_eq_iff hBt]
    linear_combination -h0
  rw [hexp, hu, Complex.norm_exp]
  conv_lhs => rw [← Complex.re_add_im (lg ρ)]
  rw [Complex.exp_add, ← Complex.ofReal_exp]

end B0123
