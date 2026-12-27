module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

@[expose] public section

namespace B0142

open MeasureTheory Set Filter Topology BoundedContinuousFunction
open scoped ENNReal

theorem integral_le_of_monotone {X : Type*} [MeasurableSpace X] {ν : Measure X} {g : X → ℝ}
    {gs : ℕ → X → ℝ}
    (hgs : ∀ K, Measurable (gs K)) (hg0 : ∀ K x, 0 ≤ gs K x) (hmono : ∀ x, Monotone fun K ↦ gs K x)
    (hlim : ∀ x, Tendsto (fun K ↦ gs K x) atTop (𝓝 (g x))) (hgm : Measurable g)
    (hint : ∀ K, Integrable (gs K) ν) {c : ℝ} (hc : ∀ K, ∫ x, gs K x ∂ν ≤ c) :
    Integrable g ν ∧ ∫ x, g x ∂ν ≤ c := by
  have hgnn : ∀ x, 0 ≤ g x := fun x ↦ ge_of_tendsto' (hlim x) fun K ↦ hg0 K x
  have hc0 : 0 ≤ c := le_trans (integral_nonneg (hg0 0)) (hc 0)
  have hlin : ∀ K, ∫⁻ x, ENNReal.ofReal (gs K x) ∂ν ≤ ENNReal.ofReal c := fun K ↦ by
    rw [← ofReal_integral_eq_lintegral_ofReal (hint K) (ae_of_all _ (hg0 K))]
    exact ENNReal.ofReal_le_ofReal (hc K)
  have hmc := lintegral_tendsto_of_tendsto_of_monotone (μ := ν)
    (f := fun K x ↦ ENNReal.ofReal (gs K x)) (F := fun x ↦ ENNReal.ofReal (g x))
    (fun K ↦ (hgs K).ennreal_ofReal.aemeasurable)
    (ae_of_all _ fun x a b hab ↦ ENNReal.ofReal_le_ofReal (hmono x hab))
    (ae_of_all _ fun x ↦ (ENNReal.continuous_ofReal.tendsto (g x)).comp (hlim x))
  have hle : ∫⁻ x, ENNReal.ofReal (g x) ∂ν ≤ ENNReal.ofReal c := le_of_tendsto' hmc hlin
  have hI : Integrable g ν := by
    refine ⟨hgm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hgnn)]
    exact hle.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hI, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff hc0, ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ hgnn)]
  exact hle

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  {μs : ℕ → ProbabilityMeasure E} {μ : ProbabilityMeasure E}

theorem tendsto_integral_of_bounded (hlim : Tendsto μs atTop (𝓝 μ)) {g : E → ℝ}
    (hg : Continuous g) {C : ℝ} (hC : ∀ x, |g x| ≤ C) :
    Tendsto (fun k ↦ ∫ x, g x ∂(μs k : Measure E)) atTop (𝓝 (∫ x, g x ∂(μ : Measure E))) :=
  ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlim
    (ofNormedAddCommGroup g hg C fun x ↦ by simpa only [Real.norm_eq_abs] using hC x)

theorem integral_le_of_tendsto (hlim : Tendsto μs atTop (𝓝 μ)) {g : E → ℝ} (hg : Continuous g)
    (hg0 : ∀ x, 0 ≤ g x) {c : ℝ}
    (hc : ∀ᶠ k in atTop, Integrable g (μs k : Measure E) ∧ ∫ x, g x ∂(μs k : Measure E) ≤ c) :
    Integrable g (μ : Measure E) ∧ ∫ x, g x ∂(μ : Measure E) ≤ c := by
  have hmin : ∀ L : ℕ, ∫ x, min (g x) L ∂(μ : Measure E) ≤ c := by
    intro L
    have hb : ∀ x, |min (g x) (L : ℝ)| ≤ L := fun x ↦ by
      rw [abs_of_nonneg (le_min (hg0 x) (Nat.cast_nonneg L))]
      exact min_le_right _ _
    have ht := tendsto_integral_of_bounded hlim (by fun_prop) hb
    refine le_of_tendsto ht ?_
    filter_upwards [hc] with k hk
    refine le_trans (integral_mono_of_nonneg (ae_of_all _ fun x ↦ le_min (hg0 x)
      (Nat.cast_nonneg L)) hk.1 (ae_of_all _ fun x ↦ min_le_left _ _)) hk.2
  have hc0 : 0 ≤ c := le_trans (integral_nonneg fun x ↦ le_min (hg0 x) (Nat.cast_nonneg 0))
    (hmin 0)
  have hlin : ∀ L : ℕ, ∫⁻ x, ENNReal.ofReal (min (g x) L) ∂(μ : Measure E) ≤ ENNReal.ofReal c := by
    intro L
    have hi : Integrable (fun x ↦ min (g x) (L : ℝ)) (μ : Measure E) :=
      Integrable.of_bound (by fun_prop) L (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hg0 x) (Nat.cast_nonneg L))]
        exact min_le_right _ _)
    rw [← ofReal_integral_eq_lintegral_ofReal hi
      (ae_of_all _ fun x ↦ le_min (hg0 x) (Nat.cast_nonneg L))]
    exact ENNReal.ofReal_le_ofReal (hmin L)
  have hmono := lintegral_tendsto_of_tendsto_of_monotone (μ := (μ : Measure E))
    (f := fun (L : ℕ) x ↦ ENNReal.ofReal (min (g x) L)) (F := fun x ↦ ENNReal.ofReal (g x))
    (fun L ↦ by fun_prop)
    (ae_of_all _ fun x a b hab ↦
      ENNReal.ofReal_le_ofReal (min_le_min_left _ (by exact_mod_cast hab)))
    (ae_of_all _ fun x ↦ by
      refine (ENNReal.continuous_ofReal.tendsto (g x)).comp ?_
      refine tendsto_atTop_of_eventually_const (i₀ := ⌈g x⌉₊) fun L hL ↦ ?_
      exact min_eq_left ((Nat.le_ceil _).trans (by exact_mod_cast hL)))
  have hle : ∫⁻ x, ENNReal.ofReal (g x) ∂(μ : Measure E) ≤ ENNReal.ofReal c :=
    le_of_tendsto' hmono hlin
  have hI : Integrable g (μ : Measure E) := by
    refine ⟨hg.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hg0)]
    exact hle.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hI, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff hc0, ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ hg0)]
  exact hle

theorem tendsto_integral_of_tail (hlim : Tendsto μs atTop (𝓝 μ)) {g : E → ℝ} (hg : Continuous g)
    (hg0 : ∀ x, 0 ≤ g x) (hint : ∀ k, Integrable g (μs k : Measure E))
    (htail : ∀ ε > 0, ∃ R, ∀ᶠ k in atTop,
      ∫ x, max (g x - R) 0 ∂(μs k : Measure E) ≤ ε) :
    Integrable g (μ : Measure E) ∧
      Tendsto (fun k ↦ ∫ x, g x ∂(μs k : Measure E)) atTop (𝓝 (∫ x, g x ∂(μ : Measure E))) := by
  have hsplit : ∀ (ν : Measure E) [IsProbabilityMeasure ν] (R : ℝ), Integrable g ν →
      Integrable (fun x ↦ min (g x) R) ν ∧ Integrable (fun x ↦ max (g x - R) 0) ν ∧
      ∫ x, g x ∂ν = ∫ x, min (g x) R ∂ν + ∫ x, max (g x - R) 0 ∂ν := by
    intro ν _ R hgi
    have h1 : Integrable (fun x ↦ min (g x) R) ν :=
      Integrable.of_bound (by fun_prop) |R| (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_le]
        constructor
        · exact le_min ((neg_nonpos.2 (abs_nonneg R)).trans (hg0 x)) (neg_abs_le R)
        · exact (min_le_right _ _).trans (le_abs_self R))
    have h2 : Integrable (fun x ↦ max (g x - R) 0) ν :=
      (hgi.add (integrable_const |R|)).mono' (by fun_prop) (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
        simp only [Pi.add_apply]
        exact max_le (by linarith [neg_le_abs R]) (by linarith [hg0 x, abs_nonneg R]))
    refine ⟨h1, h2, ?_⟩
    rw [← integral_add h1 h2]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only
    rcases le_total (g x) R with h | h
    · rw [min_eq_left h, max_eq_right (by linarith)]
      ring
    · rw [min_eq_right h, max_eq_left (by linarith)]
      ring
  have hI : Integrable g (μ : Measure E) := by
    obtain ⟨R, hR⟩ := htail 1 one_pos
    refine (integral_le_of_tendsto hlim hg hg0 (c := |R| + 1) ?_).1
    filter_upwards [hR] with k hk
    refine ⟨hint k, ?_⟩
    obtain ⟨h1, h2, h3⟩ := hsplit _ R (hint k)
    rw [h3]
    have : ∫ x, min (g x) R ∂(μs k : Measure E) ≤ |R| := by
      refine (integral_mono h1 (integrable_const |R|) fun x ↦
        (min_le_right _ _).trans (le_abs_self R)).trans ?_
      simp
    linarith
  refine ⟨hI, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  obtain ⟨R, hR⟩ := htail (ε / 4) (by positivity)
  have hRμ := integral_le_of_tendsto hlim (g := fun x ↦ max (g x - R) 0) (by fun_prop)
    (fun x ↦ le_max_right _ _) (c := ε / 4) (by
      filter_upwards [hR] with k hk
      exact ⟨(hsplit _ R (hint k)).2.1, hk⟩)
  have hb : ∀ x, |min (g x) R| ≤ |R| := fun x ↦ by
    rw [abs_le]
    constructor
    · exact le_min ((neg_nonpos.2 (abs_nonneg R)).trans (hg0 x)) (neg_abs_le R)
    · exact (min_le_right _ _).trans (le_abs_self R)
  have hconv := Metric.tendsto_atTop.1 (tendsto_integral_of_bounded hlim (g := fun x ↦ min (g x) R)
    (by fun_prop) hb) (ε / 4) (by positivity)
  obtain ⟨N₁, hN₁⟩ := hconv
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 hR
  refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
  have hk1 := hN₁ k (le_of_max_le_left hk)
  have hk2 := hN₂ k (le_of_max_le_right hk)
  obtain ⟨-, i2, e1⟩ := hsplit _ R (hint k)
  obtain ⟨-, j2, e2⟩ := hsplit _ R hI
  rw [Real.dist_eq] at hk1 ⊢
  rw [e1, e2]
  have p1 : 0 ≤ ∫ x, max (g x - R) 0 ∂(μs k : Measure E) :=
    integral_nonneg fun x ↦ le_max_right _ _
  have p2 : 0 ≤ ∫ x, max (g x - R) 0 ∂(μ : Measure E) := integral_nonneg fun x ↦ le_max_right _ _
  rw [abs_lt] at hk1 ⊢
  constructor <;> linarith [hRμ.2]

end B0142
