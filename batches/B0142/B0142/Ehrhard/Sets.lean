module

public import B0142.Ehrhard.Functional
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Topology.MetricSpace.HausdorffDistance

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory Real Set Filter Topology Metric

theorem infDist_add_le {E : Type*} [NormedAddCommGroup E] [Module ℝ E] [NormSMulClass ℝ E]
    {θ μ : ℝ} (hθ : 0 ≤ θ) (hμ : 0 ≤ μ) {K L M : Set E} (hK : K.Nonempty) (hL : L.Nonempty)
    (hsub : ∀ x ∈ K, ∀ y ∈ L, θ • x + μ • y ∈ M) (x y : E) :
    infDist (θ • x + μ • y) M ≤ θ * infDist x K + μ * infDist y L := by
  refine le_of_forall_pos_lt_add fun ε' hε' ↦ ?_
  obtain ⟨ε, hε⟩ : ∃ ε, ε = ε' / (θ + μ + 1) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; positivity
  have he2 : (θ + μ) * ε = ε' - ε := by
    rw [hε]
    field_simp
    ring
  obtain ⟨k, hk, hdk⟩ := (infDist_lt_iff hK).1 (lt_add_of_pos_right (infDist x K) hε0)
  obtain ⟨l, hl, hdl⟩ := (infDist_lt_iff hL).1 (lt_add_of_pos_right (infDist y L) hε0)
  have h1 := infDist_le_dist_of_mem (x := θ • x + μ • y) (hsub k hk l hl)
  have h2 : dist (θ • x + μ • y) (θ • k + μ • l) ≤ θ * dist x k + μ * dist y l := by
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
    have : θ • x + μ • y - (θ • k + μ • l) = θ • (x - k) + μ • (y - l) := by
      rw [smul_sub, smul_sub]
      abel
    rw [this]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hθ, Real.norm_of_nonneg hμ]
  have h3 : θ * dist x k + μ * dist y l ≤ θ * (infDist x K + ε) + μ * (infDist y L + ε) := by
    gcongr
  have h4 : θ * (infDist x K + ε) + μ * (infDist y L + ε) =
      θ * infDist x K + μ * infDist y L + (θ + μ) * ε := by ring
  linarith

theorem tendsto_normalCDF_max {E : Type*} [PseudoMetricSpace E] {S : Set E} (hS : IsClosed S)
    (hne : S.Nonempty) {a : ℝ} (ha : 0 < a) (x : E) :
    Tendsto (fun k : ℕ ↦ normalCDF (max ((k + 1 : ℝ) - (k + 1) ^ 2 * infDist x S)
      (-(a * (k + 1))))) atTop (𝓝 (S.indicator 1 x)) := by
  have hc : Tendsto (fun k : ℕ ↦ (k + 1 : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  by_cases hx : x ∈ S
  · rw [indicator_of_mem hx, Pi.one_apply, infDist_zero_of_mem hx]
    have : ∀ k : ℕ, max ((k + 1 : ℝ) - (k + 1) ^ 2 * 0) (-(a * (k + 1))) = k + 1 := by
      intro k
      rw [mul_zero, sub_zero]
      refine max_eq_left ?_
      have : (0 : ℝ) ≤ k + 1 := by positivity
      nlinarith
    simp only [this]
    exact tendsto_normalCDF_atTop.comp hc
  · rw [indicator_of_notMem hx]
    have hd : 0 < infDist x S :=
      (infDist_pos_iff_notMem_closure hne).1 (by rwa [hS.closure_eq])
    have h1 : Tendsto (fun k : ℕ ↦ (k + 1 : ℝ) - (k + 1) ^ 2 * infDist x S) atTop atBot := by
      refine tendsto_atBot_mono' atTop ?_ (tendsto_neg_atTop_atBot.comp hc)
      filter_upwards [hc.eventually_ge_atTop (2 / infDist x S)] with k hk
      have : 2 ≤ (k + 1 : ℝ) * infDist x S := by
        rwa [div_le_iff₀ hd] at hk
      have hk0 : (0 : ℝ) ≤ k + 1 := by positivity
      simp only [Function.comp_apply]
      nlinarith
    have h2 : Tendsto (fun k : ℕ ↦ -(a * (k + 1 : ℝ))) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (hc.const_mul_atTop ha)
    have h3 := (tendsto_normalCDF_atBot.comp h1).max (tendsto_normalCDF_atBot.comp h2)
    rw [max_self] at h3
    refine h3.congr fun k ↦ ?_
    simp only [Function.comp_apply]
    exact (strictMono_normalCDF.monotone.map_max).symm

theorem lipschitzWith_max_infDist {E : Type*} [PseudoMetricSpace E] (S : Set E) (c b : ℝ) :
    LipschitzWith (c ^ 2).toNNReal (fun x ↦ max (c - c ^ 2 * infDist x S) b) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, Real.coe_toNNReal _ (sq_nonneg c)]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  have h := (lipschitz_infDist_pt S).dist_le_mul x y
  rw [Real.dist_eq, NNReal.coe_one, one_mul] at h
  have : c - c ^ 2 * infDist x S - (c - c ^ 2 * infDist y S) =
      c ^ 2 * (infDist y S - infDist x S) := by ring
  rw [this, abs_mul, abs_of_nonneg (sq_nonneg c), abs_sub_comm]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg c)

theorem abs_max_infDist_le {E : Type*} [PseudoMetricSpace E] (S : Set E) {c T : ℝ} (hc : 0 ≤ c)
    (hcT : c ≤ T) (x : E) : |max (c - c ^ 2 * infDist x S) (-T)| ≤ T := by
  have hd := infDist_nonneg (x := x) (s := S)
  have : c ^ 2 * infDist x S ≥ 0 := mul_nonneg (sq_nonneg c) hd
  refine abs_le.2 ⟨le_max_right _ _, max_le (by linarith) (by linarith)⟩

theorem ehrhard_closed_pi (n : ℕ) {θ : ℝ} (hθ : θ ∈ Ioo 0 1) {K L M : Set (Fin n → ℝ)}
    (hK : IsClosed K) (hL : IsClosed L) (hM : IsClosed M)
    (hsub : ∀ x ∈ K, ∀ y ∈ L, θ • x + (1 - θ) • y ∈ M)
    (hK01 : (Measure.pi fun _ ↦ gaussianReal 0 1).real K ∈ Ioo 0 1)
    (hL01 : (Measure.pi fun _ ↦ gaussianReal 0 1).real L ∈ Ioo 0 1) :
    normalCDF (θ * normalQuantile ((Measure.pi fun _ ↦ gaussianReal 0 1).real K) +
      (1 - θ) * normalQuantile ((Measure.pi fun _ ↦ gaussianReal 0 1).real L)) ≤
      (Measure.pi fun _ ↦ gaussianReal 0 1).real M := by
  set γ : Measure (Fin n → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1 with hγ
  obtain ⟨hθ0, hθ1⟩ := hθ
  have hμ0 : 0 < 1 - θ := by linarith
  have hKne : K.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    rw [h, measureReal_empty] at hK01
    exact lt_irrefl _ hK01.1
  have hLne : L.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    rw [h, measureReal_empty] at hL01
    exact lt_irrefl _ hL01.1
  have hMne : M.Nonempty := by
    obtain ⟨k, hk⟩ := hKne
    obtain ⟨l, hl⟩ := hLne
    exact ⟨_, hsub k hk l hl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = min θ (1 - θ) := ⟨_, rfl⟩
  have hm0 : 0 < m := by rw [hm]; exact lt_min hθ0 hμ0
  have hmθ : m ≤ θ := by rw [hm]; exact min_le_left _ _
  have hmμ : m ≤ 1 - θ := by rw [hm]; exact min_le_right _ _
  have hm1 : m ≤ 1 := by linarith
  let c : ℕ → ℝ := fun k ↦ k + 1
  let U : Set (Fin n → ℝ) → ℝ → ℕ → (Fin n → ℝ) → ℝ := fun S a k x ↦
    max (c k - c k ^ 2 * infDist x S) (-(a * c k))
  have hU : ∀ S a k, Continuous (U S a k) := fun S a k ↦
    (lipschitzWith_max_infDist S (c k) (-(a * c k))).continuous
  have hlim : ∀ S, IsClosed S → S.Nonempty → ∀ a, 0 < a →
      Tendsto (fun k ↦ ∫ x, normalCDF (U S a k x) ∂γ) atTop (𝓝 (γ.real S)) := by
    intro S hS hne a ha
    rw [← integral_indicator_one hS.measurableSet]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ 1)
      (fun k ↦ (continuous_normalCDF.comp (hU S a k)).aestronglyMeasurable)
      (integrable_const 1) (fun k ↦ ae_of_all _ fun x ↦ ?_)
      (ae_of_all _ fun x ↦ tendsto_normalCDF_max hS hne ha x)
    rw [Real.norm_eq_abs]
    exact abs_normalCDF_le_one _
  have hineq : ∀ k : ℕ, θ * normalQuantile (∫ x, normalCDF (U K (2 / m) k x) ∂γ) +
      (1 - θ) * normalQuantile (∫ x, normalCDF (U L (2 / m) k x) ∂γ) ≤
      normalQuantile (∫ x, normalCDF (U M 1 k x) ∂γ) := by
    intro k
    have hck : 0 < c k := by positivity
    have hT : c k ≤ 2 / m * c k := by
      have : 1 ≤ 2 / m := by rw [le_div_iff₀ hm0]; linarith
      nlinarith
    have hT1 : c k ≤ 1 * c k := by linarith
    refine ehrhard_functional_pi n ⟨hθ0, hθ1⟩ (2 / m * c k) (c k ^ 2).toNNReal _ _ _
      (abs_max_infDist_le K hck.le hT) (abs_max_infDist_le L hck.le hT)
      (fun x ↦ (abs_max_infDist_le M hck.le hT1 x).trans (by linarith))
      (lipschitzWith_max_infDist K _ _) (lipschitzWith_max_infDist L _ _)
      (lipschitzWith_max_infDist M _ _) fun x y ↦ ?_
    have hd := infDist_add_le hθ0.le hμ0.le hKne hLne hsub x y
    have hc2 : 0 ≤ c k ^ 2 := sq_nonneg _
    have hθT : 2 * c k ≤ θ * (2 / m * c k) := by
      have h1 : 1 ≤ θ / m := by rw [le_div_iff₀ hm0]; linarith
      have : θ * (2 / m * c k) = 2 * c k * (θ / m) := by ring
      rw [this]
      nlinarith
    have hμT : 2 * c k ≤ (1 - θ) * (2 / m * c k) := by
      have h1 : 1 ≤ (1 - θ) / m := by rw [le_div_iff₀ hm0]; linarith
      have : (1 - θ) * (2 / m * c k) = 2 * c k * ((1 - θ) / m) := by ring
      rw [this]
      nlinarith
    have hdx := infDist_nonneg (x := x) (s := K)
    have hdy := infDist_nonneg (x := y) (s := L)
    simp only [U]
    rcases le_total (-(2 / m * c k)) (c k - c k ^ 2 * infDist x K) with h1 | h1 <;>
      rcases le_total (-(2 / m * c k)) (c k - c k ^ 2 * infDist y L) with h2 | h2
    · rw [max_eq_left h1, max_eq_left h2]
      refine le_trans ?_ (le_max_left _ _)
      have : c k ^ 2 * infDist (θ • x + (1 - θ) • y) M ≤
          c k ^ 2 * (θ * infDist x K + (1 - θ) * infDist y L) :=
        mul_le_mul_of_nonneg_left hd hc2
      nlinarith
    · rw [max_eq_left h1, max_eq_right h2]
      refine le_trans ?_ (le_max_right _ _)
      have : θ * (c k - c k ^ 2 * infDist x K) ≤ θ * c k := by
        have := mul_nonneg hc2 hdx
        nlinarith
      nlinarith
    · rw [max_eq_right h1, max_eq_left h2]
      refine le_trans ?_ (le_max_right _ _)
      have : (1 - θ) * (c k - c k ^ 2 * infDist y L) ≤ (1 - θ) * c k := by
        have := mul_nonneg hc2 hdy
        nlinarith
      nlinarith
    · rw [max_eq_right h1, max_eq_right h2]
      refine le_trans ?_ (le_max_right _ _)
      nlinarith
  have hmem : ∀ S a k, ∫ x, normalCDF (U S a k x) ∂γ ∈ Ioo 0 1 := by
    intro S a k
    have hb : ∀ x, |U S a k x| ≤ |c k| + |a * c k| := by
      intro x
      simp only [U]
      have hd := infDist_nonneg (x := x) (s := S)
      have : 0 ≤ c k ^ 2 * infDist x S := mul_nonneg (sq_nonneg _) hd
      refine abs_le.2 ⟨?_, max_le ?_ ?_⟩
      · refine le_trans ?_ (le_max_right _ _)
        linarith [le_abs_self (a * c k), abs_nonneg (c k)]
      · linarith [le_abs_self (c k), abs_nonneg (a * c k)]
      · linarith [neg_abs_le (a * c k), abs_nonneg (c k), le_abs_self (-(a * c k)),
          abs_neg (a * c k)]
    exact mem_Ioo_of_mem_Icc_normalCDF (integral_normalCDF_mem_Icc (hU S a k).measurable hb)
  have hlimL : Tendsto (fun k ↦ normalCDF (θ * normalQuantile
      (∫ x, normalCDF (U K (2 / m) k x) ∂γ) +
      (1 - θ) * normalQuantile (∫ x, normalCDF (U L (2 / m) k x) ∂γ))) atTop
      (𝓝 (normalCDF (θ * normalQuantile (γ.real K) + (1 - θ) * normalQuantile (γ.real L)))) := by
    have h1 := (continuousAt_normalQuantile hK01).tendsto.comp
      (hlim K hK hKne (2 / m) (by positivity))
    have h2 := (continuousAt_normalQuantile hL01).tendsto.comp
      (hlim L hL hLne (2 / m) (by positivity))
    exact continuous_normalCDF.continuousAt.tendsto.comp ((h1.const_mul θ).add (h2.const_mul _))
  refine le_of_tendsto_of_tendsto' hlimL (hlim M hM hMne 1 one_pos) fun k ↦ ?_
  have h := strictMono_normalCDF.monotone (hineq k)
  rwa [normalCDF_normalQuantile (hmem M 1 k)] at h

end B0142
