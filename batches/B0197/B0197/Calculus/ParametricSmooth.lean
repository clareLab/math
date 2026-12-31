module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

@[expose] public section

namespace B0197

open MeasureTheory Set Filter Topology
open scoped ContDiff

noncomputable section

variable {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup A]
  [NormedSpace ℝ A]

theorem natCast_le_infinity (i : ℕ) : (i : WithTop ℕ∞) ≤ ∞ :=
  WithTop.coe_le_coe.2 le_top

theorem hasFTaylorSeriesUpTo_slice {F : E × A → ℝ} (hF : ContDiff ℝ ∞ F) (a : A) :
    HasFTaylorSeriesUpTo ∞ (fun y => F (y, a))
      (fun y i => (iteratedFDeriv ℝ i F (y, a)).compContinuousLinearMap
        fun _ => ContinuousLinearMap.inl ℝ E A) := by
  let g : E →ᴬ[ℝ] E × A :=
    { toFun := fun y => (y, a)
      linear := LinearMap.inl ℝ E A
      map_vadd' := fun p v => by simp
      cont := by fun_prop }
  have h := (hasFTaylorSeriesUpToOn_univ_iff.2 hF.ftaylorSeries).comp_continuousAffineMap g
  rw [Set.preimage_univ] at h
  exact hasFTaylorSeriesUpToOn_univ_iff.1 h

theorem iteratedFDeriv_slice {F : E × A → ℝ} (hF : ContDiff ℝ ∞ F) (a : A) (i : ℕ) (y : E) :
    iteratedFDeriv ℝ i (fun y' => F (y', a)) y =
      (iteratedFDeriv ℝ i F (y, a)).compContinuousLinearMap
        fun _ => ContinuousLinearMap.inl ℝ E A :=
  ((hasFTaylorSeriesUpTo_slice hF a).eq_iteratedFDeriv (natCast_le_infinity i) y).symm

theorem contDiff_slice {F : E × A → ℝ} (hF : ContDiff ℝ ∞ F) (a : A) :
    ContDiff ℝ ∞ fun y => F (y, a) :=
  hF.comp (contDiff_id.prodMk contDiff_const)

theorem iteratedFDeriv_eq_zero_of_eventually {f : E → ℝ} {y : E} (h : ∀ᶠ y' in 𝓝 y, f y' = 0)
    (i : ℕ) : iteratedFDeriv ℝ i f y = 0 := by
  have hy : y ∉ tsupport f := by
    rw [notMem_tsupport_iff_eventuallyEq]
    exact h
  by_contra hne
  exact hy (support_iteratedFDeriv_subset i hne)

theorem smul_id_compContinuousMultilinearMap {i : ℕ} (c : ℝ)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin i => E) ℝ) :
    (c • ContinuousLinearMap.id ℝ ℝ).compContinuousMultilinearMap T = c • T := by
  ext m
  simp

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ A] [MeasurableSpace A] [BorelSpace A]
  {μ : Measure A}

theorem hasFTaylorSeriesUpToOn_integral_mul {F : E × A → ℝ} (hF : ContDiff ℝ ∞ F) {β : A → ℝ}
    (hβ : LocallyIntegrable β μ) {R : ℝ} {K : Set A} (hK : IsCompact K)
    (hFK : ∀ y : E, ‖y‖ < R → ∀ a ∉ K, F (y, a) = 0) :
    HasFTaylorSeriesUpToOn ∞ (fun y => ∫ a, β a * F (y, a) ∂μ)
      (fun y i => ∫ a, β a • ((iteratedFDeriv ℝ i F (y, a)).compContinuousLinearMap
        fun _ => ContinuousLinearMap.inl ℝ E A) ∂μ) (Metric.ball 0 R) := by
  have hcomp : IsCompact (Metric.closedBall (0 : E) R ×ˢ K) :=
    (isCompact_closedBall 0 R).prod hK
  have hM : ∀ i : ℕ, ∃ M : ℝ, ∀ p ∈ Metric.closedBall (0 : E) R ×ˢ K,
      ‖iteratedFDeriv ℝ i F p‖ ≤ M := fun i =>
    hcomp.exists_bound_of_continuousOn
      (hF.continuous_iteratedFDeriv (natCast_le_infinity i)).continuousOn
  choose M hM using hM
  have hzero : ∀ y : E, ‖y‖ < R → ∀ a ∉ K, ∀ i : ℕ, iteratedFDeriv ℝ i F (y, a) = 0 := by
    intro y hy a ha i
    refine iteratedFDeriv_eq_zero_of_eventually ?_ i
    have hopen : IsOpen (Metric.ball (0 : E) R ×ˢ Kᶜ) :=
      Metric.isOpen_ball.prod hK.isClosed.isOpen_compl
    filter_upwards [hopen.mem_nhds ⟨mem_ball_zero_iff.2 hy, ha⟩] with p hp
    exact hFK p.1 (mem_ball_zero_iff.1 hp.1) p.2 hp.2
  have hnorm : ∀ (y : E) (a : A) (i : ℕ),
      ‖β a • ((iteratedFDeriv ℝ i F (y, a)).compContinuousLinearMap
        fun _ => ContinuousLinearMap.inl ℝ E A)‖ ≤ ‖β a‖ * ‖iteratedFDeriv ℝ i F (y, a)‖ := by
    intro y a i
    rw [norm_smul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    calc ‖iteratedFDeriv ℝ i F (y, a)‖ * ∏ _j : Fin i, ‖ContinuousLinearMap.inl ℝ E A‖ ≤
          ‖iteratedFDeriv ℝ i F (y, a)‖ * ∏ _j : Fin i, (1 : ℝ) := by
          refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
            fun _ _ => ContinuousLinearMap.norm_inl_le_one ℝ E A) (norm_nonneg _)
      _ = ‖iteratedFDeriv ℝ i F (y, a)‖ := by simp
  have hcont : ∀ (y : E) (i : ℕ), Continuous fun a : A =>
      (iteratedFDeriv ℝ i F (y, a)).compContinuousLinearMap
        fun _ => ContinuousLinearMap.inl ℝ E A := by
    intro y i
    exact (ContinuousMultilinearMap.compContinuousLinearMapL
      fun _ => ContinuousLinearMap.inl ℝ E A).continuous.comp
      ((hF.continuous_iteratedFDeriv (natCast_le_infinity i)).comp
        (continuous_const.prodMk continuous_id))
  refine hasFTaylorSeriesUpToOn_integral_of_le_bound (bound := fun i a => K.indicator
    (fun a => M i * ‖β a‖) a) Metric.isOpen_ball ?_ ?_ ?_ ?_
  · intro y _ i _
    exact hβ.aestronglyMeasurable.smul (hcont y i).aestronglyMeasurable
  · refine ae_of_all _ fun a y hy i _ => ?_
    have hy' : ‖y‖ < R := mem_ball_zero_iff.1 hy
    by_cases ha : a ∈ K
    · rw [Set.indicator_of_mem ha]
      refine (hnorm y a i).trans ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hM i (y, a) ⟨mem_closedBall_zero_iff.2 hy'.le, ha⟩)
        (norm_nonneg _)
    · rw [Set.indicator_of_notMem ha]
      refine (hnorm y a i).trans ?_
      rw [hzero y hy' a ha i, norm_zero, mul_zero]
  · intro i _
    exact IntegrableOn.integrable_indicator ((hβ.integrableOn_isCompact hK).norm.const_mul (M i))
      hK.measurableSet
  · refine ae_of_all _ fun a => ?_
    have h := ((hasFTaylorSeriesUpTo_slice hF a).hasFTaylorSeriesUpToOn
      (Metric.ball (0 : E) R)).continuousLinearMap_comp (β a • ContinuousLinearMap.id ℝ ℝ)
    have e : ((β a • ContinuousLinearMap.id ℝ ℝ) ∘ fun y => F (y, a)) =
        fun y => β a * F (y, a) := by
      funext y
      simp
    rw [e] at h
    simp only [smul_id_compContinuousMultilinearMap] at h
    exact h

theorem contDiff_integral_mul {F : E × A → ℝ} (hF : ContDiff ℝ ∞ F) {β : A → ℝ}
    (hβ : LocallyIntegrable β μ)
    (hs : ∀ R : ℝ, ∃ K : Set A, IsCompact K ∧ ∀ y : E, ‖y‖ < R → ∀ a ∉ K, F (y, a) = 0) :
    ContDiff ℝ ∞ fun y => ∫ a, β a * F (y, a) ∂μ := by
  refine contDiff_iff_contDiffAt.2 fun y₀ => ?_
  obtain ⟨K, hK, hFK⟩ := hs (‖y₀‖ + 1)
  have h := (hasFTaylorSeriesUpToOn_integral_mul (μ := μ) hF hβ hK hFK).contDiffOn
  exact h.contDiffAt (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (by linarith)))

theorem iteratedFDeriv_integral_mul {F : E × A → ℝ} (hF : ContDiff ℝ ∞ F) {β : A → ℝ}
    (hβ : LocallyIntegrable β μ)
    (hs : ∀ R : ℝ, ∃ K : Set A, IsCompact K ∧ ∀ y : E, ‖y‖ < R → ∀ a ∉ K, F (y, a) = 0)
    (i : ℕ) (y : E) :
    iteratedFDeriv ℝ i (fun y => ∫ a, β a * F (y, a) ∂μ) y =
      ∫ a, β a • iteratedFDeriv ℝ i (fun y' => F (y', a)) y ∂μ := by
  obtain ⟨K, hK, hFK⟩ := hs (‖y‖ + 1)
  have h := hasFTaylorSeriesUpToOn_integral_mul (μ := μ) hF hβ hK hFK
  have hy : y ∈ Metric.ball (0 : E) (‖y‖ + 1) := mem_ball_zero_iff.2 (by linarith)
  rw [← iteratedFDerivWithin_of_isOpen i Metric.isOpen_ball hy,
    ← h.eq_iteratedFDerivWithin_of_uniqueDiffOn (natCast_le_infinity i)
      Metric.isOpen_ball.uniqueDiffOn hy]
  simp only [iteratedFDeriv_slice hF]

theorem norm_iteratedFDeriv_integral_mul_le {F : E × A → ℝ} (hF : ContDiff ℝ ∞ F) {β : A → ℝ}
    (hβ : LocallyIntegrable β μ)
    (hs : ∀ R : ℝ, ∃ K : Set A, IsCompact K ∧ ∀ y : E, ‖y‖ < R → ∀ a ∉ K, F (y, a) = 0)
    (i : ℕ) (y : E) {g : A → ℝ} (hg : Integrable g μ)
    (hle : ∀ a, |β a| * ‖iteratedFDeriv ℝ i (fun y' => F (y', a)) y‖ ≤ g a) :
    ‖iteratedFDeriv ℝ i (fun y => ∫ a, β a * F (y, a) ∂μ) y‖ ≤ ∫ a, g a ∂μ := by
  rw [iteratedFDeriv_integral_mul hF hβ hs i y]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
    (ae_of_all _ fun _ => norm_nonneg _) hg (ae_of_all _ fun a => ?_))
  dsimp only
  rw [norm_smul, Real.norm_eq_abs]
  exact hle a

end

end B0197
