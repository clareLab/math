module

public import B0049.Statements.Main
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

namespace B0049

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

def polyCone {N : ℕ} (u : Fin N → E) : Set E := {x | ∀ j, 0 ≤ ⟪u j, x⟫}

noncomputable def scaledFirstMoment (K : Set E) : E := √(2 * π) • gaussianFirstMoment K

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem isClosed_polyCone {N : ℕ} (u : Fin N → E) : IsClosed (polyCone u) := by
  have : polyCone u = ⋂ j, {x | 0 ≤ ⟪u j, x⟫} := by
    ext x
    simp [polyCone]
  rw [this]
  exact isClosed_iInter fun j ↦ isClosed_le continuous_const (continuous_const.inner continuous_id)

def PolyhedralBound (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Prop :=
  ∀ (N : ℕ) (u : Fin N → E), (∀ j, ‖u j‖ = 1) →
    sin (π * gaussianMass (polyCone u)) ≤ ‖scaledFirstMoment (polyCone u)‖

omit [MeasurableSpace E] [BorelSpace E] in
theorem exists_separating {K : Set E} (hKc : IsClosed K) (hKconv : Convex ℝ K) (hK0 : (0 : E) ∈ K)
    (hKcone : ∀ x ∈ K, ∀ t : ℝ, 0 ≤ t → t • x ∈ K) {x : E} (hx : x ∉ K) :
    ∃ y : E, ‖y‖ = 1 ∧ ⟪y, x⟫ < 0 ∧ ∀ k ∈ K, 0 ≤ ⟪y, k⟫ := by
  obtain ⟨f, u, hfK, hfx⟩ := geometric_hahn_banach_closed_point hKconv hKc hx
  have hu : 0 < u := by simpa using hfK 0 hK0
  have hle : ∀ k ∈ K, f k ≤ 0 := by
    intro k hk
    by_contra h
    push Not at h
    have h1 := hfK ((u / f k + 1) • k) (hKcone k hk _ (by positivity))
    rw [map_smul, smul_eq_mul] at h1
    have h2 : (u / f k + 1) * f k = u + f k := by field_simp
    linarith
  set z := (InnerProductSpace.toDual ℝ E).symm f
  have hz : ∀ v, ⟪z, v⟫ = f v := fun v ↦ InnerProductSpace.toDual_symm_apply
  have hzx : 0 < ⟪z, x⟫ := by
    rw [hz]
    linarith
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, inner_zero_left] at hzx
    exact lt_irrefl _ hzx
  have hn : 0 < ‖z‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hz0)
  refine ⟨-(‖z‖⁻¹ • z), ?_, ?_, ?_⟩
  · rw [norm_neg, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hz0)]
  · rw [inner_neg_left, real_inner_smul_left]
    nlinarith
  · intro k hk
    rw [inner_neg_left, real_inner_smul_left, hz]
    have := hle k hk
    nlinarith

theorem scaledFirstMoment_bound_of_poly (hpoly : PolyhedralBound E) {K : Set E} (hKc : IsClosed K)
    (hKconv : Convex ℝ K) (hKcone : ∀ x ∈ K, ∀ t : ℝ, 0 ≤ t → t • x ∈ K) :
    sin (π * gaussianMass K) ≤ ‖scaledFirstMoment K‖ := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨k₀, hk₀⟩
  · simp [gaussianMass]
  have hK0 : (0 : E) ∈ K := by simpa using hKcone k₀ hk₀ 0 le_rfl
  by_cases hKu : K = univ
  · subst hKu
    simp [gaussianMass]
  obtain ⟨x₀, hx₀⟩ : ∃ x, x ∉ K := by
    by_contra h
    push Not at h
    exact hKu (eq_univ_of_forall h)
  set D := {y : E | ‖y‖ = 1 ∧ ∀ k ∈ K, 0 ≤ ⟪y, k⟫}
  have : Nonempty D := by
    obtain ⟨y, hy1, -, hyK⟩ := exists_separating hKc hKconv hK0 hKcone hx₀
    exact ⟨⟨y, hy1, hyK⟩⟩
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq D
  set KN : ℕ → Set E := fun N ↦ polyCone (fun j : Fin N ↦ ((d j : D) : E))
  have hKN_anti : Antitone KN := fun N M hNM x hx j ↦ hx ⟨j, lt_of_lt_of_le j.2 hNM⟩
  have hKN_meas : ∀ N, MeasurableSet (KN N) := fun N ↦ (isClosed_polyCone _).measurableSet
  have hKsub : ∀ N, K ⊆ KN N := fun N x hx j ↦ (d j).2.2 x hx
  have hinter : ⋂ N, KN N = K := by
    refine subset_antisymm (fun x hx ↦ ?_) (subset_iInter hKsub)
    by_contra hxK
    obtain ⟨y, hy1, hyx, hyK⟩ := exists_separating hKc hKconv hK0 hKcone hxK
    have hδ : 0 < -⟪y, x⟫ / (‖x‖ + 1) := div_pos (by linarith) (by positivity)
    obtain ⟨j, hj⟩ := hd.exists_dist_lt (⟨y, hy1, hyK⟩ : D) hδ
    have hj' : ‖((d j : D) : E) - y‖ < -⟪y, x⟫ / (‖x‖ + 1) := by
      rw [Subtype.dist_eq, dist_comm] at hj
      rw [← dist_eq_norm]
      exact hj
    have h1 : ⟪((d j : D) : E), x⟫ < 0 := by
      have h2 : ⟪((d j : D) : E) - y, x⟫ ≤ ‖((d j : D) : E) - y‖ * ‖x‖ := real_inner_le_norm _ _
      have h3 : ‖((d j : D) : E) - y‖ * ‖x‖ < -⟪y, x⟫ := by
        calc ‖((d j : D) : E) - y‖ * ‖x‖ ≤ ‖((d j : D) : E) - y‖ * (‖x‖ + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
          _ < -⟪y, x⟫ / (‖x‖ + 1) * (‖x‖ + 1) :=
              mul_lt_mul_of_pos_right hj' (by positivity)
          _ = -⟪y, x⟫ := div_mul_cancel₀ _ (by positivity)
      rw [inner_sub_left] at h2
      linarith
    have h4 := (mem_iInter.1 hx (j + 1)) ⟨j, Nat.lt_succ_self j⟩
    simp only at h4
    linarith
  have hmass : Tendsto (fun N ↦ gaussianMass (KN N)) atTop (𝓝 (gaussianMass K)) := by
    have h := tendsto_measure_iInter_atTop (μ := stdGaussian E)
      (fun N ↦ (hKN_meas N).nullMeasurableSet) hKN_anti ⟨0, measure_ne_top _ _⟩
    rw [hinter] at h
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h
  have hid : Integrable (fun x : E ↦ x) (stdGaussian E) :=
    ProbabilityTheory.IsGaussian.integrable_id
  have hmom : Tendsto (fun N ↦ scaledFirstMoment (KN N)) atTop (𝓝 (scaledFirstMoment K)) := by
    unfold scaledFirstMoment gaussianFirstMoment
    refine Tendsto.const_smul ?_ _
    have hI : ∀ N, ∫ x in KN N, x ∂stdGaussian E = ∫ x, (KN N).indicator (fun x ↦ x) x
        ∂stdGaussian E := fun N ↦ (integral_indicator (hKN_meas N)).symm
    simp_rw [hI, ← integral_indicator hKc.measurableSet]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖x‖)
      (fun N ↦ (hid.indicator (hKN_meas N)).aestronglyMeasurable) hid.norm
      (fun N ↦ ae_of_all _ fun x ↦ norm_indicator_le_norm_self _ _) (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ K
    · simp only [indicator_of_mem hx, indicator_of_mem (hKsub _ hx)]
      exact tendsto_const_nhds
    · have : ∃ N, x ∉ KN N := by
        rw [← hinter] at hx
        simpa using hx
      obtain ⟨N₀, hN₀⟩ := this
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N₀] with N hN
      rw [indicator_of_notMem hx, indicator_of_notMem (fun h ↦ hN₀ (hKN_anti hN h))]
  exact le_of_tendsto_of_tendsto' ((continuous_sin.tendsto _).comp (hmass.const_mul π))
    hmom.norm fun N ↦ hpoly N _ fun j ↦ (d j).2.1

end B0049
