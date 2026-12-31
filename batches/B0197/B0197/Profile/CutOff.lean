module

public import B0197.Profile.Dichotomy
public import Mathlib.Topology.MetricSpace.HausdorffDistance

@[expose] public section

namespace B0197

open Statements MeasureTheory Filter Topology Metric

noncomputable section

variable {k : ℕ}

def scaleField (θ : Heis k → ℝ) (hθ : Continuous θ) (hθ1 : ∀ z, |θ z| ≤ 1)
    (G : HorizontalFields k) : HorizontalFields k where
  toFun z := θ z • G z
  continuous_toFun := hθ.smul (map_continuous G)
  zero_at_infty' := by
    have h : Tendsto (fun z => ‖G z‖) (cocompact (Heis k)) (𝓝 0) := by
      simpa using (zero_at_infty G).norm
    refine squeeze_zero_norm (fun z => ?_) h
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hθ1 z)

theorem scaleField_apply (θ : Heis k → ℝ) (hθ : Continuous θ) (hθ1 : ∀ z, |θ z| ≤ 1)
    (G : HorizontalFields k) (z : Heis k) : scaleField θ hθ hθ1 G z = θ z • G z := rfl

theorem norm_scaleField_le (θ : Heis k → ℝ) (hθ : Continuous θ) (hθ1 : ∀ z, |θ z| ≤ 1)
    (G : HorizontalFields k) : ‖scaleField θ hθ hθ1 G‖ ≤ ‖G‖ := by
  refine norm_zeroAtInfty_le (norm_nonneg _) fun z => ?_
  rw [scaleField_apply, norm_smul, Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hθ1 z)).trans (norm_zeroAtInfty_apply_le G z)

def clampUnit (s : ℝ) : ℝ := min 1 (max 0 s)

theorem clampUnit_nonneg (s : ℝ) : 0 ≤ clampUnit s := le_min zero_le_one (le_max_left _ _)

theorem clampUnit_le_one (s : ℝ) : clampUnit s ≤ 1 := min_le_left _ _

theorem abs_clampUnit_le (s : ℝ) : |clampUnit s| ≤ 1 := by
  rw [abs_of_nonneg (clampUnit_nonneg s)]
  exact clampUnit_le_one s

theorem continuous_clampUnit : Continuous clampUnit :=
  continuous_const.min (continuous_const.max continuous_id)

theorem clampUnit_eq_zero {s : ℝ} (hs : s ≤ 0) : clampUnit s = 0 := by
  rw [clampUnit, max_eq_left hs, min_eq_right zero_le_one]

theorem clampUnit_eq_one {s : ℝ} (hs : 1 ≤ s) : clampUnit s = 1 := by
  rw [clampUnit, max_eq_right (zero_le_one.trans hs), min_eq_left hs]

theorem continuous_heisDist_one [Fact (0 < k)] : Continuous fun z : Heis k => heisDist 1 z := by
  have h : Continuous fun z : Heis k => dist z 1 := continuous_id.dist continuous_const
  refine h.congr fun z => ?_
  rw [dist_eq_heisDist, heisDist_comm]

theorem exists_compact_norming [Fact (0 < k)] (L : StrongDual ℝ (HorizontalFields k)) {η : ℝ}
    (hη : 0 < η) : ∃ (G : HorizontalFields k) (R : ℝ), 0 ≤ R ∧ ‖G‖ ≤ 1 ∧
      HasCompactSupport G ∧ (∀ z, R < heisDist 1 z → G z = 0) ∧ ‖L‖ - η ≤ L G := by
  obtain ⟨x, hx1, hx⟩ := L.exists_lt_apply_of_lt_opNorm (r := ‖L‖ - η / 2) (by linarith)
  obtain ⟨G₀, hG₀1, hG₀⟩ : ∃ G₀ : HorizontalFields k, ‖G₀‖ ≤ 1 ∧ ‖L‖ - η / 2 ≤ L G₀ := by
    rcases le_or_gt 0 (L x) with h | h
    · refine ⟨x, hx1.le, ?_⟩
      rw [Real.norm_of_nonneg h] at hx
      exact hx.le
    · refine ⟨-x, by rw [norm_neg]; exact hx1.le, ?_⟩
      rw [Real.norm_eq_abs, abs_of_neg h] at hx
      rw [map_neg]
      exact hx.le
  set ε := η / (2 * (‖L‖ + 1))
  have hε : 0 < ε := by positivity
  obtain ⟨R, hR0, hR⟩ := exists_radius_norm_le G₀ hε
  set ρ : Heis k → ℝ := fun z => clampUnit (R + 1 - heisDist 1 z)
  have hρc : Continuous ρ :=
    continuous_clampUnit.comp (continuous_const.sub continuous_heisDist_one)
  set G := scaleField ρ hρc (fun z => abs_clampUnit_le _) G₀
  have hzero : ∀ z, R + 1 < heisDist 1 z → G z = 0 := fun z hz => by
    rw [scaleField_apply, show ρ z = 0 from clampUnit_eq_zero (by linarith), zero_smul]
  refine ⟨G, R + 1, by linarith, (norm_scaleField_le _ _ _ _).trans hG₀1, ?_, hzero, ?_⟩
  · refine HasCompactSupport.intro (isCompact_closedBall (1 : Heis k) (R + 1)) fun z hz => ?_
    refine hzero z ?_
    rw [mem_closedBall, dist_eq_heisDist, heisDist_comm, not_le] at hz
    exact hz
  · have hdiff : ‖G₀ - G‖ ≤ ε := by
      refine norm_zeroAtInfty_le hε.le fun z => ?_
      rw [sub_apply, scaleField_apply]
      rcases le_or_gt (heisDist 1 z) R with h | h
      · rw [show ρ z = 1 from clampUnit_eq_one (by linarith), one_smul, sub_self, norm_zero]
        exact hε.le
      · rw [show G₀ z - ρ z • G₀ z = (1 - ρ z) • G₀ z by rw [sub_smul, one_smul], norm_smul,
          Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 (clampUnit_le_one _))]
        exact (mul_le_of_le_one_left (norm_nonneg _)
          (sub_le_self _ (clampUnit_nonneg _))).trans (hR z h.le)
    have h1 : L G₀ - L G ≤ ‖L‖ * ε := by
      rw [← map_sub]
      exact (le_abs_self _).trans ((L.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left hdiff (norm_nonneg _)))
    have h2 : ‖L‖ * ε ≤ η / 2 := by
      rw [show ‖L‖ * ε = η / 2 * (‖L‖ / (‖L‖ + 1)) by simp only [ε]; field_simp]
      exact mul_le_of_le_one_right (by positivity)
        ((div_le_one (by positivity)).2 (by linarith))
    linarith

end

end B0197
