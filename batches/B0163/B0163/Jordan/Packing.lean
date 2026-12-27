module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

namespace B0163

open MeasureTheory Metric Module
open scoped ENNReal

theorem card_le_of_separated_of_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (s : Finset E) {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε)
    (hs : ∀ c ∈ s, ‖c‖ ≤ R) (h : ∀ c ∈ s, ∀ d ∈ s, c ≠ d → ε ≤ ‖c - d‖) :
    (s.card : ℝ) ≤ (1 + 2 * R / ε) ^ finrank ℝ E := by
  borelize E
  let μ : Measure E := Measure.addHaar
  set δ : ℝ := ε / 2 with hδ
  set ρ : ℝ := R + ε / 2 with hρ
  have δpos : 0 < δ := by positivity
  have ρpos : 0 < ρ := by positivity
  set A := ⋃ c ∈ s, ball (c : E) δ with hA
  have D : Set.Pairwise (s : Set E) (Function.onFun Disjoint fun c => ball (c : E) δ) := by
    rintro c hc d hd hcd
    apply ball_disjoint_ball
    rw [dist_eq_norm]
    have := h c hc d hd hcd
    linarith
  have A_subset : A ⊆ ball (0 : E) ρ := by
    refine Set.iUnion₂_subset fun x hx => ?_
    apply ball_subset_ball'
    rw [dist_zero_right]
    have := hs x hx
    linarith
  have I : (s.card : ℝ≥0∞) * ENNReal.ofReal (δ ^ finrank ℝ E) * μ (ball 0 1) ≤
      ENNReal.ofReal (ρ ^ finrank ℝ E) * μ (ball 0 1) :=
    calc (s.card : ℝ≥0∞) * ENNReal.ofReal (δ ^ finrank ℝ E) * μ (ball 0 1) = μ A := by
          rw [hA, measure_biUnion_finset D fun c _ => measurableSet_ball]
          simp only [μ.addHaar_ball_of_pos _ δpos]
          simp only [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ μ (ball (0 : E) ρ) := measure_mono A_subset
      _ = ENNReal.ofReal (ρ ^ finrank ℝ E) * μ (ball 0 1) := by
          simp only [μ.addHaar_ball_of_pos _ ρpos]
  have J : (s.card : ℝ≥0∞) * ENNReal.ofReal (δ ^ finrank ℝ E) ≤
      ENNReal.ofReal (ρ ^ finrank ℝ E) :=
    (ENNReal.mul_le_mul_iff_left (measure_ball_pos _ _ zero_lt_one).ne'
      measure_ball_lt_top.ne).1 I
  have K : (s.card : ℝ) * δ ^ finrank ℝ E ≤ ρ ^ finrank ℝ E := by
    have := ENNReal.toReal_le_of_le_ofReal (pow_nonneg ρpos.le _) J
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (pow_nonneg δpos.le _)] at this
  have e : (1 + 2 * R / ε) ^ finrank ℝ E = ρ ^ finrank ℝ E / δ ^ finrank ℝ E := by
    rw [← div_pow]
    congr 1
    rw [hρ, hδ]
    field_simp
    ring
  rw [e, le_div_iff₀ (pow_pos δpos _)]
  exact K

end B0163
