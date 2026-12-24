module

public import B0049.Cone.Polyhedral
public import B0084.Gaussian.Positive

@[expose] public section

namespace B0084

open MeasureTheory ProbabilityTheory Real Set Filter Topology B0049
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem eq_halfSpace_of_gaussianMass_eq_half {K : Set E} (hKc : IsClosed K) {v : E}
    (hv : v ≠ 0) (hK : K ⊆ {x | 0 ≤ ⟪v, x⟫}) (hp : gaussianMass K = 1 / 2) :
    K = {x | 0 ≤ ⟪v, x⟫} := by
  have hKm := hKc.measurableSet
  have hKhalf : stdGaussian E K = 1 / 2 := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top (stdGaussian E) K)]
    have h : (stdGaussian E K).toReal = 1 / 2 := hp
    rw [h, ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  have hdiff : stdGaussian E ({x | 0 ≤ ⟪v, x⟫} \ K) = 0 := by
    rw [measure_sdiff hK hKm.nullMeasurableSet (measure_ne_top _ _), stdGaussian_halfSpace hv,
      hKhalf, tsub_self]
  have hopen : {x : E | 0 < ⟪v, x⟫} ⊆ K := by
    intro x hx
    by_contra hxK
    have hU : IsOpen ({x : E | 0 < ⟪v, x⟫} \ K) :=
      (isOpen_lt continuous_const (continuous_const.inner continuous_id)).sdiff hKc
    have h1 := stdGaussian_pos_of_isOpen hU ⟨x, hx, hxK⟩
    exact h1.ne' (measure_mono_null (sdiff_subset_sdiff_left fun y (hy : 0 < ⟪v, y⟫) ↦ hy.le)
      hdiff)
  refine Subset.antisymm hK fun x hx ↦ ?_
  have ht : Tendsto (fun k : ℕ ↦ x + (1 / ((k : ℝ) + 1)) • v) atTop (𝓝 (x + (0 : ℝ) • v)) :=
    tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat.smul_const v)
  rw [zero_smul, add_zero] at ht
  refine hKc.mem_of_tendsto ht (Eventually.of_forall fun k ↦ hopen ?_)
  show 0 < ⟪v, x + (1 / ((k : ℝ) + 1)) • v⟫
  rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have h1 : 0 < 1 / ((k : ℝ) + 1) * ‖v‖ ^ 2 :=
    mul_pos (by positivity) (pow_pos (norm_pos_iff.2 hv) 2)
  have h2 : 0 ≤ ⟪v, x⟫ := hx
  linarith

end B0084
