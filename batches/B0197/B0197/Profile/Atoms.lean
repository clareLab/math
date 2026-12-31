module

public import B0197.Profile.Coordinates
public import B0197.Product.Representation

@[expose] public section

namespace B0197

open Statements MeasureTheory Filter Topology

noncomputable section

variable {k : ℕ}

theorem inner_layerField_layerVector (hk : 0 < k) (j : ℤ) (y : Heis k) (e : HorizontalSpace k)
    (x : Heis k) (e' : HorizontalSpace k) :
    inner ℝ (layerField hk j (layerVector j y e) x) e' = layerKernel j x y e' e := by
  rw [inner_layerField, inner_layerVector_eq_layerKernel]

theorem layerKernel_self_eq_inner_gramOperator (hk : 0 < k) (j : ℤ) (x : Heis k)
    (e e' : HorizontalSpace k) : layerKernel j x x e' e = inner ℝ e' (gramOperator hk e) := by
  rw [inner_gramOperator, inner_layerVector_eq_layerKernel, layerKernel_self, layerKernel_self]

theorem layerField_layerVector_self (hk : 0 < k) (j : ℤ) (y : Heis k) (e : HorizontalSpace k) :
    layerField hk j (layerVector j y e) y = gramOperator hk e :=
  ext_inner_right ℝ fun e' => by
    rw [inner_layerField_layerVector, layerKernel_self_eq_inner_gramOperator, real_inner_comm]

theorem norm_layerVector_eq (j : ℤ) (y : Heis k) (e : HorizontalSpace k) :
    ‖layerVector j y e‖ = ‖layerVector 0 1 e‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (layerVector j y e)), ← real_inner_self_eq_norm_sq,
    inner_layerVector_eq_layerKernel, layerKernel_self, ← layerKernel_self 0 1,
    ← inner_layerVector_eq_layerKernel, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

theorem norm_layerField_layerVector_apply_le (hk : 0 < k) (j : ℤ) (y : Heis k)
    (e : HorizontalSpace k) (x : Heis k) :
    ‖layerField hk j (layerVector j y e) x‖ ≤ layerBound hk * ‖layerVector 0 1 e‖ := by
  refine (norm_zeroAtInfty_apply_le _ x).trans (((layerField hk j).le_opNorm _).trans ?_)
  rw [norm_layerVector_eq]
  exact mul_le_mul_of_nonneg_right (norm_layerField_le hk j) (norm_nonneg _)

theorem apply_layerField_eq_zero (hk : 0 < k) {Λ : StrongDual ℝ (HorizontalFields k)} {j : ℤ}
    (hV : layerTransform hk j Λ = 0) (b : Lp ℝ 2 (volume : Measure (Heis k))) :
    Λ (layerField hk j b) = 0 := by
  rw [← inner_layerTransform, hV, inner_zero_left]

theorem ae_norm_eq_one_of_representation [Fact (0 < k)] {Λ : StrongDual ℝ (HorizontalFields k)}
    {σ : Heis k → HorizontalSpace k} (hσs : StronglyMeasurable σ) (hσ1 : ∀ x, ‖σ x‖ ≤ 1)
    (hrep : ∀ G : HorizontalFields k, Λ G = ∫ x, inner ℝ (σ x) (G x) ∂(variationMeasure Λ)) :
    ∀ᵐ x ∂(variationMeasure Λ), ‖σ x‖ = 1 := by
  set m := variationMeasure Λ
  have hint : Integrable (fun x => ‖σ x‖) m :=
    (integrable_const (1 : ℝ)).mono' hσs.norm.aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hσ1 x)
  have hΛ : ‖Λ‖ ≤ ∫ x, ‖σ x‖ ∂m := by
    refine Λ.opNorm_le_bound (integral_nonneg fun x => norm_nonneg _) fun G => ?_
    rw [hrep, Real.norm_eq_abs, mul_comm, ← integral_const_mul]
    refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
      (ae_of_all _ fun x => abs_nonneg _) (hint.const_mul _) (ae_of_all _ fun x => ?_))
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (norm_zeroAtInfty_apply_le G x) (norm_nonneg _)
  have hm := variationMeasure_real_univ_le Λ
  have h0 : ∫ x, (1 - ‖σ x‖) ∂m = 0 := by
    refine le_antisymm ?_ (integral_nonneg fun x => sub_nonneg.2 (hσ1 x))
    rw [integral_sub (integrable_const _) hint, integral_const, smul_eq_mul, mul_one]
    linarith
  have hae := (integral_eq_zero_iff_of_nonneg (fun x => sub_nonneg.2 (hσ1 x))
    ((integrable_const _).sub hint)).1 h0
  filter_upwards [hae] with x hx
  have : 1 - ‖σ x‖ = 0 := hx
  linarith


theorem tendsto_integral_layerField (hk : 0 < k) {m : Measure (Heis k)} [IsFiniteMeasure m]
    {σ : Heis k → HorizontalSpace k} (hσs : StronglyMeasurable σ) (hσ1 : ∀ x, ‖σ x‖ ≤ 1)
    (j : ℕ → ℤ) (y : Heis k) (e : HorizontalSpace k) {f : Heis k → ℝ}
    (hpt : ∀ x, Tendsto (fun n => layerKernel (j n) x y (σ x) e) atTop (𝓝 (f x))) :
    Tendsto (fun n => ∫ x, inner ℝ (σ x) (layerField hk (j n) (layerVector (j n) y e) x) ∂m)
      atTop (𝓝 (∫ x, f x ∂m)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => layerBound hk * ‖layerVector 0 1 e‖)
    (fun n => hσs.aestronglyMeasurable.inner (map_continuous _).aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
  · rw [Real.norm_eq_abs]
    refine (abs_real_inner_le_norm _ _).trans ?_
    calc ‖σ x‖ * ‖layerField hk (j n) (layerVector (j n) y e) x‖ ≤
          1 * (layerBound hk * ‖layerVector 0 1 e‖) :=
          mul_le_mul (hσ1 x) (norm_layerField_layerVector_apply_le hk _ y e x)
            (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  · refine (hpt x).congr fun n => ?_
    rw [real_inner_comm, inner_layerField_layerVector]

theorem tendsto_scale_natCast : Tendsto (fun n : ℕ => scale (n : ℤ)) atTop (𝓝 0) := by
  refine (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
    (by norm_num)).congr fun n => ?_
  rw [scale, zpow_neg, zpow_natCast, inv_pow]

theorem tendsto_inv_scale_neg_natCast :
    Tendsto (fun n : ℕ => (scale (-(n : ℤ)))⁻¹) atTop (𝓝 0) := by
  refine (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
    (by norm_num)).congr fun n => ?_
  rw [scale, neg_neg, zpow_natCast, inv_pow]

theorem measure_singleton_eq_zero_of_layerTransform (hk : 0 < k) [Fact (0 < k)]
    {Λ : StrongDual ℝ (HorizontalFields k)} (hV : ∀ j, layerTransform hk j Λ = 0) (y : Heis k) :
    variationMeasure Λ {y} = 0 := by
  obtain ⟨σ, hσs, hσ1, hrep⟩ := exists_representation Λ
  set m := variationMeasure Λ
  have hlim : ∀ e : HorizontalSpace k, m.real {y} * inner ℝ (σ y) (gramOperator hk e) = 0 := by
    intro e
    have hpt : ∀ x, Tendsto (fun n : ℕ => layerKernel (n : ℤ) x y (σ x) e) atTop
        (𝓝 (Set.indicator {y} (fun _ => inner ℝ (σ y) (gramOperator hk e)) x)) := fun x => by
      by_cases hx : x = y
      · rw [hx, Set.indicator_of_mem (Set.mem_singleton y)]
        refine tendsto_const_nhds.congr fun n => ?_
        rw [layerKernel_self_eq_inner_gramOperator hk]
      · rw [Set.indicator_of_notMem (show x ∉ ({y} : Set (Heis k)) from hx)]
        have hd : 0 < heisDist x y := by
          rcases (heisDist_nonneg x y).lt_or_eq with h | h
          · exact h
          · exact absurd (eq_of_heisDist_eq_zero hk h.symm) hx
        have hs : Tendsto (fun n : ℕ => scale (n : ℤ) / 4) atTop (𝓝 0) := by
          have h := tendsto_scale_natCast.div_const (4 : ℝ)
          rwa [zero_div] at h
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hs.eventually (gt_mem_nhds hd)] with n hn
        rw [layerKernel_eq_zero hk hn.le]
    have hdom := tendsto_integral_layerField hk (m := m) hσs hσ1 (fun n : ℕ => (n : ℤ)) y e hpt
    rw [integral_indicator_const _ (measurableSet_singleton y), smul_eq_mul] at hdom
    refine tendsto_nhds_unique hdom (tendsto_const_nhds.congr fun n => ?_)
    rw [← hrep]
    exact (apply_layerField_eq_zero hk (hV _) _).symm
  have h1 := hlim (gramInverse hk (σ y))
  rw [gramOperator_gramInverse, real_inner_self_eq_norm_sq] at h1
  by_contra hne
  have hpos : 0 < m.real {y} := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos hne (measure_ne_top m _)
  have hy : ‖σ y‖ = 1 := by
    have hae := ae_norm_eq_one_of_representation hσs hσ1 hrep
    by_contra hc
    exact hne (measure_mono_null (fun x hx => by rw [Set.mem_singleton_iff.1 hx]; exact hc)
      (ae_iff.1 hae))
  rw [hy] at h1
  linarith

theorem integral_inner_eq_zero_of_layerTransform (hk : 0 < k) [Fact (0 < k)]
    {Λ : StrongDual ℝ (HorizontalFields k)} (hV : ∀ j, layerTransform hk j Λ = 0)
    {σ : Heis k → HorizontalSpace k} (hσs : StronglyMeasurable σ) (hσ1 : ∀ x, ‖σ x‖ ≤ 1)
    (hrep : ∀ G : HorizontalFields k, Λ G = ∫ x, inner ℝ (σ x) (G x) ∂(variationMeasure Λ))
    (v : HorizontalSpace k) : ∫ x, inner ℝ (σ x) v ∂(variationMeasure Λ) = 0 := by
  obtain ⟨e, he⟩ : ∃ e, gramOperator hk e = v := ⟨gramInverse hk v, gramOperator_gramInverse hk v⟩
  obtain ⟨y⟩ : Nonempty (Heis k) := ⟨1⟩
  have hpt : ∀ x, Tendsto (fun n : ℕ => layerKernel (-(n : ℤ)) x y (σ x) e) atTop
      (𝓝 (inner ℝ (σ x) v)) := by
    intro x
    obtain ⟨A, hA0, hA⟩ := exists_derivKernel_lipschitz hk ((horizontalEquiv k).symm (σ x))
      ((horizontalEquiv k).symm e)
    have hc : Tendsto (fun n : ℕ => A * ((scale (-(n : ℤ)))⁻¹ * heisDist x y)) atTop (𝓝 0) := by
      have h2 := (tendsto_inv_scale_neg_natCast.mul_const (heisDist x y)).const_mul A
      rwa [zero_mul, mul_zero] at h2
    have hv : ∀ n : ℕ, inner ℝ (σ x) v = layerKernel (-(n : ℤ)) y y (σ x) e := fun n => by
      rw [layerKernel_self_eq_inner_gramOperator hk, he]
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hc ε hε
    refine ⟨N, fun n hn => ?_⟩
    have hb := hN n hn
    rw [Real.dist_eq, sub_zero] at hb
    rw [Real.dist_eq, hv n, layerKernel, layerKernel, inv_mul_cancel, dilation_one]
    refine lt_of_le_of_lt ?_ (lt_of_abs_lt hb)
    refine (hA _ _).trans (le_of_eq ?_)
    rw [← dilation_one (scale (-(n : ℤ)))⁻¹,
      heisDist_dilation hk (inv_pos.2 (scale_pos _)), ← heisDist_eq_one_left]
  have hdom := tendsto_integral_layerField hk (m := variationMeasure Λ) hσs hσ1
    (fun n : ℕ => -(n : ℤ)) y e hpt
  refine tendsto_nhds_unique hdom (tendsto_const_nhds.congr fun n => ?_)
  rw [← hrep]
  exact (apply_layerField_eq_zero hk (hV _) _).symm

end

end B0197
