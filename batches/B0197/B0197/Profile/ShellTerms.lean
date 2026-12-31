module

public import B0197.Profile.ShellPartition

@[expose] public section

namespace B0197

open Statements MeasureTheory Filter Topology Metric

noncomputable section

variable {k : ℕ}

theorem continuous_shellStep : Continuous shellStep :=
  continuous_clampUnit.comp (continuous_const.sub continuous_id)

theorem continuous_shellWeight (r : ℝ) : Continuous (shellWeight r) :=
  (continuous_shellStep.comp (continuous_id.div_const _)).sub
    (continuous_shellStep.comp (continuous_id.div_const _))

theorem continuous_wideWeight (r : ℝ) : Continuous (wideWeight r) :=
  (continuous_shellStep.comp (continuous_id.div_const _)).sub
    (continuous_shellStep.comp ((continuous_const.mul continuous_id).div_const _))

theorem abs_wideWeight_le (r t : ℝ) : |wideWeight r t| ≤ 1 := by
  rw [wideWeight, abs_le]
  constructor <;> linarith [shellStep_le_one (t / (8 * r)), shellStep_nonneg (t / (8 * r)),
    shellStep_le_one (4 * t / r), shellStep_nonneg (4 * t / r)]

theorem norm_smul_sub_smul_le {θ : Heis k → ℝ} {Φ : Heis k → HorizontalSpace k} {x : Heis k}
    {r A L C : ℝ} (hθ1 : ∀ y, |θ y| ≤ 1) (hθ0 : ∀ y, heisDist x y ≤ r → θ y = 0)
    (hθL : ∀ y y', |θ y - θ y'| ≤ L * heisDist y y') (hΦA : ∀ y, ‖Φ y‖ ≤ A)
    (hΦC : ∀ y y', r ≤ heisDist x y → r ≤ heisDist x y' → ‖Φ y - Φ y'‖ ≤ C * heisDist y y')
    (hC : 0 ≤ C) (y y' : Heis k) :
    ‖θ y • Φ y - θ y' • Φ y'‖ ≤ (L * A + C) * heisDist y y' := by
  have hD := heisDist_nonneg y y'
  have hLD : 0 ≤ L * heisDist y y' := (abs_nonneg _).trans (hθL y y')
  have hCD : 0 ≤ C * heisDist y y' := mul_nonneg hC hD
  rcases le_or_gt (heisDist x y) r with hy | hy
  · rw [hθ0 y hy, zero_smul, zero_sub, norm_neg, norm_smul, Real.norm_eq_abs]
    have h1 : |θ y'| ≤ L * heisDist y y' := by
      have := hθL y y'
      rwa [hθ0 y hy, zero_sub, abs_neg] at this
    nlinarith [mul_le_mul h1 (hΦA y') (norm_nonneg _) hLD]
  rcases le_or_gt (heisDist x y') r with hy' | hy'
  · rw [hθ0 y' hy', zero_smul, sub_zero, norm_smul, Real.norm_eq_abs]
    have h1 : |θ y| ≤ L * heisDist y y' := by
      have := hθL y y'
      rwa [hθ0 y' hy', sub_zero] at this
    nlinarith [mul_le_mul h1 (hΦA y) (norm_nonneg _) hLD]
  have e : θ y • Φ y - θ y' • Φ y' = (θ y - θ y') • Φ y + θ y' • (Φ y - Φ y') := by
    rw [sub_smul, smul_sub]
    abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have h1 := mul_le_mul (hθL y y') (hΦA y) (norm_nonneg _) hLD
  have h2 := mul_le_mul (hθ1 y') (hΦC y y' hy.le hy'.le) (norm_nonneg _) zero_le_one
  nlinarith

variable [Fact (0 < k)]

theorem integrable_wideWeight (m : Measure (Heis k)) [IsFiniteMeasure m] (r : ℝ) (x : Heis k) :
    Integrable (fun u => wideWeight r (heisDist x u)) m :=
  Integrable.of_bound ((continuous_wideWeight r).comp
    (continuous_const.dist continuous_id)).aestronglyMeasurable 1 (ae_of_all _ fun u => by
      rw [Real.norm_eq_abs]
      exact abs_wideWeight_le _ _)

theorem continuous_shellCoefficient (m : Measure (Heis k)) [IsFiniteMeasure m] {ε r : ℝ}
    (hε : 0 < ε) (hr : 0 < r) (x : Heis k) :
    Continuous fun y => shellWeight r (heisDist x y) * concentration m ε r y :=
  ((continuous_shellWeight r).comp (continuous_const.dist continuous_id)).mul
    (continuous_concentration m hε hr)

omit [Fact (0 < k)] in
theorem abs_shellCoefficient_le (m : Measure (Heis k)) {ε r : ℝ} (hr : 0 < r) (x y : Heis k) :
    |shellWeight r (heisDist x y) * concentration m ε r y| ≤ 1 := by
  rw [abs_mul, abs_of_nonneg (concentration_nonneg m ε r y)]
  calc |shellWeight r (heisDist x y)| * concentration m ε r y ≤ 1 * 1 :=
        mul_le_mul (abs_shellWeight_le_one hr (heisDist_nonneg x y))
          (concentration_le_one m ε r y) (concentration_nonneg m ε r y) zero_le_one
    _ = 1 := one_mul 1

def shellField (hk : 0 < k) (m : Measure (Heis k)) [IsFiniteMeasure m] {ε r : ℝ} (hε : 0 < ε)
    (hr : 0 < r) (J : Finset ℤ) (x : Heis k) (e : HorizontalSpace k) : HorizontalFields k :=
  scaleField _ (continuous_shellCoefficient m hε hr x) (abs_shellCoefficient_le m hr x)
    (comparisonField hk J x e)

theorem shellField_apply (hk : 0 < k) (m : Measure (Heis k)) [IsFiniteMeasure m] {ε r : ℝ}
    (hε : 0 < ε) (hr : 0 < r) (J : Finset ℤ) (x : Heis k) (e : HorizontalSpace k) (y : Heis k) :
    shellField hk m hε hr J x e y =
      (shellWeight r (heisDist x y) * concentration m ε r y) • comparisonField hk J x e y := rfl

theorem apply_shellField (hk : 0 < k) (m : Measure (Heis k)) [IsFiniteMeasure m] {ε r : ℝ}
    (hε : 0 < ε) (hr : 0 < r) (J : Finset ℤ) (x : Heis k) (e : HorizontalSpace k)
    {Λ : StrongDual ℝ (HorizontalFields k)} {σ : Heis k → HorizontalSpace k}
    (hrep : ∀ G : HorizontalFields k, Λ G = ∫ y, inner ℝ (σ y) (G y) ∂m) :
    Λ (shellField hk m hε hr J x e) = ∫ y, (shellWeight r (heisDist x y) *
      concentration m ε r y) * comparisonKernel hk J y x (σ y) e ∂m := by
  rw [hrep]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  show inner ℝ (σ y) (shellField hk m hε hr J x e y) = _
  rw [shellField_apply, inner_smul_right, real_inner_comm, inner_comparisonField]

theorem norm_shellField_le (hk : 0 < k) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ (J : Finset ℤ) (x y : Heis k) (e e' : HorizontalSpace k),
      |comparisonKernel hk J x y e e'| ≤ C * ‖e‖ * ‖e'‖) (m : Measure (Heis k))
    [IsFiniteMeasure m] {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) (J : Finset ℤ) (x : Heis k)
    {e : HorizontalSpace k} (he : ‖e‖ ≤ 1) (y : Heis k) :
    ‖shellField hk m hε hr J x e y‖ ≤ C := by
  rw [shellField_apply, norm_smul, Real.norm_eq_abs]
  have h1 := norm_comparisonField_le hk hC0 hC J x e y
  have h2 : C * ‖e‖ ≤ C := mul_le_of_le_one_right hC0 he
  calc |shellWeight r (heisDist x y) * concentration m ε r y| * ‖comparisonField hk J x e y‖ ≤
        1 * C := mul_le_mul (abs_shellCoefficient_le m hr x y) (h1.trans h2) (norm_nonneg _)
          zero_le_one
    _ = C := one_mul C

theorem shellField_eq_zero (hk : 0 < k) (m : Measure (Heis k)) [IsFiniteMeasure m] {ε r : ℝ}
    (hε : 0 < ε) (hr : 0 < r) (J : Finset ℤ) (x : Heis k) (e : HorizontalSpace k) {y : Heis k}
    (hy : 4 * r < heisDist x y) : shellField hk m hε hr J x e y = 0 := by
  rw [shellField_apply, shellWeight_eq_zero_of_ge hr hy.le, zero_mul, zero_smul]

theorem norm_shellField_sub_le (hk : 0 < k) {C C' M : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ (J : Finset ℤ) (x y : Heis k) (e e' : HorizontalSpace k),
      |comparisonKernel hk J x y e e'| ≤ C * ‖e‖ * ‖e'‖) (hC'0 : 0 ≤ C')
    (hC' : ∀ (J : Finset ℤ) (x y y' : Heis k) (r : ℝ), 0 < r → r ≤ heisDist x y →
      r ≤ heisDist x y' → ∀ e e' : HorizontalSpace k, |comparisonKernel hk J x y e e' -
        comparisonKernel hk J x y' e e'| ≤ C' * ‖e‖ * ‖e'‖ * (heisDist y y' / r))
    (m : Measure (Heis k)) [IsFiniteMeasure m] (hm : m.real Set.univ ≤ M) {ε r : ℝ}
    (hε : 0 < ε) (hr : 0 < r) (J : Finset ℤ) (x : Heis k) {e : HorizontalSpace k}
    (he : ‖e‖ ≤ 1) (y y' : Heis k) :
    ‖shellField hk m hε hr J x e y - shellField hk m hε hr J x e y'‖ ≤
      ((2 + 32 * M / ε) * C + C') * r⁻¹ * heisDist y y' := by
  have hθL : ∀ y y', |shellWeight r (heisDist x y) * concentration m ε r y -
      shellWeight r (heisDist x y') * concentration m ε r y'| ≤
        (2 + 32 * M / ε) / r * heisDist y y' := fun y y' => by
    have hw := abs_shellWeight_sub_le hr (heisDist x y) (heisDist x y')
    have hd : |heisDist x y - heisDist x y'| ≤ heisDist y y' := by
      have := abs_dist_sub_le y y' x
      rwa [dist_comm y x, dist_comm y' x, dist_eq_heisDist, dist_eq_heisDist,
        dist_eq_heisDist] at this
    have hγ := abs_concentration_sub_le m hε hr y y'
    have hw1 := abs_shellWeight_le_one hr (heisDist_nonneg x y')
    have hγ1 : |concentration m ε r y| ≤ 1 := by
      rw [abs_of_nonneg (concentration_nonneg m ε r y)]
      exact concentration_le_one m ε r y
    have hM : 32 * m.real Set.univ / (ε * r) ≤ 32 * M / (ε * r) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hD := heisDist_nonneg y y'
    have e1 : shellWeight r (heisDist x y) * concentration m ε r y -
        shellWeight r (heisDist x y') * concentration m ε r y' =
          (shellWeight r (heisDist x y) - shellWeight r (heisDist x y')) *
            concentration m ε r y + shellWeight r (heisDist x y') *
              (concentration m ε r y - concentration m ε r y') := by ring
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 : |shellWeight r (heisDist x y) - shellWeight r (heisDist x y')| *
        |concentration m ε r y| ≤ 2 / r * heisDist y y' := by
      have h2 : |shellWeight r (heisDist x y) - shellWeight r (heisDist x y')| ≤
          2 / r * heisDist y y' :=
        hw.trans (mul_le_mul_of_nonneg_left hd (by positivity))
      exact (mul_le_of_le_one_right (abs_nonneg _) hγ1).trans h2
    have h3 : |shellWeight r (heisDist x y')| *
        |concentration m ε r y - concentration m ε r y'| ≤ 32 * M / (ε * r) * heisDist y y' :=
      (mul_le_of_le_one_left (abs_nonneg _) hw1).trans
        (hγ.trans (mul_le_mul_of_nonneg_right hM hD))
    have e2 : (2 + 32 * M / ε) / r * heisDist y y' =
        2 / r * heisDist y y' + 32 * M / (ε * r) * heisDist y y' := by
      field_simp
    linarith
  have hθ0 : ∀ y, heisDist x y ≤ r →
      shellWeight r (heisDist x y) * concentration m ε r y = 0 := fun y hy => by
    rw [shellWeight_eq_zero_of_le hr hy, zero_mul]
  have hΦC : ∀ y y', r ≤ heisDist x y → r ≤ heisDist x y' →
      ‖comparisonField hk J x e y - comparisonField hk J x e y'‖ ≤ C' / r * heisDist y y' :=
    fun y y' hy hy' => by
      refine (norm_comparisonField_sub_le hk hC'0 hC' J x e hr hy hy').trans ?_
      have hd : 0 ≤ heisDist y y' / r := div_nonneg (heisDist_nonneg _ _) hr.le
      calc C' * ‖e‖ * (heisDist y y' / r) ≤ C' * 1 * (heisDist y y' / r) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hC'0) hd
        _ = C' / r * heisDist y y' := by ring
  have h := norm_smul_sub_smul_le (abs_shellCoefficient_le m hr x) hθ0 hθL
    (fun y => (norm_comparisonField_le hk hC0 hC J x e y).trans
      (mul_le_of_le_one_right hC0 he)) hΦC (div_nonneg hC'0 hr.le) y y'
  refine h.trans (le_of_eq ?_)
  field_simp

theorem half_lt_integral_wideWeight (hk : 0 < k) (m : Measure (Heis k)) [IsFiniteMeasure m]
    {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) (J : Finset ℤ) (x : Heis k) (e : HorizontalSpace k)
    (h : shellField hk m hε hr J x e ≠ 0) :
    ε / 2 < ∫ u, wideWeight r (heisDist x u) ∂m := by
  obtain ⟨y, hy⟩ : ∃ y, shellField hk m hε hr J x e y ≠ 0 := by
    by_contra hc
    exact h (ZeroAtInftyContinuousMap.ext fun y => not_not.1 (not_exists.1 hc y))
  rw [shellField_apply] at hy
  have hθ : shellWeight r (heisDist x y) * concentration m ε r y ≠ 0 := fun h0 =>
    hy (by rw [h0, zero_smul])
  have hw : shellWeight r (heisDist x y) ≠ 0 := left_ne_zero_of_mul hθ
  have hγ : 0 < concentration m ε r y :=
    lt_of_le_of_ne (concentration_nonneg m ε r y) (Ne.symm (right_ne_zero_of_mul hθ))
  have h1 : r < heisDist x y := lt_of_not_ge fun h => hw (shellWeight_eq_zero_of_le hr h)
  have h2 : heisDist x y < 4 * r := lt_of_not_ge fun h => hw (shellWeight_eq_zero_of_ge hr h)
  have h3 := measureReal_closedBall_lt_of_concentration_pos m hε hr hγ
  refine h3.trans_le ?_
  have hle : ∀ u, (closedBall y (r / 8)).indicator (1 : Heis k → ℝ) u ≤
      wideWeight r (heisDist x u) := fun u => by
    by_cases hu : u ∈ closedBall y (r / 8)
    · rw [Set.indicator_of_mem hu, Pi.one_apply]
      rw [mem_closedBall, dist_eq_heisDist] at hu
      have t1 := heisDist_triangle hk x u y
      have t2 := heisDist_triangle hk x y u
      rw [heisDist_comm y u] at t2
      exact (wideWeight_eq_one hr (by linarith) (by linarith)).ge
    · rw [Set.indicator_of_notMem hu]
      exact wideWeight_nonneg hr (heisDist_nonneg _ _)
  calc m.real (closedBall y (r / 8)) = ∫ u, (closedBall y (r / 8)).indicator 1 u ∂m :=
        (integral_indicator_one measurableSet_closedBall).symm
    _ ≤ ∫ u, wideWeight r (heisDist x u) ∂m :=
        integral_mono ((integrable_const (1 : ℝ)).indicator measurableSet_closedBall)
          (integrable_wideWeight m r x) hle

omit [Fact (0 < k)] in
theorem abs_integral_truncation_le (hk : 0 < k) {C' : ℝ} (hC'0 : 0 ≤ C')
    (hC' : ∀ (J : Finset ℤ) (x y : Heis k) (e e' : HorizontalSpace k),
      |comparisonKernel hk J x y e e'| ≤
        C' * (heisDist x y * ∑ j ∈ J, (scale j)⁻¹) * ‖e‖ * ‖e'‖)
    (m : Measure (Heis k)) [IsFiniteMeasure m] {σ : Heis k → HorizontalSpace k}
    (hσ1 : ∀ y, ‖σ y‖ ≤ 1) (J : Finset ℤ) (a : ℤ) (N : ℕ)
    (hJ : ∀ j ∈ J, scale j ≤ 4 * (2 : ℝ) ^ (a + (N : ℤ))) (x : Heis k) :
    |∫ y, (1 - ∑ n ∈ Finset.range N, shellWeight ((2 : ℝ) ^ (a + (n : ℤ))) (heisDist x y)) *
      comparisonKernel hk J y x (σ y) (σ x) ∂m| ≤
        C' * ((2 : ℝ) ^ (a + 1) * ∑ j ∈ J, (scale j)⁻¹) * m.real Set.univ := by
  have hSJ : 0 ≤ ∑ j ∈ J, (scale j)⁻¹ := Finset.sum_nonneg fun j _ => (inv_pos.2 (scale_pos j)).le
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le_const (ae_of_all _ fun y => ?_)
  set t := heisDist x y with ht
  have ht0 : 0 ≤ t := heisDist_nonneg x y
  have hs0 : 0 ≤ ∑ n ∈ Finset.range N, shellWeight ((2 : ℝ) ^ (a + (n : ℤ))) t :=
    Finset.sum_nonneg fun n _ => shellWeight_nonneg (zpow_pos two_pos _) ht0
  have hs1 := sum_shellWeight_le_one a N t
  have hbound : 0 ≤ C' * ((2 : ℝ) ^ (a + 1) * ∑ j ∈ J, (scale j)⁻¹) := by positivity
  rw [Real.norm_eq_abs, abs_mul]
  rcases lt_or_ge t ((2 : ℝ) ^ (a + 1)) with h1 | h1
  · have hK := hC' J y x (σ y) (σ x)
    rw [heisDist_comm y x, ← ht] at hK
    have hK' : |comparisonKernel hk J y x (σ y) (σ x)| ≤
        C' * ((2 : ℝ) ^ (a + 1) * ∑ j ∈ J, (scale j)⁻¹) := by
      refine hK.trans ?_
      have hy1 := hσ1 y
      have hx1 := hσ1 x
      have hn : ‖σ y‖ * ‖σ x‖ ≤ 1 := by nlinarith [norm_nonneg (σ y), norm_nonneg (σ x)]
      have h2 : t * ∑ j ∈ J, (scale j)⁻¹ ≤ (2 : ℝ) ^ (a + 1) * ∑ j ∈ J, (scale j)⁻¹ :=
        mul_le_mul_of_nonneg_right h1.le hSJ
      calc C' * (t * ∑ j ∈ J, (scale j)⁻¹) * ‖σ y‖ * ‖σ x‖ =
            C' * (t * ∑ j ∈ J, (scale j)⁻¹) * (‖σ y‖ * ‖σ x‖) := by ring
        _ ≤ C' * (t * ∑ j ∈ J, (scale j)⁻¹) * 1 :=
            mul_le_mul_of_nonneg_left hn (by positivity)
        _ ≤ C' * ((2 : ℝ) ^ (a + 1) * ∑ j ∈ J, (scale j)⁻¹) := by
            rw [mul_one]
            exact mul_le_mul_of_nonneg_left h2 hC'0
    have habs : |1 - ∑ n ∈ Finset.range N, shellWeight ((2 : ℝ) ^ (a + (n : ℤ))) t| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith
    calc _ ≤ 1 * (C' * ((2 : ℝ) ^ (a + 1) * ∑ j ∈ J, (scale j)⁻¹)) :=
          mul_le_mul habs hK' (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  rcases le_or_gt t ((2 : ℝ) ^ (a + (N : ℤ))) with h2 | h2
  · rw [sum_shellWeight_eq_one h1 h2, sub_self, abs_zero, zero_mul]
    exact hbound
  · rw [comparisonKernel_eq_zero_of_le hk (fun j hj => ?_), abs_zero, mul_zero]
    · exact hbound
    · rw [heisDist_comm, ← ht]
      linarith [hJ j hj]

end

end B0197
