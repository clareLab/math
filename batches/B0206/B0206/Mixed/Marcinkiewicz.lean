module

public import B0206.Mixed.Abstract
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

@[expose] public section

namespace B0206.Mixed

open MeasureTheory Finset Matrix

noncomputable abbrev unitBallMeasure (d : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  volume.restrict (Metric.ball 0 1)

theorem measurePreserving_unitBall {d : ℕ}
    (R : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    MeasurePreserving R (unitBallMeasure d) (unitBallMeasure d) := by
  have h := R.measurePreserving.restrict_preimage (s := Metric.ball 0 1) measurableSet_ball
  have e : R ⁻¹' Metric.ball 0 1 = Metric.ball 0 1 := by
    ext θ
    simp [Metric.mem_ball, dist_zero_right]
  rw [e] at h
  exact h

noncomputable def innerMoment (d : ℕ) (s : ℝ) (y : EuclideanSpace ℝ (Fin d)) : ENNReal :=
  ∫⁻ θ, ENNReal.ofReal (|inner ℝ θ y| ^ s) ∂(unitBallMeasure d)

theorem measurable_inner_rpow {d : ℕ} (s : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    Measurable fun θ : EuclideanSpace ℝ (Fin d) => ENNReal.ofReal (|inner ℝ θ y| ^ s) :=
  ENNReal.measurable_ofReal.comp
    ((continuous_abs.comp (continuous_id.inner continuous_const)).measurable.pow_const s)

theorem innerMoment_eq {d : ℕ} {s : ℝ} (hs : 0 < s) {e : EuclideanSpace ℝ (Fin d)}
    (he : ‖e‖ = 1) (y : EuclideanSpace ℝ (Fin d)) :
    innerMoment d s y = ENNReal.ofReal (‖y‖ ^ s) * innerMoment d s e := by
  by_cases hy : y = 0
  · subst hy
    simp [innerMoment, Real.zero_rpow hs.ne']
  · have hny : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy
    set u := ‖y‖⁻¹ • y with hu_def
    have hu : ‖u‖ = 1 := by
      rw [hu_def, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hny]
    set R := Submodule.reflection (ℝ ∙ (u - e))ᗮ with hR
    have hRu : R u = e := Submodule.reflection_sub (hu.trans he.symm)
    have hyu : y = ‖y‖ • u := by
      rw [hu_def, smul_smul, mul_inv_cancel₀ hny, one_smul]
    have key : ∀ θ, ENNReal.ofReal (|inner ℝ θ y| ^ s) =
        ENNReal.ofReal (‖y‖ ^ s) * ENNReal.ofReal (|inner ℝ (R θ) e| ^ s) := by
      intro θ
      have h1 : inner ℝ θ y = ‖y‖ * inner ℝ (R θ) e := by
        conv_lhs => rw [hyu]
        rw [inner_smul_right, ← hRu, LinearIsometryEquiv.inner_map_map]
      rw [h1, abs_mul, abs_norm, Real.mul_rpow (norm_nonneg _) (abs_nonneg _),
        ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _)]
    unfold innerMoment
    simp_rw [key]
    rw [lintegral_const_mul (f := fun θ => ENNReal.ofReal (|inner ℝ (R θ) e| ^ s)) _
      ((measurable_inner_rpow s e).comp R.continuous.measurable)]
    congr 1
    exact (measurePreserving_unitBall R).lintegral_comp (measurable_inner_rpow s e)

theorem innerMoment_lt_top {d : ℕ} {s : ℝ} (hs : 0 < s) {e : EuclideanSpace ℝ (Fin d)}
    (he : ‖e‖ = 1) : innerMoment d s e < ⊤ := by
  have hb : ∀ᵐ θ ∂(unitBallMeasure d), ENNReal.ofReal (|inner ℝ θ e| ^ s) ≤ 1 := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with θ hθ
    rw [Metric.mem_ball, dist_zero_right] at hθ
    have h1 : |inner ℝ θ e| ≤ 1 := by
      calc |inner ℝ θ e| ≤ ‖θ‖ * ‖e‖ := abs_real_inner_le_norm θ e
        _ ≤ 1 := by rw [he, mul_one]; exact hθ.le
    rw [ENNReal.ofReal_le_one]
    exact Real.rpow_le_one (abs_nonneg _) h1 hs.le
  calc innerMoment d s e ≤ ∫⁻ _, 1 ∂(unitBallMeasure d) := lintegral_mono_ae hb
    _ = volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
        rw [lintegral_one, Measure.restrict_apply_univ]
    _ < ⊤ := measure_ball_lt_top

theorem innerMoment_pos {d : ℕ} {s : ℝ} (hs : 0 < s) {e : EuclideanSpace ℝ (Fin d)}
    (he : ‖e‖ = 1) : 0 < innerMoment d s e := by
  set U := Metric.ball ((1 / 2 : ℝ) • e) (1 / 4) with hU
  have hUsub : U ⊆ Metric.ball 0 1 := by
    intro θ hθ
    rw [hU, Metric.mem_ball, dist_eq_norm] at hθ
    rw [Metric.mem_ball, dist_zero_right]
    calc ‖θ‖ = ‖(θ - (1 / 2 : ℝ) • e) + (1 / 2 : ℝ) • e‖ := by rw [sub_add_cancel]
      _ ≤ ‖θ - (1 / 2 : ℝ) • e‖ + ‖(1 / 2 : ℝ) • e‖ := norm_add_le _ _
      _ < 1 / 4 + 1 / 2 := by
          rw [norm_smul, he]
          norm_num
          linarith
      _ < 1 := by norm_num
  have hlow : ∀ θ ∈ U, (1 / 4 : ℝ) ≤ inner ℝ θ e := by
    intro θ hθ
    rw [hU, Metric.mem_ball, dist_eq_norm] at hθ
    have h1 : inner ℝ θ e = inner ℝ (θ - (1 / 2 : ℝ) • e) e + 1 / 2 := by
      rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, he]
      norm_num
    have h2 : |inner ℝ (θ - (1 / 2 : ℝ) • e) e| ≤ ‖θ - (1 / 2 : ℝ) • e‖ := by
      have := abs_real_inner_le_norm (θ - (1 / 2 : ℝ) • e) e
      rwa [he, mul_one] at this
    have h3 := neg_abs_le (inner ℝ (θ - (1 / 2 : ℝ) • e) e)
    linarith
  have hind : ∀ θ, U.indicator (fun _ => ENNReal.ofReal ((1 / 4 : ℝ) ^ s)) θ ≤
      ENNReal.ofReal (|inner ℝ θ e| ^ s) := by
    intro θ
    by_cases hθ : θ ∈ U
    · rw [Set.indicator_of_mem hθ]
      apply ENNReal.ofReal_le_ofReal
      have := hlow θ hθ
      exact Real.rpow_le_rpow (by norm_num) (this.trans (le_abs_self _)) hs.le
    · rw [Set.indicator_of_notMem hθ]
      exact bot_le
  have hUm : MeasurableSet U := measurableSet_ball
  have hμU : unitBallMeasure d U = volume U := by
    rw [Measure.restrict_apply hUm, Set.inter_eq_left.2 hUsub]
  have hpos : 0 < volume U := Metric.measure_ball_pos _ _ (by norm_num)
  calc (0 : ENNReal) < ENNReal.ofReal ((1 / 4 : ℝ) ^ s) * unitBallMeasure d U := by
        rw [hμU]
        exact ENNReal.mul_pos (by simp; positivity) hpos.ne'
    _ = ∫⁻ θ, U.indicator (fun _ => ENNReal.ofReal ((1 / 4 : ℝ) ^ s)) θ ∂(unitBallMeasure d) :=
        (lintegral_indicator_const hUm _).symm
    _ ≤ innerMoment d s e := lintegral_mono hind

theorem lintegral_sum_rpow_le {α : Type*} [MeasurableSpace α] (μ : Measure α) {q : ℝ}
    (hq : 1 ≤ q) {ι : Type*} (t : Finset ι) (G : ι → α → ENNReal)
    (hG : ∀ j, AEMeasurable (G j) μ) :
    (∫⁻ a, (∑ j ∈ t, G j a) ^ q ∂μ) ^ (1 / q) ≤ ∑ j ∈ t, (∫⁻ a, G j a ^ q ∂μ) ^ (1 / q) := by
  classical
  have hq0 : 0 < q := by linarith
  induction t using Finset.induction_on with
  | empty =>
    simp [ENNReal.zero_rpow_of_pos hq0, hq0]
  | insert b t hb ih =>
    simp_rw [sum_insert hb]
    have h := ENNReal.lintegral_Lp_add_le (hG b) (Finset.aemeasurable_sum t fun j _ => hG j) hq
    calc (∫⁻ a, (G b a + ∑ j ∈ t, G j a) ^ q ∂μ) ^ (1 / q)
        ≤ (∫⁻ a, G b a ^ q ∂μ) ^ (1 / q) + (∫⁻ a, (∑ j ∈ t, G j a) ^ q ∂μ) ^ (1 / q) := by
          simpa using h
      _ ≤ _ := add_le_add le_rfl ih

theorem matrix_tensor_euclidean {d m n : ℕ} {r s c : ℝ} (hr : 1 ≤ r) (hrs : r ≤ s)
    (T : Matrix (Fin n) (Fin m) ℝ) (hT : MatrixNormLE r s T c)
    (x : Fin m → EuclideanSpace ℝ (Fin d)) :
    (∑ i, ‖∑ j, T i j • x j‖ ^ s) ^ (1 / s) ≤ c * (∑ j, ‖x j‖ ^ r) ^ (1 / r) := by
  have hr0 : 0 < r := by linarith
  have hs0 : 0 < s := by linarith
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    simp [Real.zero_rpow hs0.ne', Real.zero_rpow (inv_pos.2 hs0).ne',
      Real.zero_rpow (inv_pos.2 hr0).ne']
  have hc : 0 ≤ c := by
    have h := hT (fun _ => 1)
    have h1 : 0 < lpNormFin r (fun _ : Fin m => (1 : ℝ)) := by
      unfold lpNormFin
      simp only [abs_one, Real.one_rpow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one]
      have : (0 : ℝ) < m := by exact_mod_cast hm
      positivity
    have h2 : 0 ≤ lpNormFin s (T *ᵥ fun _ => (1 : ℝ)) :=
      Real.rpow_nonneg (sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) _) _
    by_contra hneg
    nlinarith [mul_neg_of_neg_of_pos (not_le.mp hneg) h1]
  have hX0 : 0 ≤ ∑ j, ‖x j‖ ^ r := sum_nonneg fun j _ => Real.rpow_nonneg (norm_nonneg _) _
  have hRHS : 0 ≤ c * (∑ j, ‖x j‖ ^ r) ^ (1 / r) := mul_nonneg hc (Real.rpow_nonneg hX0 _)
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    have hz : ∀ v : EuclideanSpace ℝ (Fin 0), ‖v‖ = 0 := fun v => by
      rw [norm_eq_zero]
      ext i
      exact i.elim0
    simp only [hz, Real.zero_rpow hs0.ne', Real.zero_rpow hr0.ne', sum_const_zero,
      Real.zero_rpow (one_div_pos.2 hs0).ne', Real.zero_rpow (one_div_pos.2 hr0).ne', mul_zero,
      le_refl]
  set e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ) with he_def
  have he : ‖e‖ = 1 := by rw [he_def, PiLp.norm_single, norm_one]
  have hΦ0 := innerMoment_pos hs0 he
  have hΦt := innerMoment_lt_top hs0 he
  set q := s / r with hq
  have hq1 : 1 ≤ q := (one_le_div hr0).2 hrs
  have hq0 : 0 < q := by linarith
  set y : Fin n → EuclideanSpace ℝ (Fin d) := fun i => ∑ j, T i j • x j with hy
  have hpt : ∀ θ : EuclideanSpace ℝ (Fin d), ∑ i, ENNReal.ofReal (|inner ℝ θ (y i)| ^ s) ≤
      ENNReal.ofReal (c ^ s) * (∑ j, ENNReal.ofReal (|inner ℝ θ (x j)| ^ r)) ^ q := by
    intro θ
    set α : Fin m → ℝ := fun j => inner ℝ θ (x j) with hα
    have hTα : ∀ i, inner ℝ θ (y i) = (T *ᵥ α) i := fun i => by
      simp only [hy, inner_sum, real_inner_smul_right, Matrix.mulVec, dotProduct, hα]
    have h1 := hT α
    unfold lpNormFin at h1
    have hA0 : 0 ≤ ∑ j, |α j| ^ r := sum_nonneg fun j _ => Real.rpow_nonneg (abs_nonneg _) _
    have hB0 : 0 ≤ ∑ i, |(T *ᵥ α) i| ^ s :=
      sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) _
    have h2 : ∑ i, |(T *ᵥ α) i| ^ s ≤ c ^ s * (∑ j, |α j| ^ r) ^ q := by
      have h3 := Real.rpow_le_rpow (Real.rpow_nonneg hB0 _) h1 hs0.le
      rw [rpow_one_div_rpow hB0 hs0.ne', Real.mul_rpow hc (Real.rpow_nonneg hA0 _),
        ← Real.rpow_mul hA0] at h3
      convert h3 using 3
      rw [hq]
      ring
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => Real.rpow_nonneg (abs_nonneg _) _),
      ← ENNReal.ofReal_sum_of_nonneg (fun j _ => Real.rpow_nonneg (abs_nonneg _) _),
      ENNReal.ofReal_rpow_of_nonneg hA0 hq0.le, ← ENNReal.ofReal_mul (Real.rpow_nonneg hc _)]
    apply ENNReal.ofReal_le_ofReal
    simp_rw [hTα]
    exact h2
  have hLHS : ∫⁻ θ, ∑ i, ENNReal.ofReal (|inner ℝ θ (y i)| ^ s) ∂(unitBallMeasure d) =
      (∑ i, ENNReal.ofReal (‖y i‖ ^ s)) * innerMoment d s e := by
    rw [lintegral_finsetSum _ (fun i _ => measurable_inner_rpow s (y i)), sum_mul]
    exact sum_congr rfl fun i _ => innerMoment_eq hs0 he (y i)
  have hG : ∀ j, AEMeasurable (fun θ => ENNReal.ofReal (|inner ℝ θ (x j)| ^ r))
      (unitBallMeasure d) := fun j => (measurable_inner_rpow r (x j)).aemeasurable
  have hmink := lintegral_sum_rpow_le (unitBallMeasure d) hq1 univ
    (fun j θ => ENNReal.ofReal (|inner ℝ θ (x j)| ^ r)) hG
  have hGq : ∀ j, ∫⁻ θ, (ENNReal.ofReal (|inner ℝ θ (x j)| ^ r)) ^ q ∂(unitBallMeasure d) =
      ENNReal.ofReal (‖x j‖ ^ s) * innerMoment d s e := fun j => by
    have h : ∀ θ : EuclideanSpace ℝ (Fin d), (ENNReal.ofReal (|inner ℝ θ (x j)| ^ r)) ^ q =
        ENNReal.ofReal (|inner ℝ θ (x j)| ^ s) := fun θ => by
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hq0.le,
        ← Real.rpow_mul (abs_nonneg _)]
      congr 2
      rw [hq]
      field_simp
    simp_rw [h]
    exact innerMoment_eq hs0 he (x j)
  have hsumeq : ∑ j, (∫⁻ θ, (ENNReal.ofReal (|inner ℝ θ (x j)| ^ r)) ^ q ∂(unitBallMeasure d))
      ^ (1 / q) = (∑ j, ENNReal.ofReal (‖x j‖ ^ r)) * innerMoment d s e ^ (1 / q) := by
    rw [sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [hGq j, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (by positivity),
      ← Real.rpow_mul (norm_nonneg _)]
    congr 3
    rw [hq]
    field_simp
  have hint : ∫⁻ θ, (∑ j, ENNReal.ofReal (|inner ℝ θ (x j)| ^ r)) ^ q ∂(unitBallMeasure d) ≤
      (∑ j, ENNReal.ofReal (‖x j‖ ^ r)) ^ q * innerMoment d s e := by
    have h := ENNReal.rpow_le_rpow (hmink.trans_eq hsumeq) hq0.le
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne',
      ENNReal.rpow_one] at h
  have hmeas : Measurable fun θ : EuclideanSpace ℝ (Fin d) =>
      (∑ j, ENNReal.ofReal (|inner ℝ θ (x j)| ^ r)) ^ q :=
    (Finset.measurable_sum _ fun j _ => measurable_inner_rpow r (x j)).pow_const q
  have hmain : (∑ i, ENNReal.ofReal (‖y i‖ ^ s)) * innerMoment d s e ≤
      (ENNReal.ofReal (c ^ s) * (∑ j, ENNReal.ofReal (‖x j‖ ^ r)) ^ q) * innerMoment d s e := by
    rw [← hLHS]
    calc ∫⁻ θ, ∑ i, ENNReal.ofReal (|inner ℝ θ (y i)| ^ s) ∂(unitBallMeasure d)
        ≤ ∫⁻ θ, ENNReal.ofReal (c ^ s) * (∑ j, ENNReal.ofReal (|inner ℝ θ (x j)| ^ r)) ^ q
          ∂(unitBallMeasure d) := lintegral_mono hpt
      _ = ENNReal.ofReal (c ^ s) * ∫⁻ θ, (∑ j, ENNReal.ofReal (|inner ℝ θ (x j)| ^ r)) ^ q
          ∂(unitBallMeasure d) := lintegral_const_mul _ hmeas
      _ ≤ ENNReal.ofReal (c ^ s) * ((∑ j, ENNReal.ofReal (‖x j‖ ^ r)) ^ q * innerMoment d s e) :=
          mul_le_mul_of_nonneg_left hint bot_le
      _ = _ := (mul_assoc _ _ _).symm
  have hcancel : ∑ i, ENNReal.ofReal (‖y i‖ ^ s) ≤
      ENNReal.ofReal (c ^ s) * (∑ j, ENNReal.ofReal (‖x j‖ ^ r)) ^ q := by
    have h := mul_le_mul_of_nonneg_right hmain (bot_le : (0 : ENNReal) ≤ (innerMoment d s e)⁻¹)
    rwa [mul_assoc, mul_assoc, ENNReal.mul_inv_cancel hΦ0.ne' hΦt.ne, mul_one, mul_one] at h
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => Real.rpow_nonneg (norm_nonneg _) _),
    ← ENNReal.ofReal_sum_of_nonneg (fun j _ => Real.rpow_nonneg (norm_nonneg _) _),
    ENNReal.ofReal_rpow_of_nonneg hX0 hq0.le, ← ENNReal.ofReal_mul (Real.rpow_nonneg hc _),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hcancel
  have hY0 : 0 ≤ ∑ i, ‖y i‖ ^ s := sum_nonneg fun i _ => Real.rpow_nonneg (norm_nonneg _) _
  calc (∑ i, ‖y i‖ ^ s) ^ (1 / s) ≤ (c ^ s * (∑ j, ‖x j‖ ^ r) ^ q) ^ (1 / s) :=
        Real.rpow_le_rpow hY0 hcancel (by positivity)
    _ = c * (∑ j, ‖x j‖ ^ r) ^ (1 / r) := by
        rw [Real.mul_rpow (Real.rpow_nonneg hc _) (Real.rpow_nonneg hX0 _),
          rpow_rpow_one_div hc hs0.ne', ← Real.rpow_mul hX0]
        congr 2
        rw [hq]
        field_simp

end B0206.Mixed
