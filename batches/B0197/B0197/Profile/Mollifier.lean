module

public import B0197.Profile.ShellEstimate
public import B0197.Product.LayerSquare
public import B0197.Product.PartialSumBound
public import Mathlib.MeasureTheory.Group.Integral

@[expose] public section

namespace B0197

open Statements MeasureTheory Filter Topology Metric

noncomputable section

variable {k : ℕ}

instance measurableMul_heis : MeasurableMul (Heis k) :=
  ⟨fun g => (continuous_mul_left_heis g).measurable,
    fun g => (continuous_mul_right_heis g).measurable⟩

def translate (g : Heis k) : Heis k ≃ₜ Heis k := affineHomeomorph g (zpow_ne_zero 0 two_ne_zero)

theorem translate_apply (g x : Heis k) : translate g x = g * x := by
  show dilation ((2 : ℝ) ^ (0 : ℤ)) (g * x) = g * x
  rw [zpow_zero, dilation_one_left]

theorem norm_pullback_apply_le (τ : Heis k ≃ₜ Heis k) (G : HorizontalFields k) :
    ‖pullback τ G‖ ≤ ‖G‖ :=
  norm_zeroAtInfty_le (norm_nonneg G) fun x => norm_zeroAtInfty_apply_le G (τ x)

theorem abs_apply_pullback_le (L : StrongDual ℝ (HorizontalFields k)) (τ : Heis k ≃ₜ Heis k)
    (G : HorizontalFields k) : |L (pullback τ G)| ≤ ‖L‖ * ‖G‖ := by
  rw [← Real.norm_eq_abs]
  exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_pullback_apply_le τ G)
    (norm_nonneg L))

variable [Fact (0 < k)]

theorem volume_closedBall_real_pos {ε : ℝ} (hε : 0 < ε) :
    0 < volume.real (closedBall (1 : Heis k) ε) := by
  rw [measureReal_def, volume_closedBall_eq hε, ENNReal.toReal_mul, ENNReal.toReal_ofReal
    (by positivity)]
  exact mul_pos (by positivity) volume_closedBall_one_pos

theorem norm_auxiliaryTransform_translate (hk : 0 < k) (j : ℤ) (g : Heis k)
    (L : StrongDual ℝ (HorizontalFields k)) :
    ‖auxiliaryTransform hk j (pushforward (translate g) L)‖ = ‖auxiliaryTransform hk j L‖ := by
  obtain ⟨σ, -, -, hrep⟩ := exists_representation L
  have h : ‖auxiliaryTransform hk j (pushforward (translate g) L)‖ ^ 2 =
      ‖auxiliaryTransform hk (j + 0) L‖ ^ 2 := norm_auxiliaryTransform_pushforward_sq hk j 0 g hrep
  rw [add_zero] at h
  rw [← Real.sqrt_sq (norm_nonneg (auxiliaryTransform hk j (pushforward (translate g) L))), h,
    Real.sqrt_sq (norm_nonneg _)]

theorem stronglyMeasurable_apply_translate (L : StrongDual ℝ (HorizontalFields k))
    (G : HorizontalFields k) :
    StronglyMeasurable fun g : Heis k => L (pullback (translate g) G) := by
  obtain ⟨σ, hσm, -, hrep⟩ := exists_representation L
  have hcont : Continuous fun p : Heis k × Heis k => G (p.1 * p.2) :=
    (map_continuous G).comp continuous_mul_heis
  have h : StronglyMeasurable fun p : Heis k × Heis k => inner ℝ (σ p.2) (G (p.1 * p.2)) :=
    (hσm.comp_measurable measurable_snd).inner hcont.stronglyMeasurable
  have e : (fun g : Heis k => L (pullback (translate g) G)) =
      fun g => ∫ x, inner ℝ (σ x) (G (g * x)) ∂(variationMeasure L) := funext fun g => by
    rw [hrep]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [pullback_apply, translate_apply]
  rw [e]
  exact h.integral_prod_right'

theorem integrableOn_apply_translate (L : StrongDual ℝ (HorizontalFields k))
    (G : HorizontalFields k) (ε : ℝ) :
    IntegrableOn (fun g => L (pullback (translate g) G)) (closedBall (1 : Heis k) ε) :=
  Measure.integrableOn_of_bounded measure_closedBall_lt_top.ne
    (stronglyMeasurable_apply_translate L G).aestronglyMeasurable (M := ‖L‖ * ‖G‖)
    (ae_of_all _ fun g => by
      rw [Real.norm_eq_abs]
      exact abs_apply_pullback_le L _ G)

theorem inv_mul_volume_le_one (ε : ℝ) :
    (volume.real (closedBall (1 : Heis k) ε))⁻¹ * volume.real (closedBall (1 : Heis k) ε) ≤ 1 := by
  by_cases h : volume.real (closedBall (1 : Heis k) ε) = 0
  · rw [h, mul_zero]
    exact zero_le_one
  · rw [inv_mul_cancel₀ h]

def mollify (L : StrongDual ℝ (HorizontalFields k)) (ε : ℝ) : StrongDual ℝ (HorizontalFields k) :=
  LinearMap.mkContinuous
    { toFun := fun G => (volume.real (closedBall (1 : Heis k) ε))⁻¹ *
        ∫ g in closedBall (1 : Heis k) ε, L (pullback (translate g) G)
      map_add' := fun G G' => by
        simp only [map_add]
        rw [integral_add (integrableOn_apply_translate L G ε)
          (integrableOn_apply_translate L G' ε), mul_add]
      map_smul' := fun c G => by
        simp only [map_smul, smul_eq_mul, RingHom.id_apply]
        rw [integral_const_mul]
        ring }
    ‖L‖ fun G => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [norm_mul, norm_inv, Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      have h1 := norm_setIntegral_le_of_norm_le_const (μ := volume)
        (f := fun g => L (pullback (translate g) G))
        (s := closedBall (1 : Heis k) ε) measure_closedBall_lt_top
        (C := ‖L‖ * ‖G‖) fun g _ => by
          rw [Real.norm_eq_abs]
          exact abs_apply_pullback_le L _ G
      calc (volume.real (closedBall (1 : Heis k) ε))⁻¹ *
            ‖∫ g in closedBall (1 : Heis k) ε, L (pullback (translate g) G)‖ ≤
          (volume.real (closedBall (1 : Heis k) ε))⁻¹ *
            (‖L‖ * ‖G‖ * volume.real (closedBall (1 : Heis k) ε)) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 measureReal_nonneg)
        _ = ‖L‖ * ‖G‖ * ((volume.real (closedBall (1 : Heis k) ε))⁻¹ *
            volume.real (closedBall (1 : Heis k) ε)) := by ring
        _ ≤ ‖L‖ * ‖G‖ * 1 := mul_le_mul_of_nonneg_left (inv_mul_volume_le_one ε) (by positivity)
        _ = ‖L‖ * ‖G‖ := mul_one _

theorem mollify_apply (L : StrongDual ℝ (HorizontalFields k)) (ε : ℝ) (G : HorizontalFields k) :
    mollify L ε G = (volume.real (closedBall (1 : Heis k) ε))⁻¹ *
      ∫ g in closedBall (1 : Heis k) ε, L (pullback (translate g) G) := rfl

theorem inner_auxiliaryTransform_mollify (hk : 0 < k) (j : ℤ)
    (L : StrongDual ℝ (HorizontalFields k)) (ε : ℝ) (a : AuxiliarySpace k) :
    inner ℝ (auxiliaryTransform hk j (mollify L ε)) a =
      (volume.real (closedBall (1 : Heis k) ε))⁻¹ * ∫ g in closedBall (1 : Heis k) ε,
        inner ℝ (auxiliaryTransform hk j (pushforward (translate g) L)) a := by
  rw [auxiliaryTransform, OperatorField.inner_transform, mollify_apply]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun g => ?_)
  show _ = inner ℝ (auxiliaryTransform hk j (pushforward (translate g) L)) a
  rw [auxiliaryTransform, OperatorField.inner_transform, pushforward_apply]

theorem integrableOn_inner_auxiliaryTransform_translate (hk : 0 < k) (j : ℤ)
    (L : StrongDual ℝ (HorizontalFields k)) (ε : ℝ) (a : AuxiliarySpace k) :
    IntegrableOn (fun g => inner ℝ (auxiliaryTransform hk j (pushforward (translate g) L)) a)
      (closedBall (1 : Heis k) ε) := by
  refine (integrableOn_apply_translate L ((auxiliaryField hk j).synthesis hk a) ε).congr_fun
    (fun g _ => ?_) measurableSet_closedBall
  show _ = inner ℝ (auxiliaryTransform hk j (pushforward (translate g) L)) a
  rw [auxiliaryTransform, OperatorField.inner_transform, pushforward_apply]

theorem norm_auxiliaryTransform_sub_mollify_le (hk : 0 < k) (j : ℤ)
    (L : StrongDual ℝ (HorizontalFields k)) {ε η : ℝ} (hε : 0 < ε)
    (hη : ∀ g ∈ closedBall (1 : Heis k) ε, ‖auxiliaryTransform hk j L -
      auxiliaryTransform hk j (pushforward (translate g) L)‖ ≤ η) :
    ‖auxiliaryTransform hk j L - auxiliaryTransform hk j (mollify L ε)‖ ≤ η := by
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη 1 (mem_closedBall_self hε.le))
  set c := (volume.real (closedBall (1 : Heis k) ε))⁻¹ with hc
  have hv := volume_closedBall_real_pos (k := k) hε
  have hcv : c * volume.real (closedBall (1 : Heis k) ε) = 1 := inv_mul_cancel₀ hv.ne'
  set a := auxiliaryTransform hk j L - auxiliaryTransform hk j (mollify L ε) with ha
  have hint := integrableOn_inner_auxiliaryTransform_translate hk j L ε a
  have hconst : IntegrableOn (fun _ : Heis k => inner ℝ (auxiliaryTransform hk j L) a)
      (closedBall (1 : Heis k) ε) :=
    integrableOn_const (measure_closedBall_lt_top (x := (1 : Heis k)) (r := ε)).ne
  have e1 : ‖a‖ ^ 2 = c * ∫ g in closedBall (1 : Heis k) ε,
      inner ℝ (auxiliaryTransform hk j L -
        auxiliaryTransform hk j (pushforward (translate g) L)) a := by
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => rw [ha, inner_sub_left, inner_auxiliaryTransform_mollify]
    simp_rw [inner_sub_left]
    rw [integral_sub hconst hint, setIntegral_const, smul_eq_mul, mul_sub, ← mul_assoc, hcv,
      one_mul]
  have e2 : |c * ∫ g in closedBall (1 : Heis k) ε, inner ℝ (auxiliaryTransform hk j L -
      auxiliaryTransform hk j (pushforward (translate g) L)) a| ≤ η * ‖a‖ := by
    rw [abs_mul, abs_of_pos (inv_pos.2 hv), ← Real.norm_eq_abs]
    have h1 := norm_setIntegral_le_of_norm_le_const (μ := volume)
      (f := fun g => inner ℝ (auxiliaryTransform hk j L -
        auxiliaryTransform hk j (pushforward (translate g) L)) a)
      (s := closedBall (1 : Heis k) ε) measure_closedBall_lt_top
      (C := η * ‖a‖) fun g hg => (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hη g hg) (norm_nonneg _))
    calc c * ‖∫ g in closedBall (1 : Heis k) ε, inner ℝ (auxiliaryTransform hk j L -
          auxiliaryTransform hk j (pushforward (translate g) L)) a‖ ≤
        c * (η * ‖a‖ * volume.real (closedBall (1 : Heis k) ε)) :=
          mul_le_mul_of_nonneg_left h1 (inv_pos.2 hv).le
      _ = η * ‖a‖ * (c * volume.real (closedBall (1 : Heis k) ε)) := by ring
      _ = η * ‖a‖ := by rw [hcv, mul_one]
  have h3 : ‖a‖ ^ 2 ≤ η * ‖a‖ := by
    rw [e1]
    exact (le_abs_self _).trans e2
  rcases (norm_nonneg a).eq_or_lt with h0 | h0
  · rw [← h0]
    exact hη0
  · nlinarith

theorem tendsto_norm_auxiliaryTransform_sub_translate (hk : 0 < k) (j : ℤ)
    (L : StrongDual ℝ (HorizontalFields k)) :
    Tendsto (fun g => ‖auxiliaryTransform hk j L -
      auxiliaryTransform hk j (pushforward (translate g) L)‖) (𝓝 1) (𝓝 0) := by
  obtain ⟨σ, hσm, hσ1, hrep⟩ := exists_representation L
  set b := auxiliaryTransform hk j L with hb
  set S := (auxiliaryField hk j).synthesis hk b with hS
  have hsq : ∀ g, ‖b - auxiliaryTransform hk j (pushforward (translate g) L)‖ ^ 2 =
      2 * ∫ x, inner ℝ (σ x) (S x - S (g * x)) ∂(variationMeasure L) := fun g => by
    have h1 : inner ℝ b b = L S := by
      rw [hb]
      conv_lhs => rw [auxiliaryTransform]
      rw [OperatorField.inner_transform]
      rfl
    have h2 : inner ℝ (auxiliaryTransform hk j (pushforward (translate g) L)) b =
        L (pullback (translate g) S) := by
      rw [auxiliaryTransform, OperatorField.inner_transform, pushforward_apply]
    have h3 := norm_auxiliaryTransform_translate hk j g L
    rw [← hb] at h3
    have h4 : L S - L (pullback (translate g) S) =
        ∫ x, inner ℝ (σ x) (S x - S (g * x)) ∂(variationMeasure L) := by
      rw [← map_sub, hrep]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      show inner ℝ (σ x) (S x - S (translate g x)) = _
      rw [translate_apply]
    rw [← h4, norm_sub_sq_real, h3, ← real_inner_self_eq_norm_sq, h1, real_inner_comm, h2]
    ring
  have hlim : Tendsto (fun g => ∫ x, inner ℝ (σ x) (S x - S (g * x)) ∂(variationMeasure L))
      (𝓝 1) (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _x, (0 : ℝ) ∂(variationMeasure L) := by rw [integral_zero]
    rw [h0]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 2 * ‖S‖) ?_ ?_
      (integrable_const _) ?_
    · refine Eventually.of_forall fun g => ?_
      exact (hσm.inner ((map_continuous S).sub ((map_continuous S).comp
        (continuous_mul_left_heis g))).stronglyMeasurable).aestronglyMeasurable
    · refine Eventually.of_forall fun g => ae_of_all _ fun x => ?_
      refine (norm_inner_le_norm _ _).trans ?_
      have h1 : ‖S x - S (g * x)‖ ≤ 2 * ‖S‖ := (norm_sub_le _ _).trans (by
        linarith [norm_zeroAtInfty_apply_le S x, norm_zeroAtInfty_apply_le S (g * x)])
      calc ‖σ x‖ * ‖S x - S (g * x)‖ ≤ 1 * (2 * ‖S‖) :=
            mul_le_mul (hσ1 x) h1 (norm_nonneg _) zero_le_one
        _ = 2 * ‖S‖ := one_mul _
    · refine ae_of_all _ fun x => ?_
      have h1 : Tendsto (fun g : Heis k => S (g * x)) (𝓝 1) (𝓝 (S x)) := by
        have hc : Continuous fun g : Heis k => S (g * x) :=
          (map_continuous S).comp (continuous_mul_right_heis x)
        have := hc.tendsto 1
        rwa [one_mul] at this
      have h2 := (tendsto_const_nhds (x := S x)).sub h1
      rw [sub_self] at h2
      have h3 := Filter.Tendsto.inner (𝕜 := ℝ) (tendsto_const_nhds (x := σ x)) h2
      rw [inner_zero_right] at h3
      exact h3
  have hsq0 : Tendsto (fun g => ‖b - auxiliaryTransform hk j (pushforward (translate g) L)‖ ^ 2)
      (𝓝 1) (𝓝 0) := by
    have := hlim.const_mul 2
    rw [mul_zero] at this
    exact this.congr fun g => (hsq g).symm
  have h := (Real.continuous_sqrt.tendsto 0).comp hsq0
  rw [Real.sqrt_zero] at h
  exact h.congr fun g => by
    simp only [Function.comp_apply]
    exact Real.sqrt_sq (norm_nonneg _)

theorem exists_mollify_auxiliaryEnergy_le (hk : 0 < k) (L : StrongDual ℝ (HorizontalFields k))
    {E : ℝ} (hE : ∀ J, auxiliaryEnergy hk J L ≤ E) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∀ J, auxiliaryEnergy hk J (L - mollify L ε) ≤ η := by
  classical
  set f : ℤ → ℝ := fun j => ‖auxiliaryTransform hk j L‖ ^ 2 with hf
  have hf0 : 0 ≤ f := fun j => sq_nonneg _
  have hsum : Summable f := summable_of_sum_le hf0 fun J => hE J
  obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.1 hsum (η / 8) (by positivity)
  set θ := Real.sqrt (η / (2 * (s.card + 1))) with hθ
  have hθ0 : 0 < θ := Real.sqrt_pos.2 (by positivity)
  have hev : ∀ᶠ g in 𝓝 (1 : Heis k), ∀ j ∈ s, ‖auxiliaryTransform hk j L -
      auxiliaryTransform hk j (pushforward (translate g) L)‖ < θ :=
    (Filter.eventually_all_finset s).2 fun j _ =>
      (tendsto_order.1 (tendsto_norm_auxiliaryTransform_sub_translate hk j L)).2 θ hθ0
  obtain ⟨ε₀, hε₀, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨ε₀ / 2, by positivity, fun J => ?_⟩
  have hD : ∀ j, ‖auxiliaryTransform hk j (L - mollify L (ε₀ / 2))‖ =
      ‖auxiliaryTransform hk j L - auxiliaryTransform hk j (mollify L (ε₀ / 2))‖ := fun j => by
    rw [auxiliaryTransform, OperatorField.transform_sub]
    rfl
  have hsmall : ∀ j ∈ s, ‖auxiliaryTransform hk j (L - mollify L (ε₀ / 2))‖ ≤ θ := fun j hj => by
    rw [hD]
    refine norm_auxiliaryTransform_sub_mollify_le hk j L (by positivity) fun g hg => ?_
    have hg' : dist g 1 < ε₀ := by
      rw [mem_closedBall] at hg
      linarith
    exact (hball hg' j hj).le
  have hlarge : ∀ j, ‖auxiliaryTransform hk j (L - mollify L (ε₀ / 2))‖ ^ 2 ≤ 4 * f j := fun j => by
    have h1 : ‖auxiliaryTransform hk j (L - mollify L (ε₀ / 2))‖ ≤
        2 * ‖auxiliaryTransform hk j L‖ := by
      rw [hD]
      refine norm_auxiliaryTransform_sub_mollify_le hk j L (by positivity) fun g _ => ?_
      refine (norm_sub_le _ _).trans ?_
      rw [norm_auxiliaryTransform_translate]
      linarith
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    simp only [hf]
    nlinarith
  rw [auxiliaryEnergy, ← Finset.sum_filter_add_sum_filter_not J (· ∈ s)]
  have hA : ∑ j ∈ J.filter (· ∈ s), ‖auxiliaryTransform hk j (L - mollify L (ε₀ / 2))‖ ^ 2 ≤
      η / 2 := by
    calc ∑ j ∈ J.filter (· ∈ s), ‖auxiliaryTransform hk j (L - mollify L (ε₀ / 2))‖ ^ 2 ≤
          ∑ _j ∈ J.filter (· ∈ s), θ ^ 2 :=
          Finset.sum_le_sum fun j hj => pow_le_pow_left₀ (norm_nonneg _)
            (hsmall j (Finset.mem_filter.1 hj).2) 2
      _ = (J.filter (· ∈ s)).card * θ ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ s.card * θ ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          exact_mod_cast Finset.card_le_card fun j hj => (Finset.mem_filter.1 hj).2
      _ ≤ η / 2 := by
          rw [hθ, Real.sq_sqrt (by positivity)]
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
          nlinarith
  have hB : ∑ j ∈ J.filter (fun j => ¬ j ∈ s),
      ‖auxiliaryTransform hk j (L - mollify L (ε₀ / 2))‖ ^ 2 ≤ η / 2 := by
    have h1 := hs (J.filter (fun j => ¬ j ∈ s)) (Finset.disjoint_left.2 fun j hj hjs =>
      (Finset.mem_filter.1 hj).2 hjs)
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun j _ => hf0 j)] at h1
    calc ∑ j ∈ J.filter (fun j => ¬ j ∈ s),
          ‖auxiliaryTransform hk j (L - mollify L (ε₀ / 2))‖ ^ 2 ≤
          ∑ j ∈ J.filter (fun j => ¬ j ∈ s), 4 * f j := Finset.sum_le_sum fun j _ => hlarge j
      _ = 4 * ∑ j ∈ J.filter (fun j => ¬ j ∈ s), f j := by rw [Finset.mul_sum]
      _ ≤ η / 2 := by linarith
  linarith

end

end B0197
