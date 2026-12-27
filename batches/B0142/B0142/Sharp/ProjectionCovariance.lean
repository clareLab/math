module

public import B0142.Sharp.ProjectionAverage

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory Real Set Filter Topology WithLp
open scoped ENNReal RealInnerProductSpace

variable {K N : ℕ} {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] {P : Measure Ω}
  [IsProbabilityMeasure P]

theorem integrable_inner_centred_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {V : Ω → H} (hV : StronglyMeasurable V) {C : ℝ}
    (hVC : ∀ ω, ‖V ω‖ ≤ C) :
    Integrable (fun z : Ω × Ω ↦ ⟪V z.1 - ∫ x, V x ∂P, V z.2 - ∫ x, V x ∂P⟫ ^ 2)
      (P.prod P) := by
  have hc : ‖∫ x, V x ∂P‖ ≤ C := by
    have := norm_integral_le_of_norm_le_const (μ := P) (ae_of_all _ hVC)
    rwa [probReal_univ, mul_one] at this
  have hV2 : ∀ ω, ‖V ω - ∫ x, V x ∂P‖ ≤ C + C := fun ω ↦
    (norm_sub_le _ _).trans (add_le_add (hVC ω) hc)
  have hFm : StronglyMeasurable fun z : Ω × Ω ↦ ⟪V z.1 - ∫ x, V x ∂P, V z.2 - ∫ x, V x ∂P⟫ :=
    ((hV.comp_measurable measurable_fst).sub stronglyMeasurable_const).inner
      ((hV.comp_measurable measurable_snd).sub stronglyMeasurable_const)
  exact Integrable.of_bound (hFm.aestronglyMeasurable.pow 2) (((C + C) * (C + C)) ^ 2)
    (ae_of_all _ fun z ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul (hV2 _) (hV2 _) (norm_nonneg _) ((norm_nonneg _).trans (hV2 z.1)))) 2)

theorem covarianceHSNorm_sq_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {V : Ω → H} (hV : StronglyMeasurable V) {C : ℝ}
    (hVC : ∀ ω, ‖V ω‖ ≤ C) :
    covarianceHSNorm P V ^ 2 =
      ∫ z, ⟪V z.1 - ∫ x, V x ∂P, V z.2 - ∫ x, V x ∂P⟫ ^ 2 ∂(P.prod P) := by
  unfold covarianceHSNorm
  rw [Real.sq_sqrt (integral_nonneg fun ω ↦ integral_nonneg fun ω' ↦ sq_nonneg _),
    integral_prod _ (integrable_inner_centred_sq hV hVC)]

theorem inner_euclidean_eq {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪x, y⟫ = ∑ i, x i * y i := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]

theorem sum_sq_le_of_norm_le {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} {c : ℝ} (hx : ‖x‖ ≤ c) :
    ∑ i, x i ^ 2 ≤ c ^ 2 := by
  rw [← EuclideanSpace.real_norm_sq_eq]
  exact pow_le_pow_left₀ (norm_nonneg _) hx 2

theorem sum_sq_covarianceHSNorm_projectionVector_le (hK : 0 < K) {T : Ω → α}
    (hT : Measurable T) {f : α → EuclideanSpace ℝ (Fin N)} (hf : Measurable f)
    (hf1 : ∀ τ, ‖f τ‖ ≤ 1) :
    ∑ ε : Fin K × Fin N → Bool,
        covarianceHSNorm P (fun ω ↦ projectionVector ε (f (T ω))) ^ 2 ≤
      (Fintype.card (Fin K × Fin N → Bool) : ℝ) *
        (covarianceHSNorm P (fun ω ↦ f (T ω)) ^ 2 + 1280 / K) := by
  have hcoord : ∀ τ j, |f τ j| ≤ 1 := fun τ j ↦ abs_apply_le_of_norm_le (hf1 τ) j
  have hfj : ∀ j, Measurable fun τ ↦ f τ j := fun j ↦
    (EuclideanSpace.proj j).continuous.measurable.comp hf
  have hfi : ∀ j, Integrable (fun ω ↦ f (T ω) j) P := fun j ↦
    Integrable.of_bound ((hfj j).comp hT).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ (Real.norm_eq_abs _).trans_le (hcoord _ j))
  have hcfj : ∀ j, (∫ ω, f (T ω) ∂P) j = ∫ ω, f (T ω) j ∂P := fun j ↦ eval_integral_piLp hfi j
  have hcf : ‖∫ ω, f (T ω) ∂P‖ ≤ 1 := by
    have := norm_integral_le_of_norm_le_const (μ := P) (ae_of_all _ fun ω ↦ hf1 (T ω))
    rwa [probReal_univ, mul_one] at this
  set x : Ω → Fin N → ℝ := fun ω j ↦ f (T ω) j - ∫ ω', f (T ω') j ∂P with hx
  have hxm : ∀ j, Measurable fun ω ↦ x ω j := fun j ↦ ((hfj j).comp hT).sub measurable_const
  have hxf : ∀ ω j, x ω j = (f (T ω) - ∫ ω', f (T ω') ∂P) j := fun ω j ↦ by
    rw [PiLp.sub_apply, hcfj]
  have hxn : ∀ ω, ∑ j, x ω j ^ 2 ≤ 4 := fun ω ↦ by
    have h1 : ‖f (T ω) - ∫ ω', f (T ω') ∂P‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by linarith [hf1 (T ω)])
    have h2 := sum_sq_le_of_norm_le h1
    simp_rw [hxf]
    linarith
  have hinner : ∀ ω ω', ⟪f (T ω) - ∫ ω'', f (T ω'') ∂P, f (T ω') - ∫ ω'', f (T ω'') ∂P⟫ =
      ∑ j, x ω j * x ω' j := fun ω ω' ↦ by
    rw [inner_euclidean_eq]
    simp_rw [hxf]
  have hgi : ∀ (ε : Fin K × Fin N → Bool) a,
      Integrable (fun ω ↦ projectionVector ε (f (T ω)) a) P := fun ε a ↦
    Integrable.of_bound ((measurable_randomProjection ε a).comp (hf.comp hT)).aestronglyMeasurable
      (N * 1) (ae_of_all _ fun ω ↦ (Real.norm_eq_abs _).trans_le
        (abs_randomProjection_le hK ε (hcoord (T ω)) a))
  have hgc : ∀ (ε : Fin K × Fin N → Bool) ω,
      projectionVector ε (f (T ω)) - ∫ ω', projectionVector ε (f (T ω')) ∂P =
        toLp 2 (fun a ↦ randomProjection ε (x ω) a) := by
    intro ε ω
    refine PiLp.ext fun a ↦ ?_
    rw [PiLp.sub_apply, eval_integral_piLp (hgi ε) a, PiLp.toLp_apply]
    simp only [projectionVector_apply]
    rw [integral_randomProjection ε (F := fun ω ↦ ofLp (f (T ω))) hfi a,
      ← randomProjection_sub]
  have hb : ∀ (ε : Fin K × Fin N → Bool) ω, ‖projectionVector ε (f (T ω))‖ ≤ √K * N :=
    fun ε ω ↦ norm_projectionVector_le hK ε (hf1 _)
  have hgm : ∀ ε : Fin K × Fin N → Bool,
      StronglyMeasurable fun ω ↦ projectionVector ε (f (T ω)) := fun ε ↦
    ((measurable_projectionVector ε).comp (hf.comp hT)).stronglyMeasurable
  have hpt : ∀ (ε : Fin K × Fin N → Bool) (z : Ω × Ω),
      ⟪projectionVector ε (f (T z.1)) - ∫ ω', projectionVector ε (f (T ω')) ∂P,
        projectionVector ε (f (T z.2)) - ∫ ω', projectionVector ε (f (T ω')) ∂P⟫ ^ 2 =
      (∑ a, randomProjection ε (x z.1) a * randomProjection ε (x z.2) a) ^ 2 := by
    intro ε z
    rw [hgc, hgc, inner_euclidean_eq]
  have hcov : ∀ ε : Fin K × Fin N → Bool,
      covarianceHSNorm P (fun ω ↦ projectionVector ε (f (T ω))) ^ 2 =
        ∫ z, (∑ a, randomProjection ε (x z.1) a * randomProjection ε (x z.2) a) ^ 2
          ∂(P.prod P) := fun ε ↦ by
    rw [covarianceHSNorm_sq_eq (hgm ε) (hb ε)]
    exact integral_congr_ae (ae_of_all _ fun z ↦ hpt ε z)
  have hint : ∀ ε : Fin K × Fin N → Bool, Integrable (fun z : Ω × Ω ↦
      (∑ a, randomProjection ε (x z.1) a * randomProjection ε (x z.2) a) ^ 2) (P.prod P) :=
    fun ε ↦ (integrable_inner_centred_sq (hgm ε) (hb ε)).congr (ae_of_all _ fun z ↦ hpt ε z)
  have hFm : StronglyMeasurable fun ω ↦ f (T ω) := (hf.comp hT).stronglyMeasurable
  have hintf : Integrable (fun z : Ω × Ω ↦ (∑ j, x z.1 j * x z.2 j) ^ 2) (P.prod P) :=
    (integrable_inner_centred_sq hFm (C := 1) fun ω ↦ hf1 _).congr
      (ae_of_all _ fun z ↦ by simp only; rw [hinner])
  have hcovf : covarianceHSNorm P (fun ω ↦ f (T ω)) ^ 2 =
      ∫ z, (∑ j, x z.1 j * x z.2 j) ^ 2 ∂(P.prod P) := by
    rw [covarianceHSNorm_sq_eq hFm (C := 1) fun ω ↦ hf1 _]
    exact integral_congr_ae (ae_of_all _ fun z ↦ by simp only; rw [hinner])
  have hK' : (0 : ℝ) < K := Nat.cast_pos.2 hK
  have hcard : (0 : ℝ) ≤ Fintype.card (Fin K × Fin N → Bool) := card_fun_bool_pos.le
  have hptw : ∀ z : Ω × Ω, ∑ ε : Fin K × Fin N → Bool,
      (∑ a, randomProjection ε (x z.1) a * randomProjection ε (x z.2) a) ^ 2 ≤
      (Fintype.card (Fin K × Fin N → Bool) : ℝ) *
        ((∑ j, x z.1 j * x z.2 j) ^ 2 + 1280 / K) := fun z ↦ by
    refine (sum_sq_inner_randomProjection_le (x z.1) (x z.2) hK).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hcard)
    have h1 := hxn z.1
    have h2 := hxn z.2
    have h3 : 0 ≤ ∑ j, x z.1 j ^ 2 := Finset.sum_nonneg fun j _ ↦ sq_nonneg _
    have h4 : 0 ≤ ∑ j, x z.2 j ^ 2 := Finset.sum_nonneg fun j _ ↦ sq_nonneg _
    rw [div_le_div_iff_of_pos_right hK']
    nlinarith
  calc ∑ ε : Fin K × Fin N → Bool,
        covarianceHSNorm P (fun ω ↦ projectionVector ε (f (T ω))) ^ 2 =
        ∑ ε : Fin K × Fin N → Bool, ∫ z,
          (∑ a, randomProjection ε (x z.1) a * randomProjection ε (x z.2) a) ^ 2
            ∂(P.prod P) := Finset.sum_congr rfl fun ε _ ↦ hcov ε
    _ = ∫ z, ∑ ε : Fin K × Fin N → Bool,
          (∑ a, randomProjection ε (x z.1) a * randomProjection ε (x z.2) a) ^ 2
            ∂(P.prod P) := (integral_finsetSum _ fun ε _ ↦ hint ε).symm
    _ ≤ ∫ z, (Fintype.card (Fin K × Fin N → Bool) : ℝ) *
          ((∑ j, x z.1 j * x z.2 j) ^ 2 + 1280 / K) ∂(P.prod P) :=
        integral_mono (integrable_finsetSum _ fun ε _ ↦ hint ε)
          ((hintf.add (integrable_const _)).const_mul _) hptw
    _ = (Fintype.card (Fin K × Fin N → Bool) : ℝ) *
          (covarianceHSNorm P (fun ω ↦ f (T ω)) ^ 2 + 1280 / K) := by
        rw [integral_const_mul, integral_add hintf (integrable_const _), integral_const,
          probReal_univ, one_smul, hcovf]

theorem sum_integral_indicator_randomProjection_le (hK : 0 < K) {T : Ω → α}
    (hT : Measurable T) {f : α → EuclideanSpace ℝ (Fin N)} (hf : Measurable f)
    (hf1 : ∀ τ, ‖f τ‖ ≤ 1) (a : Fin K) {r : ℝ} (hr : 0 ≤ r) :
    ∑ ε : Fin K × Fin N → Bool,
        ∫ ω, (if r < |randomProjection ε (ofLp (f (T ω))) a| then (1 : ℝ) else 0) ∂P ≤
      (Fintype.card (Fin K × Fin N → Bool) : ℝ) * (2 * exp (-(r ^ 2 / 2))) := by
  have hm : ∀ ε : Fin K × Fin N → Bool,
      Measurable fun ω ↦ randomProjection ε (ofLp (f (T ω))) a := fun ε ↦
    (measurable_randomProjection ε a).comp (hf.comp hT)
  have hi : ∀ ε : Fin K × Fin N → Bool, Integrable
      (fun ω ↦ if r < |randomProjection ε (ofLp (f (T ω))) a| then (1 : ℝ) else 0) P :=
    fun ε ↦ Integrable.of_bound (Measurable.ite
      (measurableSet_lt measurable_const (continuous_abs.measurable.comp (hm ε)))
      measurable_const measurable_const).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by split_ifs <;> simp)
  rw [← integral_finsetSum _ fun ε _ ↦ hi ε]
  calc ∫ ω, ∑ ε : Fin K × Fin N → Bool,
        (if r < |randomProjection ε (ofLp (f (T ω))) a| then (1 : ℝ) else 0) ∂P ≤
        ∫ _ω, (Fintype.card (Fin K × Fin N → Bool) : ℝ) * (2 * exp (-(r ^ 2 / 2))) ∂P :=
        integral_mono (integrable_finsetSum _ fun ε _ ↦ hi ε) (integrable_const _) fun ω ↦
          sum_indicator_randomProjection_le _
            ((sum_sq_le_of_norm_le (hf1 (T ω))).trans_eq (one_pow 2)) hK a hr
    _ = _ := by rw [integral_const, probReal_univ, one_smul]

theorem sum_integral_sq_sub_randomProjection_le (hK : 0 < K) {T : Ω → α}
    (hT : Measurable T) {f : α → EuclideanSpace ℝ (Fin N)} (hf : Measurable f)
    (hf1 : ∀ τ, ‖f τ‖ ≤ 1) (a : Fin K) (r : ℝ) :
    ∑ ε : Fin K × Fin N → Bool,
        ∫ ω, max (|randomProjection ε (ofLp (f (T ω))) a| - r) 0 ^ 2 ∂P ≤
      (Fintype.card (Fin K × Fin N → Bool) : ℝ) * (7 * exp (-r)) := by
  have hcoord : ∀ τ j, |f τ j| ≤ 1 := fun τ j ↦ abs_apply_le_of_norm_le (hf1 τ) j
  have hm : ∀ ε : Fin K × Fin N → Bool,
      Measurable fun ω ↦ randomProjection ε (ofLp (f (T ω))) a := fun ε ↦
    (measurable_randomProjection ε a).comp (hf.comp hT)
  have hi : ∀ ε : Fin K × Fin N → Bool, Integrable
      (fun ω ↦ max (|randomProjection ε (ofLp (f (T ω))) a| - r) 0 ^ 2) P := fun ε ↦
    Integrable.of_bound ((((continuous_abs.measurable.comp (hm ε)).sub_const r).max
      measurable_const).pow_const
      2).aestronglyMeasurable ((N + |r|) ^ 2) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have h1 := abs_randomProjection_le hK ε (hcoord (T ω)) a
        have h2 := neg_abs_le r
        exact pow_le_pow_left₀ (le_max_right _ _)
          (max_le (by linarith) (by positivity)) 2)
  rw [← integral_finsetSum _ fun ε _ ↦ hi ε]
  calc ∫ ω, ∑ ε : Fin K × Fin N → Bool,
        max (|randomProjection ε (ofLp (f (T ω))) a| - r) 0 ^ 2 ∂P ≤
        ∫ _ω, (Fintype.card (Fin K × Fin N → Bool) : ℝ) * (7 * exp (-r)) ∂P :=
        integral_mono (integrable_finsetSum _ fun ε _ ↦ hi ε) (integrable_const _) fun ω ↦
          sum_sq_sub_randomProjection_le _
            ((sum_sq_le_of_norm_le (hf1 (T ω))).trans_eq (one_pow 2)) hK a r
    _ = _ := by rw [integral_const, probReal_univ, one_smul]

end B0142
