module

public import B0197.Embedding.GradientContinuity
public import B0197.Embedding.GradientDecay
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty

@[expose] public section

namespace B0197

open Statements MeasureTheory Filter Topology

noncomputable section

variable {k : ℕ}

abbrev HorizontalSpace (k : ℕ) := EuclideanSpace ℝ (Fin k ⊕ Fin k)

abbrev HorizontalFields (k : ℕ) := ZeroAtInftyContinuousMap (Heis k) (HorizontalSpace k)

def horizontalEquiv (k : ℕ) : ((Fin k → ℝ) × (Fin k → ℝ)) ≃L[ℝ] HorizontalSpace k :=
  ((LinearEquiv.sumArrowLequivProdArrow (Fin k) (Fin k) ℝ ℝ).symm.trans
    (WithLp.linearEquiv 2 ℝ (Fin k ⊕ Fin k → ℝ)).symm).toContinuousLinearEquiv

theorem horizontalEquiv_apply_inl (p : (Fin k → ℝ) × (Fin k → ℝ)) (i : Fin k) :
    horizontalEquiv k p (Sum.inl i) = p.1 i := rfl

theorem horizontalEquiv_apply_inr (p : (Fin k → ℝ) × (Fin k → ℝ)) (i : Fin k) :
    horizontalEquiv k p (Sum.inr i) = p.2 i := rfl

theorem norm_horizontalEquiv (p : (Fin k → ℝ) × (Fin k → ℝ)) :
    ‖horizontalEquiv k p‖ = horizNorm p := by
  rw [EuclideanSpace.norm_eq, horizNorm, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  simp only [horizontalEquiv_apply_inl, horizontalEquiv_apply_inr, Real.norm_eq_abs, sq_abs]

theorem norm_clm_le_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : EuclideanSpace ℝ ι →L[ℝ] ℝ) : ‖T‖ ≤ ∑ s, |T (EuclideanSpace.single s 1)| := by
  refine T.opNorm_le_bound (Finset.sum_nonneg fun _ _ => abs_nonneg _) fun v => ?_
  have hv : v = ∑ s, v s • EuclideanSpace.single s (1 : ℝ) := by
    conv_lhs => rw [← (EuclideanSpace.basisFun ι ℝ).sum_repr v]
    simp only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
  have h1 : T v = ∑ s, v s * T (EuclideanSpace.single s 1) := by
    conv_lhs => rw [hv]
    simp only [map_sum, map_smul, smul_eq_mul]
  rw [h1, Real.norm_eq_abs, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  rw [abs_mul, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [← Real.norm_eq_abs]
  exact PiLp.norm_apply_le v s

def gradientFunctional (a : Test k) (x : Heis k) : HorizontalSpace k →L[ℝ] ℝ :=
  (testGradient a x).comp (horizontalEquiv k).symm.toContinuousLinearMap

theorem gradientFunctional_apply (a : Test k) (x : Heis k) (v : HorizontalSpace k) :
    gradientFunctional a x v = synthesisDeriv a x ((horizontalEquiv k).symm v) := rfl

def horizontalGradient (a : Test k) (x : Heis k) : HorizontalSpace k :=
  (InnerProductSpace.toDual ℝ (HorizontalSpace k)).symm (gradientFunctional a x)

theorem inner_horizontalGradient (a : Test k) (x : Heis k) (p : (Fin k → ℝ) × (Fin k → ℝ)) :
    inner ℝ (horizontalGradient a x) (horizontalEquiv k p) = synthesisDeriv a x p := by
  rw [horizontalGradient, InnerProductSpace.toDual_symm_apply, gradientFunctional_apply,
    ContinuousLinearEquiv.symm_apply_apply]

theorem norm_horizontalGradient (a : Test k) (x : Heis k) :
    ‖horizontalGradient a x‖ = ‖gradientFunctional a x‖ :=
  LinearIsometryEquiv.norm_map _ _

theorem norm_horizontalGradient_le_iff (a : Test k) (x : Heis k) {M : ℝ} (hM : 0 ≤ M) :
    ‖horizontalGradient a x‖ ≤ M ↔
      ∀ p : (Fin k → ℝ) × (Fin k → ℝ), ‖synthesisDeriv a x p‖ ≤ M * horizNorm p := by
  rw [norm_horizontalGradient, ContinuousLinearMap.opNorm_le_iff hM]
  constructor
  · intro h p
    have := h (horizontalEquiv k p)
    rwa [gradientFunctional_apply, ContinuousLinearEquiv.symm_apply_apply,
      norm_horizontalEquiv] at this
  · intro h v
    have := h ((horizontalEquiv k).symm v)
    rwa [← norm_horizontalEquiv, ContinuousLinearEquiv.apply_symm_apply] at this

theorem testBall_iff_gradient (hk : 0 < k) (a : Test k) : a ∈ testBall k ↔
    ∃ M : ℝ, 0 ≤ M ∧ √(testNormSq a) + M ≤ 1 ∧ ∀ x : Heis k, ‖horizontalGradient a x‖ ≤ M := by
  rw [testBall_iff hk]
  refine exists_congr fun M => ?_
  constructor
  · rintro ⟨hM0, h1, h2⟩
    exact ⟨hM0, h1, fun x => (norm_horizontalGradient_le_iff a x hM0).2 (h2 x)⟩
  · rintro ⟨hM0, h1, h2⟩
    exact ⟨hM0, h1, fun x => (norm_horizontalGradient_le_iff a x hM0).1 (h2 x)⟩

theorem continuous_horizontalGradient (hk : 0 < k) (a : Test k) :
    Continuous (horizontalGradient a) := by
  refine (InnerProductSpace.toDual ℝ (HorizontalSpace k)).symm.continuous.comp ?_
  refine continuous_clm_apply.2 fun v => ?_
  exact continuous_synthesisDeriv hk a _

theorem tendsto_horizontalGradient_cocompact (hk : 0 < k) (a : Test k) :
    Tendsto (horizontalGradient a) (cocompact (Heis k)) (𝓝 0) := by
  have h := tendsto_finsetSum (Finset.univ : Finset (Fin k ⊕ Fin k)) fun s _ =>
    (tendsto_synthesisDeriv_cocompact hk a
      ((horizontalEquiv k).symm (EuclideanSpace.single s 1))).abs
  simp only [abs_zero, Finset.sum_const_zero] at h
  refine squeeze_zero_norm (fun x => ?_) h
  rw [norm_horizontalGradient]
  exact norm_clm_le_sum _

def gradientField (hk : 0 < k) (a : Test k) : HorizontalFields k where
  toFun := horizontalGradient a
  continuous_toFun := continuous_horizontalGradient hk a
  zero_at_infty' := tendsto_horizontalGradient_cocompact hk a

theorem gradientField_apply (hk : 0 < k) (a : Test k) (x : Heis k) :
    gradientField hk a x = horizontalGradient a x := rfl

theorem integral_bumpDerivAt_mul_add (j : ℤ) (x : Heis k) (p : (Fin k → ℝ) × (Fin k → ℝ))
    (f g : Lp ℝ 2 (volume : Measure (Heis k))) :
    ∫ z, bumpDerivAt j x p z * (f + g : Lp ℝ 2 volume) z =
      (∫ z, bumpDerivAt j x p z * f z) + ∫ z, bumpDerivAt j x p z * g z := by
  rw [← integral_add (integrable_bumpDerivAt_mul j x p f) (integrable_bumpDerivAt_mul j x p g)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add f g] with z hz
  rw [hz, Pi.add_apply, mul_add]

theorem integral_bumpDerivAt_mul_smul (j : ℤ) (x : Heis k) (p : (Fin k → ℝ) × (Fin k → ℝ))
    (c : ℝ) (f : Lp ℝ 2 (volume : Measure (Heis k))) :
    ∫ z, bumpDerivAt j x p z * (c • f : Lp ℝ 2 volume) z =
      c * ∫ z, bumpDerivAt j x p z * f z := by
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul c f] with z hz
  rw [hz, Pi.smul_apply, smul_eq_mul]
  ring

theorem integral_bumpDerivAt_mul_zero (j : ℤ) (x : Heis k) (p : (Fin k → ℝ) × (Fin k → ℝ)) :
    ∫ z, bumpDerivAt j x p z * (0 : Lp ℝ 2 (volume : Measure (Heis k))) z = 0 := by
  have h := integral_bumpDerivAt_mul_smul j x p 0 0
  rw [zero_smul, zero_mul] at h
  exact h

theorem synthesisDeriv_add_test (a b : Test k) (x : Heis k) (p : (Fin k → ℝ) × (Fin k → ℝ)) :
    synthesisDeriv (a + b) x p = synthesisDeriv a x p + synthesisDeriv b x p := by
  unfold synthesisDeriv
  refine Finsupp.sum_add_index' (fun j => ?_) fun j f g => ?_
  · rw [integral_bumpDerivAt_mul_zero, mul_zero]
  · rw [integral_bumpDerivAt_mul_add, mul_add]

theorem synthesisDeriv_smul_test (c : ℝ) (a : Test k) (x : Heis k)
    (p : (Fin k → ℝ) × (Fin k → ℝ)) :
    synthesisDeriv (c • a) x p = c * synthesisDeriv a x p := by
  unfold synthesisDeriv
  rw [Finsupp.sum_smul_index' (fun j => by rw [integral_bumpDerivAt_mul_zero, mul_zero]),
    Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_bumpDerivAt_mul_smul]
  ring

theorem gradientFunctional_add (a b : Test k) (x : Heis k) :
    gradientFunctional (a + b) x = gradientFunctional a x + gradientFunctional b x := by
  ext v
  simp only [add_apply, gradientFunctional_apply, synthesisDeriv_add_test]

theorem gradientFunctional_smul (c : ℝ) (a : Test k) (x : Heis k) :
    gradientFunctional (c • a) x = c • gradientFunctional a x := by
  ext v
  simp only [smul_apply, gradientFunctional_apply, synthesisDeriv_smul_test,
    smul_eq_mul]

theorem horizontalGradient_add (a b : Test k) (x : Heis k) :
    horizontalGradient (a + b) x = horizontalGradient a x + horizontalGradient b x := by
  simp only [horizontalGradient, gradientFunctional_add, map_add]

theorem horizontalGradient_smul (c : ℝ) (a : Test k) (x : Heis k) :
    horizontalGradient (c • a) x = c • horizontalGradient a x := by
  simp only [horizontalGradient, gradientFunctional_smul, map_smul]

def gradientFieldLinear (hk : 0 < k) :
    Test k →ₗ[ℝ] HorizontalFields k where
  toFun := gradientField hk
  map_add' a b := ZeroAtInftyContinuousMap.ext fun x => by
    rw [add_apply, gradientField_apply, gradientField_apply,
      gradientField_apply, horizontalGradient_add]
  map_smul' c a := ZeroAtInftyContinuousMap.ext fun x => by
    rw [smul_apply, gradientField_apply, gradientField_apply,
      RingHom.id_apply, horizontalGradient_smul]

abbrev LayerSpace (k : ℕ) := lp (fun _ : ℤ => Lp ℝ 2 (volume : Measure (Heis k))) 2

theorem memℓp_test (a : Test k) : Memℓp (fun j => a j) 2 :=
  (memℓp_zero (by
    refine a.support.finite_toSet.subset fun j hj => ?_
    simpa using hj)).of_exponent_ge zero_le

def layerSequence (k : ℕ) : Test k →ₗ[ℝ] LayerSpace k where
  toFun a := ⟨fun j => a j, memℓp_test a⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem layerSequence_apply (a : Test k) (j : ℤ) : layerSequence k a j = a j := rfl

theorem layerSequence_injective : Function.Injective (layerSequence k) := fun a b h =>
  Finsupp.ext fun j => by rw [← layerSequence_apply, h, layerSequence_apply]

theorem norm_layerSequence (a : Test k) : ‖layerSequence k a‖ = √(testNormSq a) := by
  have hp : 0 < (2 : ENNReal).toReal := by norm_num
  have h := lp.norm_rpow_eq_tsum hp (layerSequence k a)
  have h2 : (2 : ENNReal).toReal = ((2 : ℕ) : ℝ) := by norm_num
  simp only [h2, Real.rpow_natCast] at h
  rw [tsum_eq_sum (s := a.support) fun j hj => by
    rw [layerSequence_apply, Finsupp.notMem_support_iff.1 hj, norm_zero]; norm_num] at h
  simp only [layerSequence_apply] at h
  rw [testNormSq, Finsupp.sum, ← h, Real.sqrt_sq (norm_nonneg _)]

theorem inner_layerSequence (h : LayerSpace k) (a : Test k) :
    inner ℝ h (layerSequence k a) = a.sum fun j f => inner ℝ (h j) f := by
  rw [lp.inner_eq_tsum, Finsupp.sum, tsum_eq_sum (s := a.support) fun j hj => by
    rw [layerSequence_apply, Finsupp.notMem_support_iff.1 hj, inner_zero_right]]
  rfl

abbrev LayerFieldSum (k : ℕ) :=
  WithLp 1 (LayerSpace k × HorizontalFields k)

def testEmbedding (hk : 0 < k) : Test k →ₗ[ℝ] LayerFieldSum k :=
  (WithLp.linearEquiv 1 ℝ _).symm.toLinearMap ∘ₗ (layerSequence k).prod (gradientFieldLinear hk)

theorem testEmbedding_apply (hk : 0 < k) (a : Test k) :
    testEmbedding hk a = WithLp.toLp 1 (layerSequence k a, gradientField hk a) := rfl

theorem norm_gradientField_le_iff (hk : 0 < k) (a : Test k) {M : ℝ} (hM : 0 ≤ M) :
    ‖gradientField hk a‖ ≤ M ↔ ∀ x, ‖horizontalGradient a x‖ ≤ M := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm, BoundedContinuousFunction.norm_le hM]
  rfl

theorem norm_testEmbedding (hk : 0 < k) (a : Test k) :
    ‖testEmbedding hk a‖ = √(testNormSq a) + ‖gradientField hk a‖ := by
  rw [WithLp.prod_norm_eq_of_L1, testEmbedding_apply, WithLp.toLp_fst, WithLp.toLp_snd,
    norm_layerSequence]

theorem testBall_iff_norm (hk : 0 < k) (a : Test k) :
    a ∈ testBall k ↔ ‖testEmbedding hk a‖ ≤ 1 := by
  rw [testBall_iff_gradient hk, norm_testEmbedding]
  constructor
  · rintro ⟨M, hM0, h1, h2⟩
    have := (norm_gradientField_le_iff hk a hM0).2 h2
    linarith
  · intro h
    exact ⟨_, norm_nonneg _, h, (norm_gradientField_le_iff hk a (norm_nonneg _)).1 le_rfl⟩

theorem testEmbedding_injective (hk : 0 < k) : Function.Injective (testEmbedding hk) := by
  intro a b h
  apply layerSequence_injective
  have := congrArg (fun z : LayerFieldSum k => z.fst) h
  simpa only [testEmbedding_apply, WithLp.toLp_fst] using this

theorem abs_le_of_testBall (hk : 0 < k) (u : Test k →ₗ[ℝ] ℝ) {c : ℝ}
    (hu : ∀ a ∈ testBall k, |u a| ≤ c) (a : Test k) : |u a| ≤ c * ‖testEmbedding hk a‖ := by
  rcases (norm_nonneg (testEmbedding hk a)).eq_or_lt with hr | hr
  · have h0 : testEmbedding hk a = 0 := norm_eq_zero.1 hr.symm
    have ha : a = 0 := testEmbedding_injective hk (by rw [h0, map_zero])
    rw [← hr, mul_zero, ha, map_zero, abs_zero]
  · have hb : ‖testEmbedding hk a‖⁻¹ • a ∈ testBall k := by
      rw [testBall_iff_norm hk, map_smul, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.2 hr), inv_mul_cancel₀ hr.ne']
    have h1 := hu _ hb
    rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 hr)] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hr.le
    rw [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul] at h2
    linarith

section Product

variable (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B]
  [NormedSpace ℝ B]

def prodInl : A →L[ℝ] WithLp 1 (A × B) :=
  (WithLp.prodContinuousLinearEquiv 1 ℝ A B).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ A B)

def prodInr : B →L[ℝ] WithLp 1 (A × B) :=
  (WithLp.prodContinuousLinearEquiv 1 ℝ A B).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ A B)

theorem prodInl_apply (x : A) : prodInl A B x = WithLp.toLp 1 (x, 0) := rfl

theorem prodInr_apply (y : B) : prodInr A B y = WithLp.toLp 1 (0, y) := rfl

theorem norm_comp_prodInl_le (g : StrongDual ℝ (WithLp 1 (A × B))) :
    ‖g.comp (prodInl A B)‖ ≤ ‖g‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x =>
    (g.le_opNorm (prodInl A B x)).trans_eq (by rw [prodInl_apply, WithLp.norm_toLp_fst])

theorem norm_comp_prodInr_le (g : StrongDual ℝ (WithLp 1 (A × B))) :
    ‖g.comp (prodInr A B)‖ ≤ ‖g‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x =>
    (g.le_opNorm (prodInr A B x)).trans_eq (by rw [prodInr_apply, WithLp.norm_toLp_snd])

end Product

theorem exists_extension_of_injective {F E : Type*} [AddCommGroup F] [Module ℝ F]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (ι : F →ₗ[ℝ] E) (hι : Function.Injective ι)
    (u : F →ₗ[ℝ] ℝ) {c : ℝ} (hc : 0 ≤ c) (hu : ∀ a, |u a| ≤ c * ‖ι a‖) :
    ∃ g : StrongDual ℝ E, ‖g‖ ≤ c ∧ ∀ a, g (ι a) = u a := by
  have key : ∀ s : LinearMap.range ι,
      ‖(u ∘ₗ (LinearEquiv.ofInjective ι hι).symm.toLinearMap) s‖ ≤ c * ‖s‖ := by
    intro s
    obtain ⟨a, rfl⟩ := (LinearEquiv.ofInjective ι hι).surjective s
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      Real.norm_eq_abs]
    have h1 : ‖((LinearEquiv.ofInjective ι hι a : LinearMap.range ι) : E)‖ = ‖ι a‖ := by
      rw [LinearEquiv.ofInjective_apply]
    exact (hu a).trans_eq (by rw [← h1]; rfl)
  obtain ⟨g, hg, hgn⟩ := exists_extension_norm_eq (LinearMap.range ι)
    ((u ∘ₗ (LinearEquiv.ofInjective ι hι).symm.toLinearMap).mkContinuous c key)
  refine ⟨g, hgn.trans_le (LinearMap.mkContinuous_norm_le _ hc key), fun a => ?_⟩
  have h1 := hg (LinearEquiv.ofInjective ι hι a)
  rw [LinearEquiv.ofInjective_apply] at h1
  rw [h1, LinearMap.mkContinuous_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply]

theorem exists_dual_representation (hk : 0 < k) (u : Test k →ₗ[ℝ] ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hu : ∀ a ∈ testBall k, |u a| ≤ c) :
    ∃ (h : LayerSpace k) (Λ : StrongDual ℝ (HorizontalFields k)),
      ‖h‖ ≤ c ∧ ‖Λ‖ ≤ c ∧
        ∀ a : Test k, u a = inner ℝ h (layerSequence k a) + Λ (gradientField hk a) := by
  obtain ⟨g, hgn, hg⟩ := exists_extension_of_injective (testEmbedding hk)
    (testEmbedding_injective hk) u hc (abs_le_of_testBall hk u hu)
  refine ⟨(InnerProductSpace.toDual ℝ (LayerSpace k)).symm (g.comp (prodInl _ _)),
    g.comp (prodInr _ _), ?_, (norm_comp_prodInr_le _ _ g).trans hgn, fun a => ?_⟩
  · rw [LinearIsometryEquiv.norm_map]
    exact (norm_comp_prodInl_le _ _ g).trans hgn
  · have h2 : testEmbedding hk a =
        prodInl _ _ (layerSequence k a) + prodInr _ _ (gradientField hk a) := by
      rw [testEmbedding_apply, prodInl_apply, prodInr_apply, ← WithLp.toLp_add, Prod.mk_add_mk,
        add_zero, zero_add]
    rw [← hg a, h2, map_add, InnerProductSpace.toDual_symm_apply]
    rfl

theorem inner_layer_eq_of_representation (hk : 0 < k) {h : LayerSpace k}
    {Λ : StrongDual ℝ (HorizontalFields k)}
    (h0 : ∀ a : Test k, inner ℝ h (layerSequence k a) + Λ (gradientField hk a) = 0) (j : ℤ)
    (b : Lp ℝ 2 (volume : Measure (Heis k))) :
    inner ℝ (h j) b = -Λ (gradientField hk (Finsupp.single j b)) := by
  have := h0 (Finsupp.single j b)
  rw [inner_layerSequence] at this
  simp only [inner_zero_right, Finsupp.sum_single_index] at this
  linarith

end

end B0197
