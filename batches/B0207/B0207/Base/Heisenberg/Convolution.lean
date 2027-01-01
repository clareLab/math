module

public import B0207.Base.Heisenberg.DistributionalDerivative
public import B0207.Base.Heisenberg.HorizontalTranslate
public import B0207.Base.Heisenberg.LeftInvariantCommutator
public import Mathlib.Topology.UniformSpace.HeineCantor

@[expose] public section

namespace B0207

open MeasureTheory Set Metric Function
open scoped ContDiff

theorem exists_forall_dist_lt {X Y E : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [ProperSpace Y] [PseudoMetricSpace E] {G : X → Y → E} (hG : Continuous (uncurry G))
    {K : Set X} (hK : IsCompact K) (y₀ : Y) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r > 0, ∀ x ∈ K, ∀ y, dist y y₀ < r → dist (G x y) (G x y₀) < δ := by
  have hs : IsCompact (K ×ˢ closedBall y₀ 1) := hK.prod (isCompact_closedBall y₀ 1)
  obtain ⟨r, hr, h⟩ := Metric.uniformContinuousOn_iff.1
    (hs.uniformContinuousOn_of_continuous hG.continuousOn) δ hδ
  refine ⟨min r 1, lt_min hr one_pos, fun x hx y hy => ?_⟩
  have hy1 : y ∈ closedBall y₀ 1 := mem_closedBall.2 (hy.le.trans (min_le_right _ _))
  refine h (x, y) ⟨hx, hy1⟩ (x, y₀) ⟨hx, mem_closedBall_self zero_le_one⟩ ?_
  rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
  exact hy.trans_le (min_le_left _ _)

theorem realHeisenbergMul_zero (x : ℝ × ℝ × ℝ) : realHeisenbergMul x 0 = x := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [realHeisenbergMul]

theorem zero_realHeisenbergMul (x : ℝ × ℝ × ℝ) : realHeisenbergMul 0 x = x := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [realHeisenbergMul]

theorem neg_realHeisenbergMul (x y : ℝ × ℝ × ℝ) :
    -realHeisenbergMul x y = realHeisenbergMul (-y) (-x) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [realHeisenbergMul, Prod.fst_neg,
    Prod.snd_neg] <;> ring

theorem realHeisenbergMul_neg_mul (x y : ℝ × ℝ × ℝ) :
    realHeisenbergMul (realHeisenbergMul x (-y)) y = x := by
  have h := realHeisenbergMul_neg_right (-y) x
  rwa [neg_neg] at h

theorem horizontalPoint_neg (t : ℝ) (v : ℝ × ℝ) :
    horizontalPoint (-t • v) = -horizontalPoint (t • v) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [horizontalPoint]

noncomputable def convolutionKernel (η : ℝ × ℝ × ℝ → ℝ) (x : ℝ × ℝ × ℝ) :
    ℝ × ℝ × ℝ → ℝ :=
  fun y => η (realHeisenbergMul y (-x))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def heisenbergConvolution (η : ℝ × ℝ × ℝ → ℝ) (F : ℝ × ℝ × ℝ → E)
    (x : ℝ × ℝ × ℝ) : E :=
  ∫ y, convolutionKernel η x y • F y

theorem convolutionKernel_mul_neg (η : ℝ × ℝ × ℝ → ℝ) (x h y : ℝ × ℝ × ℝ) :
    convolutionKernel η x (realHeisenbergMul y (-h)) =
      convolutionKernel η (realHeisenbergMul x h) y := by
  simp only [convolutionKernel]
  rw [realHeisenbergMul_assoc, neg_realHeisenbergMul]

theorem contDiff_convolutionKernel {η : ℝ × ℝ × ℝ → ℝ} (hη : ContDiff ℝ ∞ η)
    (x : ℝ × ℝ × ℝ) : ContDiff ℝ ∞ (convolutionKernel η x) :=
  contDiff_comp_realHeisenbergMul_right hη (-x)

theorem hasCompactSupport_convolutionKernel {η : ℝ × ℝ × ℝ → ℝ} (hη : HasCompactSupport η)
    (x : ℝ × ℝ × ℝ) : HasCompactSupport (convolutionKernel η x) :=
  hasCompactSupport_comp_realHeisenbergMul_right hη (-x)

theorem nonneg_convolutionKernel {η : ℝ × ℝ × ℝ → ℝ} (hη : ∀ y, 0 ≤ η y) (x y : ℝ × ℝ × ℝ) :
    0 ≤ convolutionKernel η x y :=
  hη _

theorem integral_convolutionKernel (η : ℝ × ℝ × ℝ → ℝ) (x : ℝ × ℝ × ℝ) :
    ∫ y, convolutionKernel η x y = ∫ y, η y :=
  integral_realHeisenbergMul_right (-x) η

theorem heisenbergConvolution_eq (η : ℝ × ℝ × ℝ → ℝ) (F : ℝ × ℝ × ℝ → E) (x : ℝ × ℝ × ℝ) :
    heisenbergConvolution η F x = ∫ y, η y • F (realHeisenbergMul y x) := by
  rw [heisenbergConvolution, ← integral_realHeisenbergMul_right x]
  congr 1
  funext y
  simp only [convolutionKernel]
  rw [realHeisenbergMul_neg_right]

theorem norm_heisenbergConvolution_sub_le [CompleteSpace E] {η : ℝ × ℝ × ℝ → ℝ}
    (hη : Continuous η) (hηc : HasCompactSupport η) (hη0 : ∀ y, 0 ≤ η y) (hη1 : ∫ y, η y = 1)
    {F : ℝ × ℝ × ℝ → E} (hF : Continuous F) (x : ℝ × ℝ × ℝ) {δ : ℝ}
    (hδ : ∀ y ∈ tsupport η, ‖F (realHeisenbergMul y x) - F x‖ ≤ δ) :
    ‖heisenbergConvolution η F x - F x‖ ≤ δ := by
  have hi1 : Integrable fun y => η y • F (realHeisenbergMul y x) :=
    integrable_smul_of_hasCompactSupport (hF.comp (continuous_realHeisenbergMul_right x)) hη hηc
  have hηi : Integrable η := hη.integrable_of_hasCompactSupport hηc
  have hi2 : Integrable fun y => η y • F x := hηi.smul_const (F x)
  have e : heisenbergConvolution η F x - F x =
      ∫ y, η y • (F (realHeisenbergMul y x) - F x) := by
    rw [heisenbergConvolution_eq]
    simp_rw [smul_sub]
    rw [integral_sub hi1 hi2, integral_smul_const, hη1, one_smul]
  rw [e]
  have hδ0 : ∀ y, ‖η y • (F (realHeisenbergMul y x) - F x)‖ ≤ η y * δ := fun y => by
    rw [norm_smul, Real.norm_of_nonneg (hη0 y)]
    by_cases hy : η y = 0
    · rw [hy, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (hδ y (subset_tsupport η hy)) (hη0 y)
  calc ‖∫ y, η y • (F (realHeisenbergMul y x) - F x)‖ ≤ ∫ y, η y * δ :=
        norm_integral_le_of_norm_le (hηi.mul_const δ) (Filter.Eventually.of_forall hδ0)
    _ = δ := by rw [integral_mul_const, hη1, one_mul]

theorem distributionalDerivative_comp_horizontalPoint (v : ℝ × ℝ) (F : ℝ × ℝ × ℝ → E)
    {φ : ℝ × ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (t : ℝ) :
    distributionalDerivative v (fun x => F (realHeisenbergMul x (horizontalPoint (t • v)))) φ =
      distributionalDerivative v F
        (fun y => φ (realHeisenbergMul y (horizontalPoint (-t • v)))) := by
  simp only [distributionalDerivative]
  rw [leftInvariantField_comp_horizontalPoint_fun (hφ.differentiable one_ne_zero) v (-t)]
  congr 1
  rw [← integral_realHeisenbergMul_right (horizontalPoint (t • v))
    (fun y => leftInvariantField v φ (realHeisenbergMul y (horizontalPoint (-t • v))) • F y)]
  simp only [realHeisenbergMul_horizontalPoint_neg]

theorem convolutionKernel_horizontalPoint (η : ℝ × ℝ × ℝ → ℝ) (x : ℝ × ℝ × ℝ) (v : ℝ × ℝ)
    (t : ℝ) :
    (fun y => convolutionKernel η x (realHeisenbergMul y (horizontalPoint (-t • v)))) =
      convolutionKernel η (realHeisenbergMul x (horizontalPoint (t • v))) := by
  funext y
  rw [horizontalPoint_neg, convolutionKernel_mul_neg]

theorem hasDerivAt_heisenbergConvolution {η : ℝ × ℝ × ℝ → ℝ} (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η) {F : ℝ × ℝ × ℝ → E} (hF : Continuous F) (x : ℝ × ℝ × ℝ)
    (v : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (fun s => heisenbergConvolution η F (realHeisenbergMul x (horizontalPoint (s • v))))
      (distributionalDerivative v F
        (convolutionKernel η (realHeisenbergMul x (horizontalPoint (t • v))))) t := by
  have h1 : ContDiff ℝ 1 (convolutionKernel η x) :=
    (contDiff_convolutionKernel hη x).of_le (by exact_mod_cast le_top)
  have key := hasDerivAt_integral_horizontalTranslate hF h1
    (hasCompactSupport_convolutionKernel hηc x) v t
  rw [distributionalDerivative_comp_horizontalPoint v F h1 t,
    convolutionKernel_horizontalPoint] at key
  convert key using 1
  funext s
  rw [integral_smul_horizontalTranslate, heisenbergConvolution]
  congr 1
  funext y
  rw [← convolutionKernel_horizontalPoint η x v s]

omit [NormedSpace ℝ E] in
theorem exists_forall_norm_sub_lt {F : ℝ × ℝ × ℝ → E} (hF : Continuous F)
    {K : Set (ℝ × ℝ × ℝ)} (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r > 0, ∀ x ∈ K, ∀ y, ‖y‖ < r → ‖F (realHeisenbergMul y x) - F x‖ < δ := by
  have hG : Continuous (uncurry fun (x y : ℝ × ℝ × ℝ) => F (realHeisenbergMul y x)) :=
    hF.comp (continuous_realHeisenbergMul.comp continuous_swap)
  obtain ⟨r, hr, h⟩ := exists_forall_dist_lt hG hK 0 hδ
  refine ⟨r, hr, fun x hx y hy => ?_⟩
  have := h x hx y (by rwa [dist_zero_right])
  rwa [zero_realHeisenbergMul, dist_eq_norm] at this

theorem convolutionKernel_eq_zero_of_notMem (η : ℝ × ℝ × ℝ → ℝ) {x : ℝ × ℝ × ℝ}
    {K : Set (ℝ × ℝ × ℝ)} (hx : x ∈ K) {y : ℝ × ℝ × ℝ}
    (hy : y ∉ (fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => realHeisenbergMul p.1 p.2) ''
      (tsupport η ×ˢ K)) :
    convolutionKernel η x y = 0 := by
  by_contra h0
  exact hy ⟨(realHeisenbergMul y (-x), x), ⟨subset_tsupport η h0, hx⟩,
    realHeisenbergMul_neg_mul y x⟩

theorem exists_forall_abs_convolutionKernel_sub_lt {η : ℝ × ℝ × ℝ → ℝ} (hη : Continuous η)
    (hηc : HasCompactSupport η) (x₀ : ℝ × ℝ × ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r > 0, ∀ x, dist x x₀ < r → ∀ y,
      |convolutionKernel η x y - convolutionKernel η x₀ y| < δ := by
  set K := (fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => realHeisenbergMul p.1 p.2) ''
    (tsupport η ×ˢ closedBall x₀ 1)
  have hK : IsCompact K :=
    (hηc.isCompact.prod (isCompact_closedBall x₀ 1)).image continuous_realHeisenbergMul
  have hG : Continuous (uncurry fun (y x : ℝ × ℝ × ℝ) => convolutionKernel η x y) := by
    simp only [convolutionKernel]
    exact hη.comp (continuous_realHeisenbergMul.comp (continuous_fst.prodMk continuous_snd.neg))
  obtain ⟨r, hr, h⟩ := exists_forall_dist_lt hG hK x₀ hδ
  refine ⟨min r 1, lt_min hr one_pos, fun x hx y => ?_⟩
  by_cases hy : y ∈ K
  · have := h y hy x (hx.trans_le (min_le_left _ _))
    rwa [Real.dist_eq] at this
  · have hx1 : x ∈ closedBall x₀ 1 := mem_closedBall.2 (hx.le.trans (min_le_right _ _))
    rw [convolutionKernel_eq_zero_of_notMem η hx1 hy,
      convolutionKernel_eq_zero_of_notMem η (mem_closedBall_self zero_le_one) hy, sub_zero,
      abs_zero]
    exact hδ

end B0207
