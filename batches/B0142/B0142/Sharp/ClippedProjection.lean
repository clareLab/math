module

public import B0142.Sharp.Clipping
public import B0142.Sharp.ProjectionCovariance

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory Real Set Filter Topology WithLp
open scoped ENNReal RealInnerProductSpace

theorem abs_clip_le (x : ℝ) {L : ℝ} (hL : 0 ≤ L) : |max (-L) (min x L)| ≤ L := by
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

theorem abs_clip_le_abs (x : ℝ) {L : ℝ} (hL : 0 ≤ L) : |max (-L) (min x L)| ≤ |x| := by
  rcases le_total x L with h | h
  · rw [min_eq_left h]
    rcases le_total (-L) x with h' | h'
    · rw [max_eq_right h']
    · rw [max_eq_left h', abs_neg, abs_of_nonneg hL, abs_of_nonpos (by linarith)]
      linarith
  · rw [min_eq_right h, max_eq_right (by linarith), abs_of_nonneg hL,
      abs_of_nonneg (by linarith)]
    exact h

theorem abs_sub_clip_eq (x : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    |x - max (-L) (min x L)| = max (|x| - L) 0 := by
  rw [sub_clip_eq x hL]
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h, max_eq_right (by linarith : -x - L ≤ 0), sub_zero,
      abs_of_nonneg (le_max_right _ _)]
  · rw [abs_of_nonpos h, max_eq_right (by linarith : x - L ≤ 0), zero_sub, abs_neg,
      abs_of_nonneg (le_max_right _ _)]

variable {K N : ℕ}

noncomputable def clippedProjection (L : ℝ) (ε : Fin K × Fin N → Bool)
    (x : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin K) :=
  toLp 2 fun a ↦ max (-L) (min (randomProjection ε (ofLp x) a) L)

theorem clippedProjection_apply (L : ℝ) (ε : Fin K × Fin N → Bool)
    (x : EuclideanSpace ℝ (Fin N)) (a : Fin K) :
    clippedProjection L ε x a = max (-L) (min (randomProjection ε (ofLp x) a) L) := rfl

theorem measurable_clippedProjection (L : ℝ) (ε : Fin K × Fin N → Bool) :
    Measurable (clippedProjection (K := K) L ε) :=
  (measurable_toLp 2 _).comp (measurable_pi_iff.2 fun a ↦
    measurable_const.max ((measurable_randomProjection ε a).min measurable_const))

theorem norm_clippedProjection_le {L : ℝ} (hL : 0 ≤ L) (ε : Fin K × Fin N → Bool)
    (x : EuclideanSpace ℝ (Fin N)) : ‖clippedProjection L ε x‖ ≤ √K * L := by
  rw [EuclideanSpace.norm_eq]
  calc √(∑ a, ‖clippedProjection L ε x a‖ ^ 2) ≤ √(∑ _a : Fin K, L ^ 2) :=
        Real.sqrt_le_sqrt (Finset.sum_le_sum fun a _ ↦ by
          rw [Real.norm_eq_abs, clippedProjection_apply]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_clip_le _ hL) 2)
    _ = √K * L := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hL]

theorem norm_sq_clippedProjection_le {L : ℝ} (hL : 0 ≤ L) (ε : Fin K × Fin N → Bool)
    (x : EuclideanSpace ℝ (Fin N)) :
    ‖clippedProjection L ε x‖ ^ 2 ≤ ‖projectionVector ε x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  rw [clippedProjection_apply, projectionVector_apply, ← sq_abs,
    ← sq_abs (randomProjection ε (ofLp x) a)]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_clip_le_abs _ hL) 2

theorem norm_sq_sub_clippedProjection_eq {L : ℝ} (hL : 0 ≤ L) (ε : Fin K × Fin N → Bool)
    (x : EuclideanSpace ℝ (Fin N)) :
    ‖projectionVector ε x - clippedProjection L ε x‖ ^ 2 =
      ∑ a, max (|randomProjection ε (ofLp x) a| - L) 0 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [PiLp.sub_apply, projectionVector_apply, clippedProjection_apply, ← sq_abs,
    abs_sub_clip_eq _ hL]

variable {d : ℕ} {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] {P : Measure Ω}
  [IsProbabilityMeasure P] {T : Ω → α} {G : Ω → EuclideanSpace ℝ (Fin d)}
  {χ : α → EuclideanSpace ℝ (Fin d)}

theorem covarianceHSNorm_clippedProjection_le (hK : 0 < K) (hT : Measurable T)
    {f : α → EuclideanSpace ℝ (Fin N)} (hf : Measurable f) (hf1 : ∀ τ, ‖f τ‖ ≤ 1) {L : ℝ}
    (hL : 0 ≤ L) (ε : Fin K × Fin N → Bool) :
    covarianceHSNorm P (fun ω ↦ clippedProjection L ε (f (T ω))) ≤
      covarianceHSNorm P (fun ω ↦ projectionVector ε (f (T ω))) +
        2 * √((∑ a, ∫ ω, max (|randomProjection ε (ofLp (f (T ω))) a| - L) 0 ^ 2 ∂P) *
          ∫ ω, ‖projectionVector ε (f (T ω))‖ ^ 2 ∂P) := by
  set C : ℝ := √K * N + √K * L with hC
  have hC1 : 0 ≤ √K * N := by positivity
  have hC2 : 0 ≤ √K * L := by positivity
  have hVm : Measurable fun ω ↦ projectionVector ε (f (T ω)) :=
    (measurable_projectionVector ε).comp (hf.comp hT)
  have hWm : Measurable fun ω ↦ clippedProjection L ε (f (T ω)) :=
    (measurable_clippedProjection L ε).comp (hf.comp hT)
  have hVC : ∀ ω, ‖projectionVector ε (f (T ω))‖ ≤ C := fun ω ↦
    (norm_projectionVector_le hK ε (hf1 _)).trans (le_add_of_nonneg_right hC2)
  have hWC : ∀ ω, ‖clippedProjection L ε (f (T ω))‖ ≤ C := fun ω ↦
    (norm_clippedProjection_le hL ε _).trans (le_add_of_nonneg_left hC1)
  have h := abs_covarianceHSNorm_sub_le (P := P) hWm.stronglyMeasurable hVm.stronglyMeasurable
    hWC hVC
  have hcoord : ∀ τ j, |f τ j| ≤ 1 := fun τ j ↦ abs_apply_le_of_norm_le (hf1 τ) j
  have hei : ∀ a, Integrable
      (fun ω ↦ max (|randomProjection ε (ofLp (f (T ω))) a| - L) 0 ^ 2) P := fun a ↦
    Integrable.of_bound ((((continuous_abs.measurable.comp
      ((measurable_randomProjection ε a).comp (hf.comp hT))).sub_const L).max
        measurable_const).pow_const 2).aestronglyMeasurable ((N : ℝ) ^ 2)
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have h1 := abs_randomProjection_le hK ε (hcoord (T ω)) a
        exact pow_le_pow_left₀ (le_max_right _ _) (max_le (by linarith) (Nat.cast_nonneg _)) 2)
  have hE : ∫ ω, ‖clippedProjection L ε (f (T ω)) - projectionVector ε (f (T ω))‖ ^ 2 ∂P =
      ∑ a, ∫ ω, max (|randomProjection ε (ofLp (f (T ω))) a| - L) 0 ^ 2 ∂P := by
    rw [← integral_finsetSum _ fun a _ ↦ hei a]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    simp only
    rw [norm_sub_rev, norm_sq_sub_clippedProjection_eq hL ε]
  have hsq : ∀ (g : Ω → EuclideanSpace ℝ (Fin K)), Measurable g → (∀ ω, ‖g ω‖ ≤ C) →
      Integrable (fun ω ↦ ‖g ω‖ ^ 2) P := fun g hg hgC ↦
    Integrable.of_bound (hg.norm.pow_const 2).aestronglyMeasurable (C ^ 2)
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hgC ω) 2)
  have hWV : ∫ ω, ‖clippedProjection L ε (f (T ω))‖ ^ 2 ∂P ≤
      ∫ ω, ‖projectionVector ε (f (T ω))‖ ^ 2 ∂P :=
    integral_mono (hsq _ hWm hWC) (hsq _ hVm hVC) fun ω ↦ norm_sq_clippedProjection_le hL ε _
  rw [hE] at h
  set A := ∑ a, ∫ ω, max (|randomProjection ε (ofLp (f (T ω))) a| - L) 0 ^ 2 ∂P with hA
  set B := ∫ ω, ‖projectionVector ε (f (T ω))‖ ^ 2 ∂P with hB
  set W := ∫ ω, ‖clippedProjection L ε (f (T ω))‖ ^ 2 ∂P with hW
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun a _ ↦ integral_nonneg fun ω ↦ sq_nonneg _
  have h2 : √(2 * A * (W + B)) ≤ 2 * √(A * B) := by
    have e : 2 * √(A * B) = √(4 * (A * B)) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    rw [e]
    exact Real.sqrt_le_sqrt (by nlinarith [mul_le_mul_of_nonneg_left hWV hA0])
  have h3 := (abs_le.1 h).2
  linarith

theorem varianceCondExp_clip_split (hT : Measurable T) (hG : Measurable G) (hχ : Measurable χ)
    (hGlaw : P.map G = stdGaussian (EuclideanSpace ℝ (Fin d))) (hind : IndepFun G T P)
    {x : α → ℝ} (hx : Measurable x) {B : ℝ} (hB : ∀ τ, |x τ| ≤ B) {L : ℝ} (hL : 0 ≤ L)
    {θ : ℝ} (hθ : 0 < θ) :
    varianceCondExp P (fun ω ↦ x (T ω)) (fun ω ↦ χ (T ω) + G ω) ≤
      (1 + θ) * varianceCondExp P (fun ω ↦ max (-L) (min (x (T ω)) L))
          (fun ω ↦ χ (T ω) + G ω) +
        (1 + 1 / θ) * varianceCondExp P (fun ω ↦ x (T ω) - max (-L) (min (x (T ω)) L))
          (fun ω ↦ χ (T ω) + G ω) := by
  have hum : Measurable fun τ ↦ max (-L) (min (x τ) L) :=
    measurable_const.max (hx.min measurable_const)
  have hBa : ∀ τ, |x τ| ≤ |B| := fun τ ↦ (hB τ).trans (le_abs_self B)
  have hub : ∀ τ, |max (-L) (min (x τ) L)| ≤ |B| + L := fun τ ↦
    (abs_clip_le _ hL).trans (le_add_of_nonneg_left (abs_nonneg B))
  have hvb : ∀ τ, |x τ - max (-L) (min (x τ) L)| ≤ |B| + L := fun τ ↦ by
    rw [abs_sub_clip_eq _ hL]
    exact max_le (by linarith [hBa τ]) (by positivity)
  have h := varianceCondExp_add_le hT hG hχ hGlaw hind (u := fun τ ↦ max (-L) (min (x τ) L))
    (v := fun τ ↦ x τ - max (-L) (min (x τ) L)) hum (hx.sub hum) hub hvb hθ
  calc varianceCondExp P (fun ω ↦ x (T ω)) (fun ω ↦ χ (T ω) + G ω) =
        varianceCondExp P (fun ω ↦ max (-L) (min (x (T ω)) L) +
          (x (T ω) - max (-L) (min (x (T ω)) L))) (fun ω ↦ χ (T ω) + G ω) := by
        congr 1
        funext ω
        ring
    _ ≤ _ := h

theorem varianceCondExp_projectionVector_le (hK : 0 < K) (hT : Measurable T)
    (hG : Measurable G) (hχ : Measurable χ)
    (hGlaw : P.map G = stdGaussian (EuclideanSpace ℝ (Fin d))) (hind : IndepFun G T P)
    {f : α → EuclideanSpace ℝ (Fin N)} (hf : Measurable f) (hf1 : ∀ τ, ‖f τ‖ ≤ 1) {L : ℝ}
    (hL : 0 ≤ L) (ε : Fin K × Fin N → Bool) {θ : ℝ} (hθ : 0 < θ) :
    varianceCondExp P (fun ω ↦ projectionVector ε (f (T ω))) (fun ω ↦ χ (T ω) + G ω) ≤
      (1 + θ) * varianceCondExp P (fun ω ↦ clippedProjection L ε (f (T ω)))
          (fun ω ↦ χ (T ω) + G ω) +
        (1 + 1 / θ) * ∑ a, varianceCondExp P
          (fun ω ↦ randomProjection ε (ofLp (f (T ω))) a -
            max (-L) (min (randomProjection ε (ofLp (f (T ω))) a) L))
          (fun ω ↦ χ (T ω) + G ω) := by
  have hcoord : ∀ τ j, |f τ j| ≤ 1 := fun τ j ↦ abs_apply_le_of_norm_le (hf1 τ) j
  have h1 := varianceCondExp_eq_sum_coord hT hG hχ hGlaw hind
    (f := fun τ ↦ projectionVector ε (f τ))
    ((measurable_projectionVector ε).comp hf) (fun τ ↦ norm_projectionVector_le hK ε (hf1 τ))
  have h2 := varianceCondExp_eq_sum_coord hT hG hχ hGlaw hind
    (f := fun τ ↦ clippedProjection L ε (f τ))
    ((measurable_clippedProjection L ε).comp hf) (fun τ ↦ norm_clippedProjection_le hL ε (f τ))
  beta_reduce at h1 h2
  rw [h1, h2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  simp only [clippedProjection_apply, projectionVector_apply]
  exact varianceCondExp_clip_split hT hG hχ hGlaw hind
    (x := fun τ ↦ randomProjection ε (ofLp (f τ)) a)
    ((measurable_randomProjection ε a).comp hf)
    (fun τ ↦ abs_randomProjection_le hK ε (hcoord τ) a) hL hθ

end B0142
