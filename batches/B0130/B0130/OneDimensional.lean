module

public import B0130.FirstOrder
public import B0070.Normal.Bivariate
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

namespace B0130

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped RealInnerProductSpace symmDiff
open B0070

theorem inner_single_zero (x : EuclideanSpace ℝ (Fin 1)) :
    ⟪EuclideanSpace.single (0 : Fin 1) (1 : ℝ), x⟫ = x 0 := by
  simp [EuclideanSpace.inner_single_left]

theorem norm_single_zero : ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1 := by
  simp

theorem eq_smul_single (v : EuclideanSpace ℝ (Fin 1)) :
    v = v 0 • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
  ext i
  fin_cases i
  simp

theorem norm_smul_single_sq (c : ℝ) :
    ‖c • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ ^ 2 = c ^ 2 := by
  rw [norm_smul, norm_single_zero, mul_one, Real.norm_eq_abs, sq_abs]

theorem setOf_coord_eq_inner (s : Set ℝ) :
    {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ s} =
      {x | ⟪EuclideanSpace.single (0 : Fin 1) (1 : ℝ), x⟫ ∈ s} := by
  simp only [inner_single_zero]

theorem measurableSet_coord {s : Set ℝ} (hs : MeasurableSet s) :
    MeasurableSet {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ s} := by
  rw [setOf_coord_eq_inner]
  exact (continuous_const.inner continuous_id).measurable hs

theorem stdGaussian_real_coord {s : Set ℝ} (hs : MeasurableSet s) :
    (γ[1]).real {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ s} = (gaussianReal 0 1).real s := by
  rw [setOf_coord_eq_inner]
  have h := stdGaussian_inner_preimage (E := EuclideanSpace ℝ (Fin 1))
    (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) hs
  simp only [norm_single_zero, one_mul, ofPred_mem_eq] at h
  rw [measureReal_def, h, measureReal_def]

theorem setIntegral_coord {s : Set ℝ} (hs : MeasurableSet s) :
    ∫ x in {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ s}, x ∂γ[1] =
      (∫ t in s, t * phi t) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
  set S := {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ s}
  have hS : MeasurableSet S := measurableSet_coord hs
  rw [eq_smul_single (∫ x in S, x ∂γ[1])]
  congr 1
  have h1 := integral_inner_mul_indicator hS (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  rw [inner_single_zero] at h1
  rw [← h1]
  have h2 : (fun x : EuclideanSpace ℝ (Fin 1) ↦
      ⟪EuclideanSpace.single (0 : Fin 1) (1 : ℝ), x⟫ * S.indicator 1 x) =
      fun x ↦ (s.indicator id) ⟪EuclideanSpace.single (0 : Fin 1) (1 : ℝ), x⟫ := by
    funext x
    by_cases hx : x 0 ∈ s <;> simp [S, hx, inner_single_zero, indicator]
  rw [h2, integral_comp_inner _ (stronglyMeasurable_id.indicator hs), norm_single_zero,
    integral_gaussianReal_eq, ← integral_indicator hs]
  congr 1
  funext t
  by_cases ht : t ∈ s <;> simp [ht, mul_comm]

theorem halfSpace_single_eq :
    halfSpace (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 =
      {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Ici 0} := by
  ext x
  simp [halfSpace, inner_single_zero]

theorem stdGaussian_real_halfSpace_single :
    (γ[1]).real (halfSpace (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0) = 1 / 2 := by
  rw [stdGaussian_real_halfSpace norm_single_zero, normalCdf_zero]
  norm_num

theorem setIntegral_halfSpace_single :
    ∫ x in halfSpace (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0, x ∂γ[1] =
      phi 0 • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) :=
  setIntegral_inner_Ici_id norm_single_zero 0

theorem integral_Icc_mul_phi {t : ℝ} (ht : 0 ≤ t) :
    ∫ s in Icc 0 t, s * phi s = phi 0 - phi t := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht]
  have hd : ∀ x ∈ uIcc 0 t, HasDerivAt (fun s ↦ -phi s) (x * phi x) x := by
    intro x _
    have h := (hasDerivAt_phi x).neg
    rwa [neg_neg] at h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_id.mul continuous_phi).intervalIntegrable 0 t)]
  ring

theorem integral_Iic_mul_phi (a : ℝ) : ∫ s in Iic a, s * phi s = -phi a := by
  have h := integral_Iic_of_hasDerivAt_of_tendsto' (f := fun s ↦ -phi s)
    (f' := fun s ↦ s * phi s) (a := a) (m := 0)
    (fun s _ ↦ by
      have h := (hasDerivAt_phi s).neg
      rwa [neg_neg] at h)
    (by simpa using (integrable_pow_mul_phi 1).integrableOn)
    (by simpa using tendsto_phi_atBot.neg)
  rw [h]
  ring

theorem disjoint_Icc_Iic {t : ℝ} (ht : 0 < t) : Disjoint (Icc 0 t) (Iic (-t)) := by
  refine Set.disjoint_left.2 fun x hx1 hx2 ↦ ?_
  have := hx1.1
  have : x ≤ -t := hx2
  linarith

theorem gaussianReal_real_Icc_union_Iic {t : ℝ} (ht : 0 < t) :
    (gaussianReal 0 1).real (Icc 0 t ∪ Iic (-t)) = 1 / 2 := by
  rw [gaussianReal_real_eq_setIntegral (measurableSet_Icc.union measurableSet_Iic),
    setIntegral_union (disjoint_Icc_Iic ht) measurableSet_Iic integrable_phi.integrableOn
      integrable_phi.integrableOn, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le ht.le]
  have h1 := normalCdf_eq t
  have h2 : ∫ x in Iic (-t), phi x = normalCdf (-t) := rfl
  rw [h2, normalCdf_neg]
  linarith

theorem stdGaussian_real_Icc_union_Iic {t : ℝ} (ht : 0 < t) :
    (γ[1]).real {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc 0 t ∪ Iic (-t)} = 1 / 2 := by
  rw [stdGaussian_real_coord (measurableSet_Icc.union measurableSet_Iic),
    gaussianReal_real_Icc_union_Iic ht]

theorem setIntegral_Icc_union_Iic {t : ℝ} (ht : 0 < t) :
    ∫ x in {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc 0 t ∪ Iic (-t)}, x ∂γ[1] =
      (phi 0 - 2 * phi t) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
  rw [setIntegral_coord (measurableSet_Icc.union measurableSet_Iic)]
  congr 1
  have hi : Integrable fun s : ℝ ↦ s * phi s := by simpa using integrable_pow_mul_phi 1
  rw [setIntegral_union (disjoint_Icc_Iic ht) measurableSet_Iic hi.integrableOn hi.integrableOn,
    integral_Icc_mul_phi ht.le, integral_Iic_mul_phi, phi_neg]
  ring

theorem barycentreDeficit_Icc_union_Iic {t : ℝ} (ht : 0 < t) :
    ‖∫ x in halfSpace (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0, x ∂γ[1]‖ ^ 2 -
        ‖∫ x in {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc 0 t ∪ Iic (-t)}, x ∂γ[1]‖ ^ 2 =
      4 * phi t * (phi 0 - phi t) := by
  rw [setIntegral_halfSpace_single, setIntegral_Icc_union_Iic ht, norm_smul_single_sq,
    norm_smul_single_sq]
  ring

theorem symmDiff_Icc_union_Iic {t : ℝ} (ht : 0 < t) :
    {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc 0 t ∪ Iic (-t)} ∆
        halfSpace (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 =
      {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Ioi t ∪ Iic (-t)} := by
  rw [halfSpace_single_eq]
  ext x
  simp only [Set.mem_symmDiff, mem_ofPred_eq, mem_union, mem_Icc, mem_Iic, mem_Ici, mem_Ioi]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · rcases h1 with h1 | h1
      · exact absurd h1.1 h2
      · exact Or.inr h1
    · exact Or.inl (lt_of_not_ge fun h ↦ h2 (Or.inl ⟨h1, h⟩))
  · rintro (h | h)
    · refine Or.inr ⟨by linarith, ?_⟩
      rintro (h' | h')
      · linarith [h'.2]
      · linarith
    · exact Or.inl ⟨Or.inr h, fun h0 ↦ by linarith⟩

theorem gaussianReal_real_Iic_neg (t : ℝ) :
    (gaussianReal 0 1).real (Iic (-t)) = (gaussianReal 0 1).real (Ioi t) := by
  rw [gaussianReal_real_Iic, normalCdf_neg, gaussianReal_real_eq_setIntegral measurableSet_Ioi,
    integral_Ioi_phi]

theorem stdGaussian_real_symmDiff_Icc_union_Iic {t : ℝ} (ht : 0 < t) :
    (γ[1]).real ({x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc 0 t ∪ Iic (-t)} ∆
        halfSpace (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0) =
      2 * (gaussianReal 0 1).real (Ioi t) := by
  have hd : Disjoint (Ioi t) (Iic (-t)) := by
    refine Set.disjoint_left.2 fun x hx1 hx2 ↦ ?_
    have : t < x := hx1
    have : x ≤ -t := hx2
    linarith
  rw [symmDiff_Icc_union_Iic ht,
    stdGaussian_real_coord (measurableSet_Ioi.union measurableSet_Iic),
    measureReal_union hd measurableSet_Iic, gaussianReal_real_Iic_neg]
  ring

theorem gaussianReal_real_Ioi_le {t : ℝ} (ht : 0 < t) :
    (gaussianReal 0 1).real (Ioi t) ≤ phi t / t := by
  rw [gaussianReal_real_eq_setIntegral measurableSet_Ioi, ← integral_Ioi_mul_phi t,
    le_div_iff₀ ht, ← integral_mul_const]
  refine setIntegral_mono_on (integrable_phi.mul_const t).integrableOn
    (((by simpa using integrable_pow_mul_phi 1 : Integrable fun s : ℝ ↦ s * phi s)).integrableOn)
    measurableSet_Ioi fun s hs ↦ ?_
  have : t < s := hs
  have := phi_pos s
  nlinarith

theorem deficit_Icc_union_Iic_le {t : ℝ} (ht : 0 < t) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    noiseStability ρ (halfSpace (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0) -
        noiseStability ρ {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc 0 t ∪ Iic (-t)} ≤
      4 * (gaussianReal 0 1).real (Ioi t) := by
  have h := noiseStability_sub_le_two_mul
    (measurableSet_coord (show MeasurableSet (Icc 0 t ∪ Iic (-t)) from
      measurableSet_Icc.union measurableSet_Iic))
    (measurableSet_halfSpace (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0) hρ0 hρ1
  rw [stdGaussian_real_symmDiff_Icc_union_Iic ht] at h
  linarith

theorem phi_zero_ge_third : 1 / 3 ≤ phi 0 := by
  have hpi : 2 * π ≤ 9 := by linarith [pi_le_four]
  have hs : √(2 * π) ≤ 3 := by
    rw [show (3 : ℝ) = √(3 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hs0 : 0 < √(2 * π) := Real.sqrt_pos.2 (by positivity)
  unfold phi
  rw [show -(0 : ℝ) ^ 2 / 2 = 0 by norm_num, exp_zero, mul_one, inv_eq_one_div,
    div_le_div_iff₀ (by norm_num) hs0]
  linarith

theorem phi_le_quarter_mul {t : ℝ} (ht : 2 ≤ t) : phi t ≤ phi 0 / 4 := by
  rw [phi_eq_mul_exp 0 t]
  have h1 : exp ((0 ^ 2 - t ^ 2) / 2) ≤ exp (-2) := exp_le_exp.2 (by nlinarith)
  have h2 : exp (-2) ≤ 1 / 4 := by
    have he : 2 ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
    have h4 : 4 ≤ exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, exp_add]
      nlinarith
    rw [exp_neg, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have := phi_pos 0
  nlinarith

theorem barycentreDeficit_mem_Icc {t : ℝ} (ht : 2 ≤ t) :
    phi t ≤ 4 * phi t * (phi 0 - phi t) ∧ 4 * phi t * (phi 0 - phi t) ≤ 2 * phi t := by
  have h1 := phi_le_quarter_mul ht
  have h2 := phi_zero_ge_third
  have h3 := phi_zero_le_half
  have h4 := phi_pos t
  constructor <;> nlinarith

end B0130
