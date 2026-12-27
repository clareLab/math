module

public import B0142.Detection.TwoGaussian
public import B0142.Gaussian.Linear
public import B0142.Model.Transport
public import Mathlib.Probability.ConditionalProbability

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal RealInnerProductSpace

noncomputable def firstCoordinate : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

theorem firstCoordinate_apply (y : EuclideanSpace ℝ (Fin 1)) : firstCoordinate y = y 0 := by
  simp [firstCoordinate]

theorem norm_single_one : ‖(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))‖ = 1 := by
  have h : ‖(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))‖ ^ 2 = 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
    simp
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 h

theorem firstCoordinate_eq_inner (y : EuclideanSpace ℝ (Fin 1)) :
    firstCoordinate y = ⟪EuclideanSpace.single 0 1, y⟫ := by
  rw [firstCoordinate_apply, EuclideanSpace.inner_single_left]
  simp

theorem map_firstCoordinate_stdGaussian :
    (stdGaussian (EuclideanSpace ℝ (Fin 1))).map firstCoordinate = gaussianReal 0 1 := by
  have h : (firstCoordinate : EuclideanSpace ℝ (Fin 1) → ℝ) =
      fun y ↦ ⟪EuclideanSpace.single 0 1, y⟫ := funext firstCoordinate_eq_inner
  rw [h, map_inner_stdGaussian, norm_single_one]
  simp

theorem map_firstCoordinate_shift (c : ℝ) :
    ((stdGaussian (EuclideanSpace ℝ (Fin 1))).map
      (fun y ↦ EuclideanSpace.single 0 c + y)).map firstCoordinate = gaussianReal c 1 := by
  rw [Measure.map_map firstCoordinate.measurable (measurable_const_add _)]
  have h : (firstCoordinate ∘ fun y : EuclideanSpace ℝ (Fin 1) ↦ EuclideanSpace.single 0 c + y) =
      (fun t ↦ c + t) ∘ firstCoordinate := by
    funext y
    simp [firstCoordinate_apply]
  rw [h, ← Measure.map_map (measurable_const_add c) firstCoordinate.measurable,
    map_firstCoordinate_stdGaussian, gaussianReal_map_const_add]
  simp

theorem preimage_one_eq_compl {Ω : Type*} {B : Ω → Fin 2} : B ⁻¹' {1} = (B ⁻¹' {0})ᶜ := by
  ext ω
  simp only [mem_preimage, mem_singleton_iff, mem_compl_iff]
  constructor
  · intro h h0
    rw [h] at h0
    exact absurd h0 (by decide)
  · intro h
    exact Fin.eq_one_of_ne_zero _ h

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {B : Ω → Fin 2} {G : Ω → EuclideanSpace ℝ (Fin 1)}

theorem cond_map_eq_of_indepFun (hB : Measurable B) (hG : Measurable G)
    (hGlaw : P.map G = stdGaussian (EuclideanSpace ℝ (Fin 1))) (hind : IndepFun G B P)
    (i : Fin 2) (hi : P (B ⁻¹' {i}) ≠ 0) :
    (cond P (B ⁻¹' {i})).map G = stdGaussian (EuclideanSpace ℝ (Fin 1)) := by
  ext A hA
  rw [Measure.map_apply hG hA, cond_apply (hB (measurableSet_singleton i)), Set.inter_comm,
    hind.measure_inter_preimage_eq_mul _ _ hA (measurableSet_singleton i),
    mul_comm (P (G ⁻¹' A)), ← mul_assoc, ENNReal.inv_mul_cancel hi (measure_ne_top _ _), one_mul,
    ← Measure.map_apply hG hA, hGlaw]

theorem cond_map_signal (hB : Measurable B) (hG : Measurable G)
    (hGlaw : P.map G = stdGaussian (EuclideanSpace ℝ (Fin 1))) (hind : IndepFun G B P)
    (x : Fin 2 → ℝ) (i : Fin 2) (hi : P (B ⁻¹' {i}) ≠ 0) :
    ((cond P (B ⁻¹' {i})).map fun ω ↦ EuclideanSpace.single 0 (x (B ω)) + G ω).map
      firstCoordinate = gaussianReal (x i) 1 := by
  have hs : MeasurableSet (B ⁻¹' {i}) := hB (measurableSet_singleton i)
  have hae : (fun ω ↦ EuclideanSpace.single 0 (x (B ω)) + G ω) =ᵐ[cond P (B ⁻¹' {i})]
      fun ω ↦ EuclideanSpace.single 0 (x i) + G ω :=
    (ae_cond_mem hs).mono fun ω hω ↦ by
      show EuclideanSpace.single 0 (x (B ω)) + G ω = EuclideanSpace.single 0 (x i) + G ω
      rw [show B ω = i from hω]
  have hc : (fun ω ↦ EuclideanSpace.single 0 (x i) + G ω) =
      (fun y ↦ EuclideanSpace.single 0 (x i) + y) ∘ G := rfl
  rw [Measure.map_congr hae, hc, ← Measure.map_map (measurable_const_add _) hG,
    cond_map_eq_of_indepFun hB hG hGlaw hind i hi]
  exact map_firstCoordinate_shift (x i)

theorem eq_smul_cond_add {s : Set Ω} (hs : MeasurableSet s) :
    P = P s • cond P s + P sᶜ • cond P sᶜ := by
  ext t ht
  rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, mul_comm (P s),
    mul_comm (P sᶜ), cond_add_cond_compl_eq hs]

theorem explicit_model (a h : ℝ) (hB : Measurable B) (hG : Measurable G)
    (h0 : P (B ⁻¹' {0}) = 2⁻¹) (hGlaw : P.map G = stdGaussian (EuclideanSpace ℝ (Fin 1)))
    (hind : IndepFun G B P) (ha : 0 < a) :
    let Y : Ω → EuclideanSpace ℝ (Fin 1) := fun ω ↦
      EuclideanSpace.single 0 (if B ω = 0 then h + a else h - a) + G ω
    totalVariation ((cond P (B ⁻¹' {0})).map Y) ((cond P (B ⁻¹' {1})).map Y) =
      2 * cdf (gaussianReal 0 1) a - 1 ∧
    totalVariation (P.map Y) (stdGaussian (EuclideanSpace ℝ (Fin 1))) = mixtureDistance a h := by
  intro Y
  set x : Fin 2 → ℝ := fun b ↦ if b = 0 then h + a else h - a with hx
  have hY : Y = fun ω ↦ EuclideanSpace.single 0 (x (B ω)) + G ω := rfl
  have hs0 : MeasurableSet (B ⁻¹' {0}) := hB (measurableSet_singleton 0)
  have h1 : P (B ⁻¹' {1}) = 2⁻¹ := by
    rw [preimage_one_eq_compl, prob_compl_eq_one_sub hs0, h0, ENNReal.one_sub_inv_two]
  have hn0 : P (B ⁻¹' {0}) ≠ 0 := by rw [h0]; simp
  have hn1 : P (B ⁻¹' {1}) ≠ 0 := by rw [h1]; simp
  have hYm : Measurable Y :=
    ((Measurable.of_discrete (f := fun b : Fin 2 ↦ EuclideanSpace.single (0 : Fin 1) (x b))).comp
      hB).add hG
  have e0 := cond_map_signal hB hG hGlaw hind x 0 hn0
  have e1 := cond_map_signal hB hG hGlaw hind x 1 hn1
  rw [← hY] at e0 e1
  have hx0 : x 0 = h + a := by simp [hx]
  have hx1 : x 1 = h - a := by simp [hx]
  rw [hx0] at e0
  rw [hx1] at e1
  constructor
  · unfold totalVariation
    rw [← tvDist_map_measurableEquiv _ _ firstCoordinate, e0, e1]
    have := totalVariation_gaussianReal (h + a) (h - a)
    unfold totalVariation at this
    rw [this, cdf_gaussianReal_zero_one]
    congr 3
    rw [show h + a - (h - a) = 2 * a by ring, abs_of_pos (by linarith)]
    ring
  · have hmix : (P.map Y).map firstCoordinate =
        (2⁻¹ : ℝ≥0∞) • gaussianReal (h + a) 1 + (2⁻¹ : ℝ≥0∞) • gaussianReal (h - a) 1 := by
      conv_lhs => rw [eq_smul_cond_add (P := P) hs0]
      rw [← preimage_one_eq_compl, h0, h1, Measure.map_add _ _ hYm, Measure.map_smul,
        Measure.map_smul, Measure.map_add _ _ firstCoordinate.measurable, Measure.map_smul,
        Measure.map_smul, e0, e1]
      all_goals first
        | exact firstCoordinate.measurable.aemeasurable
        | exact hYm.aemeasurable
    unfold mixtureDistance totalVariation
    rw [← tvDist_map_measurableEquiv _ _ firstCoordinate, hmix, map_firstCoordinate_stdGaussian]

end B0142
