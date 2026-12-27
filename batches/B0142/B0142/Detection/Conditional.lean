module

public import B0142.Detection.Explicit
public import B0142.Model.LogConvex
public import Mathlib.MeasureTheory.Measure.TotalVariation.Basic

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal

theorem tvDist_withDensity_ofReal {E : Type*} [MeasurableSpace E] {ν : Measure E}
    [IsProbabilityMeasure ν] {f₀ f₁ : E → ℝ} (hm₀ : Measurable f₀) (hm₁ : Measurable f₁)
    (h₀ : ∀ x, 0 < f₀ x) (h₁ : ∀ x, 0 < f₁ x) (hi₀ : Integrable f₀ ν) (hi₁ : Integrable f₁ ν) :
    tvDist (ν.withDensity fun x ↦ ENNReal.ofReal (f₀ x))
      (ν.withDensity fun x ↦ ENNReal.ofReal (f₁ x)) = ∫ x, |f₀ x - f₁ x| ∂ν := by
  have hr : Measurable fun x ↦ ENNReal.ofReal (f₀ x / f₁ x) := (hm₀.div hm₁).ennreal_ofReal
  have hmul : ∀ x, ENNReal.ofReal (f₁ x) * ENNReal.ofReal (f₀ x / f₁ x) =
      ENNReal.ofReal (f₀ x) := fun x ↦ by
    rw [← ENNReal.ofReal_mul (h₁ x).le, mul_div_cancel₀ _ (h₁ x).ne']
  have e : (ν.withDensity fun x ↦ ENNReal.ofReal (f₀ x)) =
      (ν.withDensity fun x ↦ ENNReal.ofReal (f₁ x)).withDensity
        fun x ↦ ENNReal.ofReal (f₀ x / f₁ x) := by
    rw [← withDensity_mul ν hm₁.ennreal_ofReal hr]
    congr 1
    ext x
    exact (hmul x).symm
  have : IsFiniteMeasure (ν.withDensity fun x ↦ ENNReal.ofReal (f₁ x)) :=
    isFiniteMeasure_withDensity_ofReal hi₁.2
  have : IsFiniteMeasure (ν.withDensity fun x ↦ ENNReal.ofReal (f₀ x)) :=
    isFiniteMeasure_withDensity_ofReal hi₀.2
  have hint : Integrable (fun x ↦ ENNReal.ofReal (f₀ x / f₁ x))
      (ν.withDensity fun x ↦ ENNReal.ofReal (f₁ x)) := by
    refine ⟨hr.aestronglyMeasurable, ?_⟩
    simp only [HasFiniteIntegral, eNorm_eq_self]
    rw [lintegral_withDensity_eq_lintegral_mul _ hm₁.ennreal_ofReal hr]
    simp only [Pi.mul_apply, hmul]
    exact hi₀.lintegral_lt_top
  rw [e, tvDist_withDensity_self_eq_integral hint,
    integral_withDensity_eq_integral_toReal_smul hm₁.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  congr 1
  ext x
  rw [ENNReal.toReal_ofReal (h₁ x).le, ENNReal.toReal_ofReal (div_pos (h₀ x) (h₁ x)).le,
    smul_eq_mul]
  have : f₁ x * (1 - f₀ x / f₁ x) = f₁ x - f₀ x := by
    rw [mul_sub, mul_one, mul_div_cancel₀ _ (h₁ x).ne']
  calc f₁ x * |1 - f₀ x / f₁ x| = |f₁ x * (1 - f₀ x / f₁ x)| := by
        rw [abs_mul, abs_of_pos (h₁ x)]
    _ = |f₀ x - f₁ x| := by rw [this, abs_sub_comm]

theorem preimage_pair_singleton {d : ℕ} {Ω : Type*} {B : Ω → Fin 2}
    {X : Ω → EuclideanSpace ℝ (Fin d)} (i : Fin 2) (C : Set (EuclideanSpace ℝ (Fin d))) :
    B ⁻¹' {i} ∩ X ⁻¹' C = (fun ω ↦ (B ω, X ω)) ⁻¹' ({i} ×ˢ C) := by
  ext ω
  simp

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {B : Ω → Fin 2} {X G : Ω → EuclideanSpace ℝ (Fin d)}

omit [IsProbabilityMeasure P] in
theorem measure_inter_preimage_cond (hind : IndepFun G (fun ω ↦ (B ω, X ω)) P) (i : Fin 2)
    {A C : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) (hC : MeasurableSet C) :
    P (B ⁻¹' {i} ∩ (G ⁻¹' A ∩ X ⁻¹' C)) = P (G ⁻¹' A) * P (B ⁻¹' {i} ∩ X ⁻¹' C) := by
  rw [show B ⁻¹' {i} ∩ (G ⁻¹' A ∩ X ⁻¹' C) = G ⁻¹' A ∩ (B ⁻¹' {i} ∩ X ⁻¹' C) by
      ext ω; simp only [mem_inter_iff]; tauto,
    preimage_pair_singleton,
    hind.measure_inter_preimage_eq_mul _ _ hA ((measurableSet_singleton i).prod hC)]

theorem map_cond_eq (hB : Measurable B) (hG : Measurable G)
    (hind : IndepFun G (fun ω ↦ (B ω, X ω)) P) (i : Fin 2) (hi : P (B ⁻¹' {i}) ≠ 0) :
    (cond P (B ⁻¹' {i})).map G = P.map G := by
  ext A hA
  have hS := hB (measurableSet_singleton i)
  have e1 := measure_inter_preimage_cond (X := X) hind i hA MeasurableSet.univ
  rw [preimage_univ, inter_univ, inter_univ] at e1
  rw [Measure.map_apply hG hA, Measure.map_apply hG hA, cond_apply hS, e1,
    mul_comm (P (G ⁻¹' A)), ← mul_assoc, ENNReal.inv_mul_cancel hi (measure_ne_top _ _),
    one_mul]

theorem indepFun_cond (hB : Measurable B) (hind : IndepFun G (fun ω ↦ (B ω, X ω)) P)
    (i : Fin 2) (hi : P (B ⁻¹' {i}) ≠ 0) : IndepFun G X (cond P (B ⁻¹' {i})) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro A C hA hC
  have hS := hB (measurableSet_singleton i)
  have e1 := measure_inter_preimage_cond (X := X) hind i hA MeasurableSet.univ
  rw [preimage_univ, inter_univ, inter_univ] at e1
  rw [cond_apply hS, cond_apply hS, cond_apply hS, measure_inter_preimage_cond hind i hA hC, e1]
  set p := P (B ⁻¹' {i})
  calc p⁻¹ * (P (G ⁻¹' A) * P (B ⁻¹' {i} ∩ X ⁻¹' C))
      = (p⁻¹ * p) * (p⁻¹ * (P (G ⁻¹' A) * P (B ⁻¹' {i} ∩ X ⁻¹' C))) := by
        rw [ENNReal.inv_mul_cancel hi (measure_ne_top _ _), one_mul]
    _ = _ := by ring

theorem cond_map_add_eq (hB : Measurable B) (hX : Measurable X) (hG : Measurable G)
    (hGlaw : P.map G = stdGaussian (EuclideanSpace ℝ (Fin d)))
    (hind : IndepFun G (fun ω ↦ (B ω, X ω)) P) (i : Fin 2) (hi : P (B ⁻¹' {i}) ≠ 0) :
    (cond P (B ⁻¹' {i})).map (X + G) = (stdGaussian (EuclideanSpace ℝ (Fin d))).withDensity
      fun y ↦ ENNReal.ofReal (marginalDensity (cond P (B ⁻¹' {i})) X y) := by
  have := cond_isProbabilityMeasure (μ := P) hi
  exact map_add_eq_withDensity (P := cond P (B ⁻¹' {i})) (T := X) (χ := id) hX hG measurable_id
    (by rw [map_cond_eq hB hG hind i hi, hGlaw]) (indepFun_cond hB hind i hi)

theorem half_ofReal_add {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (2⁻¹ : ℝ≥0∞) * ENNReal.ofReal x + 2⁻¹ * ENNReal.ofReal y = ENNReal.ofReal ((x + y) / 2) := by
  rw [← mul_add, ← ENNReal.ofReal_add hx hy, ENNReal.ofReal_div_of_pos two_pos,
    ENNReal.ofReal_ofNat, ENNReal.div_eq_inv_mul]

theorem map_add_eq_half (hB : Measurable B) (hX : Measurable X) (hG : Measurable G)
    (hGlaw : P.map G = stdGaussian (EuclideanSpace ℝ (Fin d)))
    (hind : IndepFun G (fun ω ↦ (B ω, X ω)) P) (h0 : P (B ⁻¹' {0}) = 2⁻¹) :
    P.map (X + G) = (stdGaussian (EuclideanSpace ℝ (Fin d))).withDensity fun y ↦
      ENNReal.ofReal ((marginalDensity (cond P (B ⁻¹' {0})) X y +
        marginalDensity (cond P (B ⁻¹' {1})) X y) / 2) := by
  have hs0 : MeasurableSet (B ⁻¹' {0}) := hB (measurableSet_singleton 0)
  have h1 : P (B ⁻¹' {1}) = 2⁻¹ := by
    rw [preimage_one_eq_compl, prob_compl_eq_one_sub hs0, h0, ENNReal.one_sub_inv_two]
  have hn0 : P (B ⁻¹' {0}) ≠ 0 := by rw [h0]; simp
  have hn1 : P (B ⁻¹' {1}) ≠ 0 := by rw [h1]; simp
  have hYm : Measurable (X + G) := hX.add hG
  have := cond_isProbabilityMeasure (μ := P) hn0
  have := cond_isProbabilityMeasure (μ := P) hn1
  have hm : ∀ i : Fin 2, Measurable fun y ↦
      ENNReal.ofReal (marginalDensity (cond P (B ⁻¹' {i})) X y) := fun i ↦
    (measurable_marginalDensity hX).ennreal_ofReal
  conv_lhs => rw [eq_smul_cond_add (P := P) hs0]
  rw [← preimage_one_eq_compl, h0, h1, Measure.map_add _ _ hYm, Measure.map_smul,
    Measure.map_smul, cond_map_add_eq hB hX hG hGlaw hind 0 hn0,
    cond_map_add_eq hB hX hG hGlaw hind 1 hn1, ← withDensity_smul _ (hm 0),
    ← withDensity_smul _ (hm 1), ← withDensity_add_left ((hm 0).const_smul _)]
  congr 1
  ext y
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact half_ofReal_add (marginalDensity_pos hX y).le (marginalDensity_pos hX y).le
  all_goals exact hYm.aemeasurable

end B0142
