module

public import B0049.LogConcave.Prekopa
public import B0049.Gaussian.Split

@[expose] public section

namespace B0049

open MeasureTheory ProbabilityTheory Real Set
open scoped RealInnerProductSpace ENNReal

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

noncomputable def sectionMass (C : Set E) (e : E) (t : ℝ) : ℝ :=
  (stdGaussian (ℝ ∙ e)ᗮ {w | t • e + (w : E) ∈ C}).toReal

omit [BorelSpace E] in
theorem sectionMass_nonneg (C : Set E) (e : E) (t : ℝ) : 0 ≤ sectionMass C e t :=
  ENNReal.toReal_nonneg

omit [BorelSpace E] in
theorem sectionMass_le_one (C : Set E) (e : E) (t : ℝ) : sectionMass C e t ≤ 1 := by
  unfold sectionMass
  rw [← ENNReal.toReal_one]
  exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one

theorem logConcave_sectionMass {C : Set E} (hC : Convex ℝ C) (hCc : IsClosed C) (e : E) :
    LogConcaveOn univ (sectionMass C e) := by
  set W := (ℝ ∙ e)ᗮ
  set b := stdOrthonormalBasis ℝ W
  set n := Module.finrank ℝ W
  set A : ℝ × (Fin n → ℝ) → E := fun p ↦ p.1 • e + ((∑ i, p.2 i • b i : W) : E) with hA
  have hAc : Continuous A := by fun_prop
  set F : ℝ × (Fin n → ℝ) → ℝ := fun p ↦ C.indicator 1 (A p) with hF
  have hFm : Measurable F := (measurable_one.indicator hCc.measurableSet).comp hAc.measurable
  have hFlc : LogConcaveOn univ F :=
    (logConcaveOn_indicator (s := univ) hC).comp A (fun p q l ↦ by
      simp only [hA, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, Pi.add_apply,
        Pi.smul_apply, add_smul, smul_eq_mul, mul_smul, Finset.sum_add_distrib,
        ← Finset.smul_sum, Submodule.coe_add, Submodule.coe_smul, smul_add]
      abel) (mapsTo_univ _ _)
  obtain ⟨hlc, -, -⟩ := logConcave_marginal_aux n (X := ℝ) hFm hFlc (C := 1) (fun p ↦ by
    simp only [hF]
    by_cases h : A p ∈ C <;> simp [h])
  have heq : sectionMass C e = fun t ↦ ∫ y, F (t, y) ∂gaussPi n := by
    ext t
    have hS : MeasurableSet {y : Fin n → ℝ | A (t, y) ∈ C} :=
      hCc.measurableSet.preimage (hAc.comp (continuous_const.prodMk continuous_id)).measurable
    have h1 : ∫ y, F (t, y) ∂gaussPi n = (gaussPi n).real {y | A (t, y) ∈ C} := by
      rw [← integral_indicator_one hS]
      rfl
    rw [h1, sectionMass, measureReal_def]
    congr 1
    have hW : MeasurableSet {w : W | t • e + (w : E) ∈ C} :=
      hCc.measurableSet.preimage (by fun_prop)
    rw [stdGaussian_eq_map_pi_orthonormalBasis b, Measure.map_apply (by fun_prop) hW]
    rfl
  rw [heq]
  exact hlc

theorem setIntegral_comp_inner_eq {C : Set E} (hCc : IsClosed C) {e : E} (he : ‖e‖ = 1)
    {ψ : ℝ → ℝ} (hψ : Integrable (fun x ↦ ψ ⟪e, x⟫) (stdGaussian E)) :
    ∫ x in C, ψ ⟪e, x⟫ ∂stdGaussian E = ∫ t, phi t * (ψ t * sectionMass C e t) := by
  set W := (ℝ ∙ e)ᗮ
  have hint : Integrable (C.indicator fun x ↦ ψ ⟪e, x⟫) (stdGaussian E) :=
    hψ.indicator hCc.measurableSet
  rw [← integral_indicator hCc.measurableSet, (integral_split e he hint).2,
    integral_gaussianReal_eq]
  congr 1
  ext t
  rw [smul_eq_mul]
  congr 1
  have hinner : ∀ w : W, ⟪e, t • e + (w : E)⟫ = t := by
    intro w
    have hw : ⟪e, (w : E)⟫ = 0 := (Submodule.mem_orthogonal_singleton_iff_inner_right).1 w.2
    rw [inner_add_right, hw, add_zero, real_inner_smul_right, real_inner_self_eq_norm_sq, he]
    ring
  have hS : MeasurableSet {w : W | t • e + (w : E) ∈ C} :=
    hCc.measurableSet.preimage (by fun_prop)
  calc ∫ w : W, C.indicator (fun x ↦ ψ ⟪e, x⟫) (t • e + (w : E)) ∂stdGaussian W
      = ∫ w : W, ψ t * {w : W | t • e + (w : E) ∈ C}.indicator 1 w ∂stdGaussian W := by
        congr 1
        ext w
        by_cases h : t • e + (w : E) ∈ C
        · simp [indicator, h, hinner]
        · simp [indicator, h]
    _ = ψ t * sectionMass C e t := by
        rw [integral_const_mul, integral_indicator_one hS, sectionMass, measureReal_def]

end B0049
