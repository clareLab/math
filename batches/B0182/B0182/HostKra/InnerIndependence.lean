module

public import B0182.HostKra.TricubeWeight
public import B0182.HostKra.InnerProjection
public import B0182.Coupling.RelativeIndependence

@[expose] public section

namespace B0182

open MeasureTheory MeasurableSpace ProbabilityTheory Filter

variable {Γ X : Type*} [AddCommGroup Γ] [Countable Γ] [mX : MeasurableSpace X]
  [StandardBorelSpace X] [Nonempty X] [AddAction Γ X] [MeasurableConstVAdd Γ X]
  (μ : ProbabilityMeasure X)
  [VAddInvariantMeasure Γ X μ] (E : ℕ → AddSubgroup Γ) [∀ n, Fintype (E n)] (hE : Monotone E)
  (hcover : ∀ γ : Γ, ∃ n, γ ∈ E n)
  (herg : Statements.IsErgodicAction Γ (μ : Measure X))

  {n : ℕ} (π : X → cornerSupport Γ μ n) (hπ : Measurable π)
  (he : ∀ᵐ x ∂(μ : Measure X), (π x).val = cornerCoordinates Γ μ n x)

theorem isRelativelyIndependent_innerMeasure (z : innerSupport μ π) (d : ℕ) :
    IsRelativelyIndependent (innerMeasure μ E hE hcover herg π hπ z :
      Measure (innerIndices n → X))
      (μ : Measure X) (fourierSigma Γ μ d) (tricubeBall n (d + 1)) := by
  intro u hu U hU A hA
  let ρ := (innerMeasure μ E hE hcover herg π hπ z : Measure (innerIndices n → X))
  let S := Set.range (rightFace (n := n)) ∪ {v | vertexWeight v ≤ d + 1}
  have hs : IsLowerSet S := isLowerSet_range_rightFace.union
    (fun _ _ h hv => (vertexWeight_mono h).trans hv)
  have hd : ∀ w ∈ S, u.val ≤ w → vertexWeight w ≤ d + 1 := by
    intro w hw h
    exact Or.resolve_left hw fun h' => u.property (isLowerSet_range_rightFace h h')
  have hsub : tricubeBall n (d + 1) \ {u} ⊆
      (Subtype.val : innerIndices n → _) ⁻¹' (S \ {u.val}) := fun v hv =>
    ⟨Or.inr hv.1.2, fun he => hv.2 (Subtype.ext he)⟩
  have ha := coordinateSigma_mono hsub A hA
  let a := U.indicator fun _ => (1 : ℝ)
  let b := (μ : Measure X)⟦U | fourierSigma Γ μ d⟧
  have hai : Integrable a (μ : Measure X) := (integrable_const 1).indicator hU
  have hbi : Integrable b (μ : Measure X) := integrable_condExp
  have h0 : (μ : Measure X)[a - b | fourierSigma Γ μ d] =ᵐ[(μ : Measure X)] 0 := by
    refine (condExp_sub hai hbi _).trans ?_
    have he : (μ : Measure X)[b | fourierSigma Γ μ d] = b :=
      condExp_of_stronglyMeasurable (fourierSigma_le Γ μ d) stronglyMeasurable_condExp hbi
    rw [he, show (μ : Measure X)[a | fourierSigma Γ μ d] = b from rfl, sub_self]
  have hb : Measurable b := stronglyMeasurable_condExp.measurable.mono
    (fourierSigma_le Γ μ d) le_rfl
  have hz := condExp_innerMeasure_eq_zero_of_isLowerSet μ E hE hcover herg π hπ u hs
    (Or.inr hu.2) Set.subset_union_left hd ((measurable_const.indicator hU).sub hb)
    (hai.sub hbi) h0 z
  have hp := measurePreserving_eval_innerMeasure μ E hE hcover herg π hπ u z
  have h1 : Integrable (fun c => a (c u)) ρ := hp.integrable_comp_of_integrable hai
  have h2 : Integrable (fun c => b (c u)) ρ := hp.integrable_comp_of_integrable hbi
  have he : ∫ c in A, (a (c u) - b (c u)) ∂ρ = 0 := by
    refine (setIntegral_condExp (coordinateSigma_le _) (h1.sub h2) ha).symm.trans ?_
    exact (integral_congr_ae (ae_restrict_of_ae hz)).trans (by simp)
  rw [integral_sub h1.integrableOn h2.integrableOn, sub_eq_zero] at he
  have he' : (fun c : innerIndices n → X => a (c u)) =
      ((fun c => c u) ⁻¹' U).indicator (fun _ => (1 : ℝ)) := (indicator_preimage_one _).symm
  rw [he', integral_indicator_const _ (hp.measurable hU), smul_eq_mul, mul_one, measureReal_def,
    Measure.restrict_apply (hp.measurable hU)] at he
  exact he

end B0182
