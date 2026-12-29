module

public import B0182.HostKra.CornerProjectionZero
public import B0182.Coupling.RelativeCompletion

@[expose] public section

namespace B0182

open MeasureTheory MeasurableSpace ProbabilityTheory Filter

variable {Γ X : Type*} [AddCommGroup Γ] [Countable Γ] [mX : MeasurableSpace X]
  [StandardBorelSpace X] [Nonempty X] [AddAction Γ X] [MeasurableConstVAdd Γ X]
  (μ : ProbabilityMeasure X)
  [VAddInvariantMeasure Γ X μ] (E : ℕ → AddSubgroup Γ) [∀ n, Fintype (E n)] (hE : Monotone E)
  (hcover : ∀ γ : Γ, ∃ n, γ ∈ E n)
  (herg : Statements.IsErgodicAction Γ (μ : Measure X))

theorem condExp_cornerMeasure_indicator {n d : ℕ} (u : cubeCornerIndices n)
    {S : Set (Fin n → Bool)} (hs : IsLowerSet S) (hu : u.val ∈ S)
    (hd : ∀ w ∈ S, u.val ≤ w → vertexWeight w ≤ d + 1)
    {U : Set X} (hU : MeasurableSet U) (z : cornerSupport Γ μ n) :
    let ρ := (cornerMeasure μ E hE hcover herg z : Measure (cubeCornerIndices n → X))
    let A := coordinateSigma (Ω := X) ((Subtype.val : cubeCornerIndices n → _) ⁻¹' (S \ {u.val}))
    ρ[fun c => U.indicator (fun _ => (1 : ℝ)) (c u) | A] =ᵐ[ρ]
      ρ[fun c => ((μ : Measure X)⟦U | fourierSigma Γ μ d⟧) (c u) | A] := by
  intro ρ A
  let : MeasurableSpace (cubeCornerIndices n → X) := MeasurableSpace.pi
  let a := U.indicator fun _ => (1 : ℝ)
  let b := (μ : Measure X)⟦U | fourierSigma Γ μ d⟧
  have ha : Measurable a := measurable_const.indicator hU
  have hb : Measurable b := stronglyMeasurable_condExp.measurable.mono
    (fourierSigma_le Γ μ d) le_rfl
  have hi : Integrable a (μ : Measure X) := (integrable_const 1).indicator hU
  have hj : Integrable b (μ : Measure X) := integrable_condExp
  have h0 : (μ : Measure X)[a - b | fourierSigma Γ μ d] =ᵐ[(μ : Measure X)] 0 := by
    refine (condExp_sub hi hj _).trans ?_
    have he : (μ : Measure X)[b | fourierSigma Γ μ d] = b :=
      condExp_of_stronglyMeasurable (fourierSigma_le Γ μ d) stronglyMeasurable_condExp hj
    rw [he, show (μ : Measure X)[a | fourierSigma Γ μ d] = b from rfl, sub_self]
  have hz := condExp_cornerMeasure_eq_zero_of_isLowerSet μ E hE hcover herg u hs hu hd
    (ha.sub hb) (hi.sub hj) h0 z
  have hp := measurePreserving_eval_cornerMeasure μ E hE hcover herg u z
  have he := condExp_sub (hp.integrable_comp_of_integrable hi)
    (hp.integrable_comp_of_integrable hj) A
  filter_upwards [he.symm.trans hz] with c hc
  exact sub_eq_zero.mp hc

theorem le_relativeCompletion_cornerMeasure {n d : ℕ} (u : cubeCornerIndices n)
    {S : Set (Fin n → Bool)} (hs : IsLowerSet S) (hu : u.val ∈ S)
    (hd : ∀ w ∈ S, u.val ≤ w → vertexWeight w ≤ d + 1)
    (z : cornerSupport Γ μ n) :
    let ρ := (cornerMeasure μ E hE hcover herg z : Measure (cubeCornerIndices n → X))
    let A := coordinateSigma (Ω := X) ((Subtype.val : cubeCornerIndices n → _) ⁻¹' (S \ {u.val}))
    ∀ B : MeasurableSpace (cubeCornerIndices n → X), B ≤ A →
       @coordinateSigma _ X (fourierSigma Γ μ d) {u} ≤
        relativeCompletion (mΩ := MeasurableSpace.pi) ρ B →
      A ⊓ relativeCompletion (mΩ := MeasurableSpace.pi) ρ (B ⊔ coordinateSigma {u}) ≤
        relativeCompletion (mΩ := MeasurableSpace.pi) ρ B := by
  intro ρ A B hB hdB
  let : MeasurableSpace (cubeCornerIndices n → X) := MeasurableSpace.pi
  have hA : A ≤ MeasurableSpace.pi := coordinateSigma_le _
  refine le_relativeCompletion_of_condExp_indicator (mΩ := MeasurableSpace.pi) hA hB
    (coordinateSigma_le _) ?_
  intro s h
  rw [coordinateSigma_singleton] at h
  obtain ⟨U, hU, rfl⟩ := h
  let b := (μ : Measure X)⟦U | fourierSigma Γ μ d⟧
  let g := fun c : cubeCornerIndices n → X => b (c u)
  have hg : StronglyMeasurable[relativeCompletion (mΩ := MeasurableSpace.pi) ρ B] g :=
    (stronglyMeasurable_condExp.comp_measurable
      (@measurable_coordinateSigma_apply _ X (fourierSigma Γ μ d) _ u (Set.mem_singleton u))).mono
      hdB
  have hgi : Integrable g ρ :=
    (measurePreserving_eval_cornerMeasure μ E hE hcover herg u z).integrable_comp_of_integrable
      integrable_condExp
  have hb := aestronglyMeasurable_of_relativeCompletion hg
  have he := condExp_cornerMeasure_indicator μ E hE hcover herg u hs hu hd hU z
  have hga := aestronglyMeasurable_of_relativeCompletion
    (hg.mono (relativeCompletion_mono ρ hB))
  rw [indicator_preimage_one]
  exact hb.congr (he.trans (condExp_of_aestronglyMeasurable' hA hga hgi)).symm

end B0182
