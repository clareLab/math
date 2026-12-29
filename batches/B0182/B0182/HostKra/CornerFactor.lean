module

public import B0182.HostKra.FourierIndependence
public import B0182.HostKra.CornerDistribution

@[expose] public section

namespace B0182

open MeasureTheory MeasurableSpace ProbabilityTheory Filter

variable {Γ X : Type*} [AddCommGroup Γ] [Countable Γ] [mX : MeasurableSpace X]
  [Nonempty X] [StandardBorelSpace X] [AddAction Γ X] [MeasurableConstVAdd Γ X]
  (μ : ProbabilityMeasure X)
  [VAddInvariantMeasure Γ X μ] (E : ℕ → AddSubgroup Γ) [∀ n, Fintype (E n)] (hE : Monotone E)
  (hcover : ∀ γ : Γ, ∃ n, γ ∈ E n)

include hE hcover

theorem measurable_real_cornerDistribution_fourierSigma (d : ℕ)
    {s : Set (cubeCornerIndices (d + 1) → X)} (hs : MeasurableSet s) :
    Measurable[fourierSigma Γ μ d] fun x => (cornerDistribution Γ μ (d + 1) x).real s := by
  let ν := (cubeMeasure Γ μ (d + 1) : Measure ((Fin (d + 1) → Bool) → X))
  let o := fun _ : Fin (d + 1) => false
  let p := fun c : (Fin (d + 1) → Bool) → X => c o
  let q := fun c : (Fin (d + 1) → Bool) → X =>
    c ∘ (Subtype.val : cubeCornerIndices (d + 1) → _)
  have hq : Measurable q := measurable_comp_right _
  have hs' : MeasurableSet[coordinateSigma {o}ᶜ] (q ⁻¹' s) := by
    rw [coordinateSigma_eq_comap_restrict]
    exact ⟨s, hs, rfl⟩
  have hc := condDistrib_ae_eq_condExp (μ := ν) (show Measurable p from measurable_pi_apply _)
    hq hs
  have hm := aestronglyMeasurable_condExp_cubeMeasure_zero μ E hE hcover
    (stronglyMeasurable_indicator_one hs') (integrable_indicator_one hs')
  rw [coordinateSigma_singleton] at hm
  obtain ⟨g, hg, heg⟩ := hm
  intro U hU
  refine ⟨(Kernel.measurable_coe _ hs).ennreal_toReal hU, g ⁻¹' U, hg.measurable hU, ?_⟩
  exact (hc.trans heg).preimage U

theorem measurable_cornerDistribution_fourierSigma (d : ℕ) :
    Measurable[fourierSigma Γ μ d] (cornerDistribution Γ μ (d + 1)) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have h := (measurable_real_cornerDistribution_fourierSigma μ E hE hcover d hs).ennreal_ofReal
  simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] using h

omit [Nonempty X] in
theorem exists_measurableSet_corner_of_fourierSigma {d : ℕ} {A : Set X}
    (hA : MeasurableSet[fourierSigma Γ μ d] A) :
    ∃ U : Set (cubeCornerIndices (d + 1) → X),
      MeasurableSet[@MeasurableSpace.pi _ (fun _ => X) (fun _ => fourierSigma Γ μ d)] U ∧
      (fun c : (Fin (d + 1) → Bool) → X => c (fun _ => false)) ⁻¹' A
        =ᵐ[(cubeMeasure Γ μ (d + 1) : Measure ((Fin (d + 1) → Bool) → X))]
          (fun c => c ∘ Subtype.val) ⁻¹' U := by
  let o := fun _ : Fin (d + 1) => false
  let T := cubeCornerIndices (d + 1)
  let ν := (cubeMeasure Γ μ (d + 1) : Measure ((Fin (d + 1) → Bool) → X))
  let p := fun c : (Fin (d + 1) → Bool) → X => c o
  let a := (p ⁻¹' A).indicator fun _ => (1 : ℝ)
  let F := @coordinateSigma (Fin (d + 1) → Bool) X (fourierSigma Γ μ d)
  have hp : Measurable[F Set.univ, fourierSigma Γ μ d] p :=
    @measurable_coordinateSigma_apply _ X (fourierSigma Γ μ d) _ o (Set.mem_univ _)
  have ha : StronglyMeasurable[F Set.univ] a := stronglyMeasurable_const.indicator (hp hA)
  have hi : Integrable a ν := (integrable_const 1).indicator
    (coordinateSigma_le_pi_of_le (fourierSigma_le Γ μ d) _ _ (hp hA))
  have he := condExp_fourierSigma_coordinateSigma μ E hE hcover d T ha hi
  obtain ⟨-, B, hB, heB⟩ := hA
  have hb : AEStronglyMeasurable[coordinateSigma T] a ν :=
    ⟨_, stronglyMeasurable_const.indicator hB, indicator_ae_eq_of_ae_eq_set heB⟩
  have h : a =ᵐ[ν] ν[a | F T] :=
    (condExp_of_aestronglyMeasurable' (coordinateSigma_le _) hb hi).symm.trans he
  have hs : MeasurableSet[F T] ((ν[a | F T]) ⁻¹' {1}) :=
    stronglyMeasurable_condExp.measurable (measurableSet_singleton _)
  have hs' := (@coordinateSigma_eq_comap_restrict X (fourierSigma Γ μ d) _ T).le _ hs
  obtain ⟨U, hU, hU'⟩ := hs'
  refine ⟨U, hU, ?_⟩
  change p ⁻¹' A =ᵐ[ν] (fun c => c ∘ (Subtype.val : T → _)) ⁻¹' U
  rw [hU']
  filter_upwards [h] with c hc
  change c ∈ p ⁻¹' A ↔ (ν[a | F T]) c = 1
  rw [← hc]
  by_cases hx : c ∈ p ⁻¹' A <;> simp [a, hx]

end B0182
