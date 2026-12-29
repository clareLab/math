module

public import B0182.HostKra.FourierRestriction

@[expose] public section

namespace B0182

open MeasureTheory ProbabilityTheory MeasurableSpace Filter

variable {V X : Type*} [mX : MeasurableSpace X]

theorem coordinateSigma_le_pi_of_le {m : MeasurableSpace X} (hm : m ≤ mX) (T : Set V) :
    @coordinateSigma V X m T ≤ @MeasurableSpace.pi V (fun _ => X) (fun _ => mX) :=
  (coordinateSigma_le_of_le hm T).trans (@coordinateSigma_le V X mX T)

variable {Γ : Type*} [AddCommGroup Γ] [Countable Γ]
  [StandardBorelSpace X] [AddAction Γ X] [MeasurableConstVAdd Γ X] (μ : ProbabilityMeasure X)
  [VAddInvariantMeasure Γ X μ] (E : ℕ → AddSubgroup Γ) [∀ n, Fintype (E n)] (hE : Monotone E)
  (hcover : ∀ γ : Γ, ∃ n, γ ∈ E n)

include hE hcover

theorem condIndep_fourierSigma_cubeMeasure (d : ℕ) (T : Set (Fin (d + 1) → Bool)) :
    CondIndep (@coordinateSigma _ X (fourierSigma Γ μ d) T)
      (@coordinateSigma _ X (fourierSigma Γ μ d) Set.univ) (coordinateSigma T)
      (coordinateSigma_le_pi_of_le (fourierSigma_le Γ μ d) T)
      (cubeMeasure Γ μ (d + 1) : Measure ((Fin (d + 1) → Bool) → X)) := by
  have hle := fourierSigma_le Γ μ d
  refine condIndep_of_condExp_ae_eq _ (coordinateSigma_le_pi_of_le hle _)
    (coordinateSigma_le T) (@coordinateSigma_mono _ X (fourierSigma Γ μ d) _ _ (Set.subset_univ T))
    (isPiSystem_coordinateSigma mX T)
    (coordinateSigma_eq_generateFrom mX T) ?_ ?_
  · intro s hs
    rw [coordinateSigma_eq_generateFrom mX T]
    exact measurableSet_generateFrom hs
  · intro s hs
    obtain ⟨t, U, ht, hU, rfl⟩ := exists_eq_biInter_of_mem_piiUnionInter _ hs
    obtain ⟨φ, hφ, h⟩ :=
      exists_condExp_indicator_rectangle_fourierSigma μ E hE hcover d T t ht U hU
    exact condExp_ae_eq_of_aestronglyMeasurable (coordinateSigma_le_pi_of_le hle _)
      (@coordinateSigma_mono _ X (fourierSigma Γ μ d) _ _ (Set.subset_univ T)) ⟨φ, hφ, h⟩

theorem condExp_coordinateSigma_fourierSigma (d : ℕ) (T : Set (Fin (d + 1) → Bool))
    {f : ((Fin (d + 1) → Bool) → X) → ℝ} (hf : StronglyMeasurable[coordinateSigma T] f)
    (hi : Integrable f (cubeMeasure Γ μ (d + 1) : Measure ((Fin (d + 1) → Bool) → X))) :
    let ν := (cubeMeasure Γ μ (d + 1) : Measure ((Fin (d + 1) → Bool) → X))
    ν[f | @coordinateSigma _ X (fourierSigma Γ μ d) Set.univ] =ᵐ[ν]
      ν[f | @coordinateSigma _ X (fourierSigma Γ μ d) T] :=
  condExp_ae_eq_of_condIndep _ (coordinateSigma_le T)
    (coordinateSigma_le_pi_of_le (fourierSigma_le Γ μ d) _)
    (@coordinateSigma_mono _ X (fourierSigma Γ μ d) _ _ (Set.subset_univ T))
    (CondIndep.symm (condIndep_fourierSigma_cubeMeasure μ E hE hcover d T)) hf hi

theorem condExp_fourierSigma_coordinateSigma (d : ℕ) (T : Set (Fin (d + 1) → Bool))
    {f : ((Fin (d + 1) → Bool) → X) → ℝ}
    (hf : StronglyMeasurable[@coordinateSigma _ X (fourierSigma Γ μ d) Set.univ] f)
    (hi : Integrable f (cubeMeasure Γ μ (d + 1) : Measure ((Fin (d + 1) → Bool) → X))) :
    let ν := (cubeMeasure Γ μ (d + 1) : Measure ((Fin (d + 1) → Bool) → X))
    ν[f | coordinateSigma T] =ᵐ[ν] ν[f | @coordinateSigma _ X (fourierSigma Γ μ d) T] :=
  condExp_ae_eq_of_condIndep _ (coordinateSigma_le_pi_of_le (fourierSigma_le Γ μ d) _)
    (coordinateSigma_le T) (coordinateSigma_le_of_le (fourierSigma_le Γ μ d) T)
    (condIndep_fourierSigma_cubeMeasure μ E hE hcover d T) hf hi

end B0182
