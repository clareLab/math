module

public import B0182.HostKra.CornerCompletion
public import Mathlib.Probability.Kernel.CondDistrib

@[expose] public section

namespace B0182

open MeasureTheory ProbabilityTheory

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]

theorem exists_measurable_leftInverse_dirac (X : Type*) [MeasurableSpace X]
    [StandardBorelSpace X] [Nonempty X] :
    ∃ r : Measure X → X, Measurable r ∧ Function.LeftInverse r Measure.dirac := by
  obtain ⟨a, ha, ha1⟩ := exists_measurableEmbedding_unitInterval X
  let f := fun x => ENNReal.ofReal (a x)
  have hf : Measurable f := ha.measurable.ennreal_ofReal
  let g (ρ : Measure X) := (∫⁻ x, f x ∂ρ).toReal
  have hg : Measurable g := (Measure.measurable_lintegral hf).ennreal_toReal
  refine ⟨ha.invFun ∘ g, ha.measurable_invFun.comp hg, fun x => ?_⟩
  have h : g (Measure.dirac x) = a x := by
    unfold g
    rw [lintegral_dirac]
    exact ENNReal.toReal_ofReal (ha1 x).1
  exact (congrArg ha.invFun h).trans (ha.leftInverse_invFun x)

theorem map_condDistrib_ae_eq_dirac {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    [StandardBorelSpace Y] [Nonempty Y] {ν : Measure Ω} [IsFiniteMeasure ν]
    {p : Ω → X} {q : Ω → Y} {F : Y → X} (hp : Measurable p) (hq : Measurable q)
    (hF : Measurable F) (he : F ∘ q =ᵐ[ν] p) :
    ∀ᵐ x ∂ν.map p, (condDistrib q p ν x).map F = Measure.dirac x := by
  have h := condDistrib_comp (μ := ν) hp.aemeasurable hq.aemeasurable hF
  rw [condDistrib_congr_left he] at h
  filter_upwards [h.symm.trans (condDistrib_self hp.aemeasurable)] with x hx
  rwa [Kernel.map_apply _ hF, Kernel.id_apply] at hx

abbrev cubeCornerIndices (n : ℕ) := ({fun _ : Fin n => false} : Set (Fin n → Bool))ᶜ

variable (Γ : Type*) [AddCommGroup Γ] [AddAction Γ X] (μ : ProbabilityMeasure X)

noncomputable def cornerDistribution (n : ℕ) : Kernel X (cubeCornerIndices n → X) :=
  condDistrib (fun c => c ∘ Subtype.val) (fun c => c (fun _ => false))
    (cubeMeasure Γ μ n : Measure ((Fin n → Bool) → X))

instance (n : ℕ) : IsMarkovKernel (cornerDistribution Γ μ n) := by
  unfold cornerDistribution
  infer_instance

variable {Γ} [Countable Γ] [MeasurableConstVAdd Γ X] [VAddInvariantMeasure Γ X μ]
  (E : ℕ → AddSubgroup Γ) [∀ n, Fintype (E n)] (hE : Monotone E) (hcover : ∀ γ : Γ, ∃ n, γ ∈ E n)

include hE hcover in
theorem exists_measurable_leftInverse_cornerDistribution {k : ℕ}
    (hord : Statements.IsOfOrderAtMost Γ (μ : Measure X) k) :
    ∃ r : Measure (cubeCornerIndices (k + 1) → X) → X, Measurable r ∧
      ∀ᵐ x ∂(μ : Measure X), r (cornerDistribution Γ μ (k + 1) x) = x := by
  obtain ⟨F, hF, he⟩ := exists_measurable_cornerCompletion μ E hE hcover hord
  obtain ⟨r, hr, hir⟩ := exists_measurable_leftInverse_dirac X
  refine ⟨r ∘ Measure.map F, hr.comp (Measure.measurable_map F hF), ?_⟩
  have h := map_condDistrib_ae_eq_dirac
    (ν := (cubeMeasure Γ μ (k + 1) : Measure ((Fin (k + 1) → Bool) → X)))
    (measurable_pi_apply (fun _ => false)) (measurable_comp_right Subtype.val) hF he
  rw [map_eval_cubeMeasure] at h
  filter_upwards [h] with x hx
  exact (congrArg r hx).trans (hir x)

end B0182
