module

public import B0182.HostKra.InnerDistribution

@[expose] public section

namespace B0182

open MeasureTheory MeasurableSpace ProbabilityTheory Filter

variable {Γ X : Type*} [AddCommGroup Γ] [Countable Γ] [mX : MeasurableSpace X]
  [StandardBorelSpace X] [Nonempty X] [AddAction Γ X] [MeasurableConstVAdd Γ X]
  (μ : ProbabilityMeasure X)
  [VAddInvariantMeasure Γ X μ] (E : ℕ → AddSubgroup Γ) [∀ n, Fintype (E n)] (hE : Monotone E)
  (hcover : ∀ γ : Γ, ∃ n, γ ∈ E n)
  (herg : Statements.IsErgodicAction Γ (μ : Measure X))

include hE hcover herg

omit [Nonempty X] in
theorem indep_rightFace_of_innerIndices {n : ℕ} (u : innerIndices n) :
    Indep (coordinateSigma (Set.range rightFace)) (coordinateSigma {u.val})
      (cubeMeasure Γ μ (n + n) : Measure ((Fin (n + n) → Bool) → X)) := by
  let J := Set.range (Fin.castAdd n : Fin n → Fin (n + n))
  have he : Set.range (rightFace (n := n)) =
      {v : Fin (n + n) → Bool | ∀ j ∈ J, v j = false} := by
    ext v
    rw [rightFace_mem_range_iff]
    simp [J]
  have h : ∃ j ∈ J, u.val j ≠ false := by
    by_contra! h
    exact u.property (he.symm.subset h)
  rw [he]
  exact indep_cubeMeasure_face μ E hE hcover herg _ J (fun _ => false) u.val h

theorem map_eval_innerDistribution (n : ℕ) :
    ∀ᵐ y ∂(cubeMeasure Γ μ n : Measure ((Fin n → Bool) → X)), ∀ u : innerIndices n,
      (innerDistribution Γ μ n y).map (fun c => c u) = (μ : Measure X) := by
  let ν := (cubeMeasure Γ μ (n + n) : Measure ((Fin (n + n) → Bool) → X))
  let p := fun c : (Fin (n + n) → Bool) → X => c ∘ rightFace (n := n)
  let q := fun c : (Fin (n + n) → Bool) → X => c ∘ (Subtype.val : innerIndices n → _)
  have hp : Measurable p := measurable_comp_right _
  have hq : Measurable q := measurable_comp_right _
  have hm : ν.map p = (cubeMeasure Γ μ n : Measure ((Fin n → Bool) → X)) :=
    map_rightFace_cubeMeasure μ E hE hcover n
  refine ae_all_iff.2 fun u => ?_
  have hi := indep_rightFace_of_innerIndices μ E hE hcover herg u
  rw [← comap_restriction_eq_range, coordinateSigma_singleton, ← IndepFun_iff_Indep,
    indepFun_iff_map_prod_eq_prod_map_map hp.aemeasurable
      (measurable_pi_apply u.val).aemeasurable, map_eval_cubeMeasure] at hi
  have h := condDistrib_comp (μ := ν) hp.aemeasurable hq.aemeasurable (measurable_pi_apply u)
  have h' : condDistrib ((fun c => c u) ∘ q) p ν =ᵐ[ν.map p] Kernel.const _ (μ : Measure X) := by
    refine condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hp
      ((measurable_pi_apply u).comp hq) ?_
    rw [Measure.compProd_const]
    exact hi
  rw [hm] at h h'
  filter_upwards [h.symm.trans h'] with y hy
  rw [Kernel.map_apply _ (measurable_pi_apply u)] at hy
  exact hy

end B0182
