module

public import B0182.HostKra.FourierSigma
public import B0182.Range.AbramovOne

@[expose] public section

namespace B0182

open MeasureTheory Filter Topology

variable {Γ X : Type*} [AddCommGroup Γ] [mX : MeasurableSpace X] [StandardBorelSpace X]
  [AddAction Γ X] (μ : ProbabilityMeasure X)

theorem aestronglyMeasurable_comp_of_fourierSigma (d : ℕ) {φ : X → ℝ}
    (hφ : StronglyMeasurable[fourierSigma Γ μ d] φ) :
    AEStronglyMeasurable[coordinateSigma {fun _ => false}ᶜ]
      (fun c : (Fin (d + 1) → Bool) → X => φ (c fun _ => false))
      (cubeMeasure Γ μ (d + 1) : Measure ((Fin (d + 1) → Bool) → X)) := by
  classical
  have hs : ∀ s : @SimpleFunc X (fourierSigma Γ μ d) ℝ,
      AEStronglyMeasurable[coordinateSigma {fun _ => false}ᶜ]
        (fun c : (Fin (d + 1) → Bool) → X => s (c fun _ => false))
        (cubeMeasure Γ μ (d + 1) : Measure ((Fin (d + 1) → Bool) → X)) := by
    intro s
    refine @SimpleFunc.induction X ℝ (fourierSigma Γ μ d) _
      (fun s => AEStronglyMeasurable[coordinateSigma {fun _ => false}ᶜ]
        (fun c : (Fin (d + 1) → Bool) → X => s (c fun _ => false))
        (cubeMeasure Γ μ (d + 1) : Measure ((Fin (d + 1) → Bool) → X))) ?_ ?_ s
    · intro a A hA
      have hA' := hA
      obtain ⟨-, B, hB, hAB⟩ := hA'
      refine ⟨B.indicator fun _ => a, stronglyMeasurable_const.indicator hB, ?_⟩
      refine EventuallyEq.trans ?_ (indicator_ae_eq_of_ae_eq_set hAB)
      refine ae_of_all _ fun c => ?_
      by_cases hc : c (fun _ => false) ∈ A
      · rw [Set.indicator_of_mem (show c ∈ (fun c => c fun _ => false) ⁻¹' A from hc)]
        show (if (c fun _ => false) ∈ A then a else 0) = a
        simp [hc]
      · rw [Set.indicator_of_notMem (show c ∉ (fun c => c fun _ => false) ⁻¹' A from hc)]
        show (if (c fun _ => false) ∈ A then a else 0) = 0
        simp [hc]
    · intro f g _ hf hg
      exact (hf.add hg).congr (ae_of_all _ fun c => by simp)
  set t : ℕ → ((Fin (d + 1) → Bool) → X) → ℝ := fun k => (hs (hφ.approx k)).mk _ with htdef
  have ht : ∀ k, StronglyMeasurable[coordinateSigma {fun _ => false}ᶜ] (t k) := fun k =>
    (hs _).stronglyMeasurable_mk
  have he : ∀ᵐ c ∂(cubeMeasure Γ μ (d + 1) : Measure ((Fin (d + 1) → Bool) → X)),
      ∀ k, (hφ.approx k) (c fun _ => false) = t k c :=
    ae_all_iff.2 fun k => (hs _).ae_eq_mk
  have hg : Measurable[coordinateSigma {fun _ => false}ᶜ]
      fun c => limsup (fun k => t k c) atTop :=
    Measurable.limsup fun k => (ht k).measurable
  refine ⟨_, hg.stronglyMeasurable, ?_⟩
  filter_upwards [he] with c hc
  exact ((hφ.tendsto_approx (c fun _ => false)).congr hc).limsup_eq.symm

omit [AddCommGroup Γ] [StandardBorelSpace X] in
theorem integrable_comp_of_map_eq {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {p : Y → X} (hp : Measurable p) (hν : ν.map p = (μ : Measure X)) {φ : X → ℝ}
    (hφ : StronglyMeasurable φ) (hφi : Integrable φ (μ : Measure X)) :
    Integrable (fun y => φ (p y)) ν :=
  (integrable_map_measure hφ.aestronglyMeasurable hp.aemeasurable).1 (by rw [hν]; exact hφi)

theorem setIntegral_comp_eq_integral_mul (d : ℕ) {S : Set ((Fin (d + 1) → Bool) → X)}
    (hS : MeasurableSet[coordinateSigma {fun _ => false}ᶜ] S) {r : X → ℝ} (hr : Measurable r)
    (hqr : (cubeMeasure Γ μ (d + 1) : Measure ((Fin (d + 1) → Bool) → X))[S.indicator fun _ => 1 |
        coordinateSigma {fun _ => false}] =ᵐ[(cubeMeasure Γ μ (d + 1) :
          Measure ((Fin (d + 1) → Bool) → X))] fun c => r (c fun _ => false))
    {φ : X → ℝ} (hφ : StronglyMeasurable φ) (hφi : Integrable φ (μ : Measure X)) :
    ∫ c in S, φ (c fun _ => false) ∂(cubeMeasure Γ μ (d + 1) :
      Measure ((Fin (d + 1) → Bool) → X)) = ∫ x, r x * φ x ∂(μ : Measure X) := by
  set ν := (cubeMeasure Γ μ (d + 1) : Measure ((Fin (d + 1) → Bool) → X)) with hν
  set o : Fin (d + 1) → Bool := fun _ => false with ho
  have hSm : MeasurableSet S := coordinateSigma_le _ S hS
  have hp : Measurable fun c : (Fin (d + 1) → Bool) → X => c o := measurable_pi_apply o
  have hmap : ν.map (fun c => c o) = (μ : Measure X) := map_eval_cubeMeasure Γ μ (d + 1) o
  have hφp : StronglyMeasurable[coordinateSigma {o}] fun c : (Fin (d + 1) → Bool) → X =>
      φ (c o) :=
    hφ.comp_measurable (measurable_coordinateSigma_apply (Set.mem_singleton o))
  have hSi : Integrable (S.indicator fun _ => (1 : ℝ)) ν := (integrable_const 1).indicator hSm
  have hφi' : Integrable (fun c : (Fin (d + 1) → Bool) → X => φ (c o)) ν :=
    integrable_comp_of_map_eq μ hp hmap hφ hφi
  have hprod : Integrable ((S.indicator fun _ => (1 : ℝ)) • fun c => φ (c o)) ν := by
    refine (hφi'.indicator hSm).congr (ae_of_all _ fun c => ?_)
    by_cases hc : c ∈ S <;> simp [hc]
  have hpull := condExp_smul_of_aestronglyMeasurable_right (m := coordinateSigma {o}) hSi hprod
    hφp.aestronglyMeasurable
  rw [← integral_indicator hSm]
  calc ∫ c, S.indicator (fun c => φ (c o)) c ∂ν
      = ∫ c, ((S.indicator fun _ => (1 : ℝ)) • fun c => φ (c o)) c ∂ν := by
        refine integral_congr_ae (ae_of_all _ fun c => ?_)
        by_cases hc : c ∈ S <;> simp [hc]
    _ = ∫ c, (ν[(S.indicator fun _ => (1 : ℝ)) • fun c => φ (c o) | coordinateSigma {o}]) c ∂ν :=
        (integral_condExp (coordinateSigma_le _)).symm
    _ = ∫ c, r (c o) * φ (c o) ∂ν := by
        refine integral_congr_ae ?_
        filter_upwards [hpull, hqr] with c h1 h2
        rw [h1, Pi.smul_apply', h2, smul_eq_mul]
    _ = ∫ x, r x * φ x ∂(μ : Measure X) := by
        have hm' : AEStronglyMeasurable (fun x => r x * φ x) (Measure.map (fun c => c o) ν) :=
          (hr.stronglyMeasurable.mul hφ).aestronglyMeasurable
        rw [← hmap, integral_map hp.aemeasurable hm']

variable [Countable Γ] [MeasurableConstVAdd Γ X] [VAddInvariantMeasure Γ X μ]
  (E : ℕ → AddSubgroup Γ) [∀ n, Fintype (E n)] (hE : Monotone E)
  (hcover : ∀ γ : Γ, ∃ n, γ ∈ E n)

include hE hcover in
theorem condExp_comp_cubeMeasure_eq_fourierSigma (d : ℕ) {f : X → ℝ} (hf : Measurable f)
    {C : ℝ} (hfC : ∀ x, ‖f x‖ ≤ C) :
    (cubeMeasure Γ μ (d + 1) : Measure ((Fin (d + 1) → Bool) → X))[fun c => f (c fun _ => false) |
      coordinateSigma {fun _ => false}ᶜ] =ᵐ[(cubeMeasure Γ μ (d + 1) :
        Measure ((Fin (d + 1) → Bool) → X))]
      fun c => ((μ : Measure X)[f | fourierSigma Γ μ d]) (c fun _ => false) := by
  have hp : Measurable fun c : (Fin (d + 1) → Bool) → X => c fun _ => false :=
    measurable_pi_apply _
  have hmap := map_eval_cubeMeasure Γ μ (d + 1) (fun _ => false)
  have hfi : Integrable f (μ : Measure X) := integrable_of_bound hf hfC
  have hgsm : StronglyMeasurable[fourierSigma Γ μ d] ((μ : Measure X)[f | fourierSigma Γ μ d]) :=
    stronglyMeasurable_condExp
  have hgm := hgsm.mono (fourierSigma_le Γ μ d)
  have hgi : Integrable ((μ : Measure X)[f | fourierSigma Γ μ d]) (μ : Measure X) :=
    integrable_condExp
  refine (ae_eq_condExp_of_forall_setIntegral_eq (coordinateSigma_le _)
    (integrable_comp_of_map_eq μ hp hmap hf.stronglyMeasurable hfi)
    (fun _ _ _ => (integrable_comp_of_map_eq μ hp hmap hgm hgi).integrableOn)
    (fun S hS _ => ?_) (aestronglyMeasurable_comp_of_fourierSigma μ d hgsm)).symm
  obtain ⟨r, hrF, hr01, hqr⟩ := exists_measurable_fourierSigma_condExp μ E hE hcover d hS
  have hr : Measurable r := hrF.mono (fourierSigma_le Γ μ d) le_rfl
  rw [setIntegral_comp_eq_integral_mul μ d hS hr hqr hgm hgi,
    setIntegral_comp_eq_integral_mul μ d hS hr hqr hf.stronglyMeasurable hfi]
  have h := integral_condExp_mul_eq (μ := (μ : Measure X)) (fourierSigma_le Γ μ d) hfi
    hrF.stronglyMeasurable (c := 1) fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hr01 x).1]
      exact (hr01 x).2
  rw [integral_congr_ae (ae_of_all _ fun x => mul_comm (r x) _),
    integral_congr_ae (ae_of_all _ fun x => mul_comm (r x) (f x))]
  exact h

end B0182
