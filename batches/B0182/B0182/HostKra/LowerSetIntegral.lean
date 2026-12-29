module

public import B0182.HostKra.LowerSetProjection

@[expose] public section

namespace B0182

open MeasureTheory MeasurableSpace Filter Finset

variable {Γ X : Type*} [AddCommGroup Γ] [Countable Γ] [mX : MeasurableSpace X]
  [StandardBorelSpace X] [AddAction Γ X] [MeasurableConstVAdd Γ X] (μ : ProbabilityMeasure X)
  [VAddInvariantMeasure Γ X μ] (E : ℕ → AddSubgroup Γ) [∀ n, Fintype (E n)] (hE : Monotone E)
  (hcover : ∀ γ : Γ, ∃ n, γ ∈ E n)

include hE hcover

theorem condExp_eval_fourierSigma_of_isLowerSet {n d : ℕ} {S : Set (Fin n → Bool)}
    (hs : IsLowerSet S) {u : Fin n → Bool} (hu : u ∈ S)
    (hd : ∀ w ∈ S, u ≤ w → vertexWeight w ≤ d + 1)
    {f : X → ℝ} (hf : Measurable f) (hi : Integrable f (μ : Measure X)) :
    let ν := (cubeMeasure Γ μ n : Measure ((Fin n → Bool) → X))
    let B := @coordinateSigma _ X (fourierSigma Γ μ d) {u}
    ν[fun c => f (c u) | B ⊔ coordinateSigma (S \ {u})] =ᵐ[ν]
      fun c => ((μ : Measure X)[f | fourierSigma Γ μ d]) (c u) := by
  intro ν B
  let : MeasurableSpace ((Fin n → Bool) → X) := MeasurableSpace.pi
  have hp : Measurable fun c : (Fin n → Bool) → X => c u := measurable_pi_apply _
  have he : ν.map (fun c => c u) = (μ : Measure X) := map_eval_cubeMeasure Γ μ n u
  have hfi : Integrable f (ν.map (fun c => c u)) := he.symm ▸ hi
  have h := condExp_comp_comap_ae_eq (μ := ν) hp (fourierSigma_le Γ μ d) hfi
  rw [he, ← @coordinateSigma_singleton _ X (fourierSigma Γ μ d) u] at h
  exact (condExp_sup_fourierSigma_of_isLowerSet μ E hE hcover hs hu hd
    (hf.stronglyMeasurable.comp_measurable (measurable_coordinateSigma_apply
      (Set.mem_singleton u))) (hfi.comp_measurable hp)).trans h

theorem condExp_eval_complex_of_isLowerSet {n d : ℕ} {S : Set (Fin n → Bool)}
    (hs : IsLowerSet S) {u : Fin n → Bool} (hu : u ∈ S)
    (hd : ∀ w ∈ S, u ≤ w → vertexWeight w ≤ d + 1)
    {f : X → ℂ} (hf : Measurable f) (hi : Integrable f (μ : Measure X)) :
    let ν := (cubeMeasure Γ μ n : Measure ((Fin n → Bool) → X))
    let B := @coordinateSigma _ X (fourierSigma Γ μ d) {u}
    ν[fun c => f (c u) | B ⊔ coordinateSigma (S \ {u})] =ᵐ[ν]
      fun c => ((μ : Measure X)[f | fourierSigma Γ μ d]) (c u) := by
  intro ν B
  let A := B ⊔ coordinateSigma (S \ {u})
  let : MeasurableSpace ((Fin n → Bool) → X) := MeasurableSpace.pi
  have hp : MeasurePreserving (fun c => c u) ν (μ : Measure X) :=
    ⟨measurable_pi_apply _, map_eval_cubeMeasure Γ μ n u⟩
  have hi' : Integrable (fun c => f (c u)) ν := hp.integrable_comp_of_integrable hi
  have key (L : ℂ →L[ℝ] ℝ) :
      ∀ᵐ c ∂ν, L ((ν[fun c => f (c u) | A]) c) =
        L (((μ : Measure X)[f | fourierSigma Γ μ d]) (c u)) := by
    have e := condExp_eval_fourierSigma_of_isLowerSet μ E hE hcover hs hu hd
      (L.continuous.measurable.comp hf) (L.integrable_comp hi)
    exact ((L.comp_condExp_comm (m := A) hi').trans e).trans
      (hp.quasiMeasurePreserving.ae (L.comp_condExp_comm (m := fourierSigma Γ μ d) hi).symm)
  filter_upwards [key Complex.reCLM, key Complex.imCLM] with c hr hi
  exact Complex.ext hr hi

theorem integral_prod_cubeMeasure_eq_zero_of_isLowerSet {n d : ℕ} {S : Set (Fin n → Bool)}
    (hs : IsLowerSet S) {u : Fin n → Bool} (hu : u ∈ S)
    (hd : ∀ w ∈ S, u ≤ w → vertexWeight w ≤ d + 1)
    {G : (Fin n → Bool) → X → ℂ} (hG : ∀ w, Measurable (G w)) (hG1 : ∀ w x, ‖G w x‖ ≤ 1)
    (hout : ∀ w ∉ S, G w = 1)
    (hz : Statements.ghkPow (Γ := Γ) (μ : Measure X) (d + 1) (G u) = 0) :
    ∫ c, ∏ w, G w (c w) ∂(cubeMeasure Γ μ n : Measure ((Fin n → Bool) → X)) = 0 := by
  classical
  let ν := (cubeMeasure Γ μ n : Measure ((Fin n → Bool) → X))
  let B := @coordinateSigma _ X (fourierSigma Γ μ d) {u}
  let A := B ⊔ coordinateSigma (S \ {u})
  have hA : A ≤ MeasurableSpace.pi :=
    sup_le (coordinateSigma_le_pi_of_le (fourierSigma_le Γ μ d) _) (coordinateSigma_le _)
  let H := fun c : (Fin n → Bool) → X => ∏ w ∈ univ.erase u, G w (c w)
  have hH : Measurable[A] H := by
    refine Finset.measurable_prod _ fun w hw => ?_
    by_cases hwS : w ∈ S
    · have h : w ∈ S \ {u} := ⟨hwS, ne_of_mem_erase hw⟩
      exact ((hG w).comp (measurable_coordinateSigma_apply h)).mono le_sup_right le_rfl
    · rw [hout w hwS]
      exact measurable_const
  have hH1 : ∀ c, ‖H c‖ ≤ 1 := fun c =>
    (norm_prod _ _).trans_le (prod_le_one₀ (fun _ _ => norm_nonneg _) fun w _ => hG1 _ _)
  have hi : Integrable (G u) (μ : Measure X) := integrable_of_bound (hG u) (hG1 u)
  let : MeasurableSpace ((Fin n → Bool) → X) := MeasurableSpace.pi
  have hp : MeasurePreserving (fun c => c u) ν (μ : Measure X) :=
    ⟨measurable_pi_apply _, map_eval_cubeMeasure Γ μ n u⟩
  have hz' := (ghkPow_eq_zero_iff_condExp_fourierSigma μ E hE hcover d (hG u) (hG1 u)).1 hz
  have h0 : ν[fun c => G u (c u) | A] =ᵐ[ν] 0 :=
    (condExp_eval_complex_of_isLowerSet μ E hE hcover hs hu hd (hG u) hi).trans
      (hp.quasiMeasurePreserving.ae hz')
  have e : (fun c : (Fin n → Bool) → X => ∏ w, G w (c w)) = fun c => G u (c u) * H c :=
    funext fun _ => (mul_prod_erase univ _ (mem_univ u)).symm
  rw [e]
  exact integral_mul_eq_zero_of_condExp_eq_zero hA (hp.integrable_comp_of_integrable hi)
    hH.stronglyMeasurable hH1 h0

end B0182
