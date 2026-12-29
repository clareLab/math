module

public import B0182.HostKra.CubeIndependence
public import B0182.HostKra.CubePermutation
public import B0182.HostKra.CubeFormula

@[expose] public section

namespace B0182

open MeasureTheory ProbabilityTheory

section Discrete

variable {X : Type*}

def cornerTriple {n : ℕ} (c : (Fin (n + 1 + 1) → Bool) → X) : Fin 3 → (Fin n → Bool) → X :=
  ![faceRestriction false (faceRestriction false c),
    faceRestriction true (faceRestriction false c),
    faceRestriction false (faceRestriction true c)]

theorem measurable_cornerTriple [MeasurableSpace X] {n : ℕ} :
    Measurable (cornerTriple (X := X) (n := n)) := by
  refine Measurable.of_eval fun i => ?_
  fin_cases i
  · exact (measurable_faceRestriction false).comp (measurable_faceRestriction false)
  · exact (measurable_faceRestriction true).comp (measurable_faceRestriction false)
  · exact (measurable_faceRestriction false).comp (measurable_faceRestriction true)

end Discrete

section Conditional

variable {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
  {ν : Measure Ω} [IsProbabilityMeasure ν]

theorem integral_mul_mul_condExp_eq (hm : m ≤ mΩ) {a b d : Ω → ℂ} (ha : Measurable a)
    (hb : Measurable b) (hd : Measurable d) (ha1 : ∀ x, ‖a x‖ ≤ 1) (hb1 : ∀ x, ‖b x‖ ≤ 1)
    (hd1 : ∀ x, ‖d x‖ ≤ 1) :
    ∫ x, a x * (ν[b|m]) x * (ν[d|m]) x ∂ν =
      ∫ x, (ν[a|m]) x * (ν[b|m]) x * (ν[d|m]) x ∂ν := by
  set β : (Ω → ℂ) → Ω → ℂ := fun f x => ∫ y, f y ∂condExpKernel ν m x with hβ
  have hβs : ∀ {f : Ω → ℂ}, Measurable f → StronglyMeasurable[m] (β f) := fun hf =>
    hf.stronglyMeasurable.integral_condExpKernel
  have hβ1 : ∀ {f : Ω → ℂ}, (∀ x, ‖f x‖ ≤ 1) → ∀ x, ‖β f x‖ ≤ 1 := fun hf1 x => by
    have h := norm_integral_le_of_norm_le_const (μ := condExpKernel ν m x) (ae_of_all _ hf1)
    simpa using h
  have hβae : ∀ {f : Ω → ℂ}, Measurable f → (∀ x, ‖f x‖ ≤ 1) → ν[f|m] =ᵐ[ν] β f :=
    fun hf hf1 => condExp_ae_eq_integral_condExpKernel hm (integrable_of_bound hf hf1)
  have hGs : StronglyMeasurable[m] (β b * β d) := (hβs hb).mul (hβs hd)
  have hG : ν[β b * β d|m] = β b * β d :=
    condExp_of_stronglyMeasurable hm hGs (integrable_of_bound (hGs.mono hm).measurable
      fun x => norm_mul_le_one_of_le_one (hβ1 hb1 x) (hβ1 hd1 x))
  calc ∫ x, a x * (ν[b|m]) x * (ν[d|m]) x ∂ν = ∫ x, a x * (ν[β b * β d|m]) x ∂ν := by
        rw [hG]
        refine integral_congr_ae ?_
        filter_upwards [hβae hb hb1, hβae hd hd1] with x h1 h2
        simp only [Pi.mul_apply, h1, h2, mul_assoc]
    _ = ∫ x, (ν[a|m]) x * (ν[β b * β d|m]) x ∂ν := integral_mul_condExp_eq hm ha ha1
    _ = _ := by
        rw [hG]
        refine integral_congr_ae ?_
        filter_upwards [hβae hb hb1, hβae hd hd1] with x h1 h2
        simp only [Pi.mul_apply, h1, h2, mul_assoc]

end Conditional

section CubeMeasure

variable {Γ X : Type*} [AddCommGroup Γ] [Countable Γ] [MeasurableSpace X] [StandardBorelSpace X]
  [AddAction Γ X] [MeasurableConstVAdd Γ X] (μ : ProbabilityMeasure X)
  [VAddInvariantMeasure Γ X μ] (E : ℕ → AddSubgroup Γ) [∀ n, Fintype (E n)] (hE : Monotone E)
  (hcover : ∀ γ : Γ, ∃ n, γ ∈ E n)

include hE hcover in
theorem integral_prod_cornerTriple (n : ℕ) {g : Fin 3 → ((Fin n → Bool) → X) → ℂ}
    (hg : ∀ i, Measurable (g i)) (hg1 : ∀ i x, ‖g i x‖ ≤ 1) :
    ∫ c, ∏ i, g i (cornerTriple c i)
        ∂(cubeMeasure Γ μ (n + 1 + 1) : Measure ((Fin (n + 1 + 1) → Bool) → X)) =
      ∫ x, ∏ i, ((cubeMeasure Γ μ n : Measure ((Fin n → Bool) → X))[g i |
          invariantSigma Γ inferInstance]) x
        ∂(cubeMeasure Γ μ n : Measure ((Fin n → Bool) → X)) := by
  have h17 := integral_mul_mul_cubeMeasure_faceRestriction μ E hE hcover n (hg 0) (hg 1) (hg 2)
    (hg1 0) (hg1 1) (hg1 2)
  have h3 := integral_mul_mul_condExp_eq (invariantSigma_le Γ _)
    (ν := (cubeMeasure Γ μ n : Measure ((Fin n → Bool) → X))) (hg 0) (hg 1) (hg 2) (hg1 0)
    (hg1 1) (hg1 2)
  calc ∫ c, ∏ i, g i (cornerTriple c i)
        ∂(cubeMeasure Γ μ (n + 1 + 1) : Measure ((Fin (n + 1 + 1) → Bool) → X))
      = ∫ c, g 0 (faceRestriction false (faceRestriction false c)) *
          g 1 (faceRestriction true (faceRestriction false c)) *
            g 2 (faceRestriction false (faceRestriction true c))
          ∂(cubeMeasure Γ μ (n + 1 + 1) : Measure ((Fin (n + 1 + 1) → Bool) → X)) :=
        integral_congr_ae (ae_of_all _ fun c => by simp [Fin.prod_univ_three, cornerTriple])
    _ = _ := h17
    _ = _ := h3
    _ = _ := integral_congr_ae (ae_of_all _ fun x => by simp [Fin.prod_univ_three])

include hE hcover in
theorem map_comp_perm_cornerTriple (n : ℕ) (σ : Equiv.Perm (Fin 3)) :
    (cubeMeasure Γ μ (n + 1 + 1) : Measure ((Fin (n + 1 + 1) → Bool) → X)).map
        (fun c => cornerTriple c ∘ σ) =
      (cubeMeasure Γ μ (n + 1 + 1) : Measure ((Fin (n + 1 + 1) → Bool) → X)).map
        cornerTriple := by
  have hT : Measurable (cornerTriple (X := X) (n := n)) := measurable_cornerTriple
  have hTσ : Measurable fun c : (Fin (n + 1 + 1) → Bool) → X => cornerTriple c ∘ σ :=
    Measurable.of_eval fun i => (measurable_pi_apply (σ i)).comp hT
  have := (Measure.isProbabilityMeasure_map_iff hT.aemeasurable (μ := (cubeMeasure Γ μ
    (n + 1 + 1) : Measure ((Fin (n + 1 + 1) → Bool) → X)))).2 inferInstance
  have := (Measure.isProbabilityMeasure_map_iff hTσ.aemeasurable (μ := (cubeMeasure Γ μ
    (n + 1 + 1) : Measure ((Fin (n + 1 + 1) → Bool) → X)))).2 inferInstance
  refine ext_of_integral_prod_indicator fun t ht => ?_
  have hm := measurable_prod_apply (g := fun i => (t i).indicator
    (1 : ((Fin n → Bool) → X) → ℂ)) fun i => measurable_one.indicator (ht i)
  rw [integral_map hTσ.aemeasurable hm.aestronglyMeasurable,
    integral_map hT.aemeasurable hm.aestronglyMeasurable]
  have e : ∀ c : (Fin (n + 1 + 1) → Bool) → X,
      ∏ i, (t i).indicator (1 : ((Fin n → Bool) → X) → ℂ) ((cornerTriple c ∘ σ) i) =
        ∏ i, (t (σ.symm i)).indicator (1 : ((Fin n → Bool) → X) → ℂ) (cornerTriple c i) :=
    fun c => by
      have h := Equiv.prod_comp σ fun i =>
        (t (σ.symm i)).indicator (1 : ((Fin n → Bool) → X) → ℂ) (cornerTriple c i)
      simp only [Equiv.symm_apply_apply] at h
      exact h
  simp only [e]
  have h₁ := integral_prod_cornerTriple μ E hE hcover n
    (g := fun i => (t (σ.symm i)).indicator (1 : ((Fin n → Bool) → X) → ℂ))
    (fun i => measurable_one.indicator (ht (σ.symm i))) fun i x => norm_indicator_one_le _ x
  have h₂ := integral_prod_cornerTriple μ E hE hcover n
    (g := fun i => (t i).indicator (1 : ((Fin n → Bool) → X) → ℂ))
    (fun i => measurable_one.indicator (ht i)) fun i x => norm_indicator_one_le _ x
  beta_reduce at h₁ h₂
  rw [h₁, h₂]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  exact Equiv.prod_comp σ.symm fun i => ((cubeMeasure Γ μ n : Measure ((Fin n → Bool) → X))[
    (t i).indicator (1 : ((Fin n → Bool) → X) → ℂ) | invariantSigma Γ inferInstance]) x

end CubeMeasure

end B0182
