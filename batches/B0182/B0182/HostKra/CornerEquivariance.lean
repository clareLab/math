module

public import B0182.HostKra.CornerDistribution

@[expose] public section

namespace B0182

open MeasureTheory ProbabilityTheory

variable {X Y Ω : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [StandardBorelSpace Y] [Nonempty Y] [MeasurableSpace Ω]

theorem condDistrib_comap_of_leftInverse {ν : Measure Ω} [IsProbabilityMeasure ν]
    {p : Ω → X} {q : Ω → Y} {T S : X → X} (hp : Measurable p) (hq : Measurable q)
    (hT : Measurable T) (hS : Measurable S) (hi : Function.LeftInverse S T) :
    condDistrib q p ν =ᵐ[ν.map p] (condDistrib q (T ∘ p) ν).comap T hT := by
  refine condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hp hq ?_
  have : IsProbabilityMeasure (ν.map p) :=
    (Measure.isProbabilityMeasure_map_iff hp.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (ν.map fun x => (p x, q x)) :=
    (Measure.isProbabilityMeasure_map_iff (hp.prodMk hq).aemeasurable).2 inferInstance
  refine ext_of_generate_finite _ generateFrom_prod.symm isPiSystem_prod ?_
    (by rw [measure_univ, measure_univ])
  rintro _ ⟨s, hs, t, ht, rfl⟩
  have e : (T ∘ p) ⁻¹' (S ⁻¹' s) = p ⁻¹' s := by
    ext x
    simp only [Set.mem_preimage, Function.comp_apply, hi _]
  rw [Measure.map_apply (hp.prodMk hq) (hs.prod ht), Measure.compProd_apply_prod hs ht,
    Measure.restrict_map hp hs, lintegral_map (Kernel.measurable_coe _ ht) hp]
  have h := setLIntegral_preimage_condDistrib (μ := ν) (hT.comp hp) hq.aemeasurable ht (hS hs)
  rw [e] at h
  exact h.symm

variable [StandardBorelSpace X] [Nonempty X] {Γ : Type*} [AddCommGroup Γ]
  [AddAction Γ X] [MeasurableConstVAdd Γ X] (μ : ProbabilityMeasure X)
  [VAddInvariantMeasure Γ X μ]

theorem map_vadd_cornerDistribution (n : ℕ) (γ : Γ) :
    ∀ᵐ x ∂(μ : Measure X), (cornerDistribution Γ μ n x).map (fun c => γ +ᵥ c) =
      cornerDistribution Γ μ n (γ +ᵥ x) := by
  let ν := (cubeMeasure Γ μ n : Measure ((Fin n → Bool) → X))
  let p := fun c : (Fin n → Bool) → X => c (fun _ => false)
  let q := fun c : (Fin n → Bool) → X => c ∘ (Subtype.val : cubeCornerIndices n → _)
  let R := fun c : cubeCornerIndices n → X => γ +ᵥ c
  let T := fun x : X => γ +ᵥ x
  let D := fun c : (Fin n → Bool) → X => γ +ᵥ c
  have hp : Measurable p := measurable_pi_apply _
  have hq : Measurable q := measurable_comp_right _
  have hR : Measurable R := measurable_const_vadd _
  have hT : Measurable T := measurable_const_vadd _
  have hD : Measurable D := measurable_const_vadd _
  have hm : ν.map p = (μ : Measure X) := map_eval_cubeMeasure Γ μ _ _
  have h₁ := condDistrib_comp (μ := ν) hp.aemeasurable hq.aemeasurable hR
  have h₂ := condDistrib_comap_of_leftInverse (ν := ν) hp (hR.comp hq) hT
    (measurable_const_vadd (-γ)) (fun x => neg_vadd_vadd γ x)
  have hd : ν.map D = ν := map_vadd_cubeMeasure Γ μ n γ
  have he := condDistrib_map (ν := ν) (f := D) hp.aemeasurable hq.aemeasurable hD.aemeasurable
  have transport (ρ : Measure ((Fin n → Bool) → X)) [IsFiniteMeasure ρ] (hρ : ρ = ν) :
      condDistrib q p ρ = condDistrib q p ν := by
    subst ρ
    rfl
  rw [transport _ hd] at he
  have he' : condDistrib q p ν =ᵐ[(ν.map p).map T] condDistrib (R ∘ q) (T ∘ p) ν := by
    rw [Measure.map_map hT hp]
    exact he
  rw [← hm]
  filter_upwards [h₁.symm.trans h₂, ae_of_ae_map hT.aemeasurable he'] with x hx hx'
  rw [Kernel.map_apply _ hR] at hx
  exact hx.trans hx'.symm

variable [Countable Γ] (E : ℕ → AddSubgroup Γ) [∀ n, Fintype (E n)] (hE : Monotone E)
  (hcover : ∀ γ : Γ, ∃ n, γ ∈ E n)

include hE hcover in
theorem map_eval_cornerDistribution (herg : Statements.IsErgodicAction Γ (μ : Measure X))
    (n : ℕ) (v : cubeCornerIndices n) :
    ∀ᵐ x ∂(μ : Measure X), (cornerDistribution Γ μ n x).map (fun c => c v) = (μ : Measure X) := by
  let ν := (cubeMeasure Γ μ n : Measure ((Fin n → Bool) → X))
  let p := fun c : (Fin n → Bool) → X => c (fun _ => false)
  let q := fun c : (Fin n → Bool) → X => c ∘ (Subtype.val : cubeCornerIndices n → _)
  have hp : Measurable p := measurable_pi_apply _
  have hq : Measurable q := measurable_comp_right _
  have hm : ν.map p = (μ : Measure X) := map_eval_cubeMeasure Γ μ _ _
  have hv : (fun _ : Fin n => false) ≠ v.val := Ne.symm v.property
  have h := condDistrib_comp (μ := ν) hp.aemeasurable hq.aemeasurable (measurable_pi_apply v)
  have h' : condDistrib ((fun c => c v) ∘ q) p ν =ᵐ[ν.map p] Kernel.const X (μ : Measure X) := by
    refine condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hp
      ((measurable_pi_apply v).comp hq) ?_
    rw [Measure.compProd_const, hm]
    exact map_pair_cubeMeasure μ E hE hcover herg n hv
  rw [hm] at h h'
  filter_upwards [h.symm.trans h'] with x hx
  rw [Kernel.map_apply _ (measurable_pi_apply v)] at hx
  exact hx

end B0182
