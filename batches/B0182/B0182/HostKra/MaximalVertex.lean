module

public import B0182.HostKra.VertexFactor
public import B0182.HostKra.PrincipalFace

@[expose] public section

namespace B0182

open MeasureTheory

variable {Γ X : Type*} [AddCommGroup Γ] [Countable Γ] [MeasurableSpace X] [StandardBorelSpace X]
  [AddAction Γ X] [MeasurableConstVAdd Γ X] (μ : ProbabilityMeasure X)
  [VAddInvariantMeasure Γ X μ] (E : ℕ → AddSubgroup Γ) [∀ n, Fintype (E n)]
  (hE : Monotone E) (hcover : ∀ γ : Γ, ∃ n, γ ∈ E n)

include hE hcover

theorem condExp_cubeMeasure_of_maximal {n : ℕ} (v : Fin n → Bool)
    {S : Set (Fin n → Bool)} (hs : IsLowerSet S) (hv : v ∉ S) (hl : Set.Iio v ⊆ S)
    {a b : X → ℝ} (ha : Measurable a) (ha1 : ∀ x, 0 ≤ a x ∧ a x ≤ 1)
    (hb : let d := vertexWeight v
          let ν := (cubeMeasure Γ μ d : Measure ((Fin d → Bool) → X))
          let t := fun _ : Fin d => true
          ν[fun c => a (c t) | coordinateSigma {t}ᶜ] =ᵐ[ν] fun c => b (c t)) :
    let ρ := (cubeMeasure Γ μ n : Measure ((Fin n → Bool) → X))
    ρ[fun c => a (c v) | coordinateSigma S] =ᵐ[ρ] fun c => b (c v) := by
  intro ρ
  let d := vertexWeight v
  let t := fun _ : Fin d => true
  let ν := (cubeMeasure Γ μ d : Measure ((Fin d → Bool) → X))
  have hi {m : ℕ} (u : Fin m → Bool) (η : Measure ((Fin m → Bool) → X)) [IsFiniteMeasure η] :
      Integrable (fun c => a (c u)) η := by
    refine integrable_of_bound (ha.comp (measurable_pi_apply u)) (C := 1) fun c => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (ha1 _).1]
    exact (ha1 _).2
  obtain ⟨φ, hm, hinj, _, ht, hr⟩ := exists_cubeMorphism_Iic v
  have he : Set.Iic v ∩ S = Set.Iio v := by
    refine Set.Subset.antisymm (fun u hu => ?_) (fun u hu => ⟨(Set.mem_Iio.1 hu).le, hl hu⟩)
    exact lt_of_le_of_ne (Set.mem_Iic.1 hu.1) fun e => hv (e ▸ hu.2)
  have hc := condIndepIndexSets_cubeMeasure_of_isLowerSet μ E hE hcover n
    (IsLowerSet.Iic (a := v)) hs
  have hA := condExp_ae_eq_of_condIndepIndexSets hc
    (ha.comp (measurable_coordinateSigma_apply (Set.mem_Iic.2 le_rfl))).stronglyMeasurable
    (hi v ρ)
  rw [he] at hA
  have hp : MeasurePreserving (fun c => c ∘ φ) ρ ν :=
    ⟨measurable_comp_right _, map_comp_cubeMeasure_of_isCubeMorphism μ E hE hcover n d φ hm hinj⟩
  have hB := condExp_comp_coordinateSigma hp.map_eq {t}ᶜ (hi t ν)
  have e : (fun c : (Fin d → Bool) → X => a (c t)) ∘ (fun c => c ∘ φ) =
      fun c => a (c v) := by
    funext c
    exact congrArg (fun u => a (c u)) ht
  rw [e, show φ '' {t}ᶜ = Set.Iio v from hr] at hB
  refine hA.trans (hB.trans ?_)
  filter_upwards [hp.quasiMeasurePreserving.ae hb] with c h
  exact h.trans (congrArg (fun u => b (c u)) ht)

end B0182
