module

public import B0182.HostKra.CubeMeasure
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

@[expose] public section

namespace B0182

open MeasureTheory ProbabilityTheory Set

section Conditional

variable {Γ Ω : Type*} [AddGroup Γ] [AddAction Γ Ω] [mΩ : MeasurableSpace Ω]
  [MeasurableConstVAdd Γ Ω] {μ : Measure Ω} [VAddInvariantMeasure Γ Ω μ]

theorem setIntegral_vadd_of_invariant {s : Set Ω}
    (hs : MeasurableSet[invariantSigma Γ mΩ] s) (γ : Γ) (F : Ω → ℂ) :
    ∫ x in s, F (γ +ᵥ x) ∂μ = ∫ x in s, F x ∂μ := by
  rw [← integral_indicator hs.1, ← integral_indicator hs.1]
  have e : s.indicator (fun x => F (γ +ᵥ x)) = fun x => s.indicator F (γ +ᵥ x) := by
    funext x
    have hx : γ +ᵥ x ∈ s ↔ x ∈ s := Iff.of_eq (congrArg (x ∈ ·) (hs.2 γ))
    by_cases h : x ∈ s <;> simp [Set.indicator, h, hx]
  rw [e]
  exact integral_vadd_eq_self (μ := μ) (s.indicator F) (g := γ)

theorem condExp_vadd_ae_eq [IsFiniteMeasure μ] (γ : Γ) {F : Ω → ℂ} (hF : Measurable F) {C : ℝ}
    (hFC : ∀ x, ‖F x‖ ≤ C) :
    μ[(fun x => F (γ +ᵥ x)) | invariantSigma Γ mΩ] =ᵐ[μ] μ[F | invariantSigma Γ mΩ] := by
  have hiF : Integrable F μ := Integrable.of_bound hF.aestronglyMeasurable C (ae_of_all _ hFC)
  have hiFγ : Integrable (fun x => F (γ +ᵥ x)) μ :=
    Integrable.of_bound (hF.comp (measurable_const_vadd γ)).aestronglyMeasurable C
      (ae_of_all _ fun x => hFC _)
  refine (ae_eq_condExp_of_forall_setIntegral_eq (invariantSigma_le Γ mΩ) hiFγ
    (fun s _ _ => integrable_condExp.integrableOn) (fun s hs _ => ?_)
    stronglyMeasurable_condExp.aestronglyMeasurable).symm
  rw [setIntegral_condExp (invariantSigma_le Γ mΩ) hiF hs, setIntegral_vadd_of_invariant hs]

theorem integral_relativeProduct_vadd [StandardBorelSpace Ω] [IsProbabilityMeasure μ] (γ : Γ)
    {F G : Ω → ℂ} (hF : Measurable F) (hG : Measurable G) {C : ℝ} (hFC : ∀ x, ‖F x‖ ≤ C)
    (hGC : ∀ x, ‖G x‖ ≤ C) :
    ∫ q, F (γ +ᵥ q.1) * G (γ +ᵥ q.2) ∂relativeProduct μ (invariantSigma_le Γ mΩ) =
      ∫ q, F q.1 * G q.2 ∂relativeProduct μ (invariantSigma_le Γ mΩ) := by
  have h1 := integral_relativeProduct μ (invariantSigma_le Γ mΩ) (F := fun x => F (γ +ᵥ x))
    (G := fun x => G (γ +ᵥ x)) (hF.comp (measurable_const_vadd γ))
    (hG.comp (measurable_const_vadd γ)) (fun x => hFC _) (fun x => hGC _)
  rw [h1, integral_relativeProduct μ _ hF hG hFC hGC]
  refine integral_congr_ae ?_
  filter_upwards [condExp_vadd_ae_eq γ hF hFC, condExp_vadd_ae_eq γ hG hGC] with x hx hy
  rw [hx, hy]

theorem map_relativeProduct_vadd [StandardBorelSpace Ω] [IsProbabilityMeasure μ] (γ : Γ) :
    Measure.map (fun q : Ω × Ω => (γ +ᵥ q.1, γ +ᵥ q.2))
        (relativeProduct μ (invariantSigma_le Γ mΩ)) =
      relativeProduct μ (invariantSigma_le Γ mΩ) := by
  have hT : Measurable fun q : Ω × Ω => (γ +ᵥ q.1, γ +ᵥ q.2) :=
    ((measurable_const_vadd γ).comp measurable_fst).prodMk
      ((measurable_const_vadd γ).comp measurable_snd)
  have : IsProbabilityMeasure (Measure.map (fun q : Ω × Ω => (γ +ᵥ q.1, γ +ᵥ q.2))
      (relativeProduct μ (invariantSigma_le Γ mΩ))) :=
    (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).2 inferInstance
  refine ext_of_generate_finite _ generateFrom_prod.symm isPiSystem_prod ?_
    (by rw [measure_univ, measure_univ])
  rintro _ ⟨s, hs, t, ht, rfl⟩
  have hst : MeasurableSet (s ×ˢ t) := hs.prod ht
  have key : ∫ q, (s ×ˢ t).indicator (1 : Ω × Ω → ℂ) q ∂Measure.map
      (fun q : Ω × Ω => (γ +ᵥ q.1, γ +ᵥ q.2)) (relativeProduct μ (invariantSigma_le Γ mΩ)) =
      ∫ q, (s ×ˢ t).indicator (1 : Ω × Ω → ℂ) q ∂relativeProduct μ (invariantSigma_le Γ mΩ) := by
    have hind : Measurable ((s ×ˢ t).indicator (1 : Ω × Ω → ℂ)) :=
      measurable_const.indicator hst
    rw [integral_map hT.aemeasurable hind.aestronglyMeasurable]
    have hs1 : Measurable (s.indicator (1 : Ω → ℂ)) := measurable_const.indicator hs
    have ht1 : Measurable (t.indicator (1 : Ω → ℂ)) := measurable_const.indicator ht
    have hb : ∀ (u : Set Ω) x, ‖u.indicator (1 : Ω → ℂ) x‖ ≤ 1 := fun u x => by
      by_cases hx : x ∈ u <;> simp [hx]
    have e : ∀ q : Ω × Ω, (s ×ˢ t).indicator (1 : Ω × Ω → ℂ) q =
        s.indicator 1 q.1 * t.indicator 1 q.2 := fun q => Set.indicator_prod_one
    simp_rw [e]
    exact integral_relativeProduct_vadd γ hs1 ht1 (hb s) (hb t)
  have hone : (1 : Ω × Ω → ℂ) = fun _ => (1 : ℂ) := rfl
  rw [hone, integral_indicator_const _ hst, integral_indicator_const _ hst] at key
  simp only [Complex.real_smul, mul_one, Complex.ofReal_inj, measureReal_def] at key
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 key

end Conditional

section Cube

variable (Γ : Type*) {X : Type*} [AddGroup Γ] [AddAction Γ X] [MeasurableSpace X]
  [StandardBorelSpace X] [MeasurableConstVAdd Γ X]

omit [MeasurableSpace X] [StandardBorelSpace X] [MeasurableConstVAdd Γ X] in
theorem vadd_cubeJoin {n : ℕ} (γ : Γ) (q : ((Fin n → Bool) → X) × ((Fin n → Bool) → X)) :
    γ +ᵥ cubeJoin q = cubeJoin (γ +ᵥ q.1, γ +ᵥ q.2) := by
  funext ω
  simp only [Pi.vadd_apply, cubeJoin]
  split_ifs <;> rfl

omit [StandardBorelSpace X] in
theorem measurable_vadd_cube {ι : Type*} (γ : Γ) :
    Measurable fun c : ι → X => γ +ᵥ c :=
  Measurable.of_eval fun i => (measurable_const_vadd γ).comp (measurable_pi_apply i)

omit [StandardBorelSpace X] in
instance measurableConstVAdd_cube {ι : Type*} : MeasurableConstVAdd Γ (ι → X) :=
  ⟨fun γ => measurable_vadd_cube Γ γ⟩

theorem map_vadd_cubeMeasure (μ : ProbabilityMeasure X) [VAddInvariantMeasure Γ X μ] :
    ∀ (n : ℕ) (γ : Γ),
      Measure.map (fun c => γ +ᵥ c) (cubeMeasure Γ μ n : Measure ((Fin n → Bool) → X)) =
      cubeMeasure Γ μ n
  | 0, γ => by
    change Measure.map (fun c => γ +ᵥ c) (Measure.map (fun x _ => x) (μ : Measure X)) =
      Measure.map (fun x _ => x) (μ : Measure X)
    have hc : Measurable fun (x : X) (_ : Fin 0 → Bool) => x :=
      Measurable.of_eval fun _ => measurable_id
    rw [Measure.map_map (measurable_vadd_cube Γ γ) hc]
    have e : ((fun c => γ +ᵥ c) ∘ fun (x : X) (_ : Fin 0 → Bool) => x) =
        (fun (x : X) (_ : Fin 0 → Bool) => x) ∘ fun x => γ +ᵥ x := rfl
    rw [e, ← Measure.map_map hc (measurable_const_vadd γ),
      (measurePreserving_vadd γ (μ : Measure X)).map_eq]
  | n + 1, γ => by
    have : VAddInvariantMeasure Γ ((Fin n → Bool) → X)
        (cubeMeasure Γ μ n : Measure ((Fin n → Bool) → X)) :=
      ⟨fun γ' s hs => by
        rw [← Measure.map_apply (measurable_vadd_cube Γ γ') hs, map_vadd_cubeMeasure μ n γ']⟩
    rw [coe_cubeMeasure_succ, Measure.map_map (measurable_vadd_cube Γ γ) measurable_cubeJoin]
    have hT : Measurable fun q : ((Fin n → Bool) → X) × ((Fin n → Bool) → X) =>
        (γ +ᵥ q.1, γ +ᵥ q.2) :=
      ((measurable_vadd_cube Γ γ).comp measurable_fst).prodMk
        ((measurable_vadd_cube Γ γ).comp measurable_snd)
    have e : ((fun c => γ +ᵥ c) ∘ cubeJoin) =
        cubeJoin ∘ fun q : ((Fin n → Bool) → X) × ((Fin n → Bool) → X) =>
          (γ +ᵥ q.1, γ +ᵥ q.2) := funext fun q => vadd_cubeJoin Γ γ q
    rw [e, ← Measure.map_map measurable_cubeJoin hT, map_relativeProduct_vadd]

instance vaddInvariantMeasure_cubeMeasure (μ : ProbabilityMeasure X)
    [VAddInvariantMeasure Γ X μ] (n : ℕ) :
    VAddInvariantMeasure Γ ((Fin n → Bool) → X) (cubeMeasure Γ μ n : Measure _) :=
  ⟨fun γ s hs => by
    rw [← Measure.map_apply (measurable_vadd_cube Γ γ) hs, map_vadd_cubeMeasure Γ μ n γ]⟩

end Cube

end B0182
