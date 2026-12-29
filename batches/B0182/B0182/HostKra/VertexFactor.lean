module

public import B0182.HostKra.CornerCompletion

@[expose] public section

namespace B0182

open MeasureTheory

variable {Γ X : Type*} [AddCommGroup Γ] [Countable Γ] [MeasurableSpace X] [StandardBorelSpace X]
  [AddAction Γ X] [MeasurableConstVAdd Γ X] (μ : ProbabilityMeasure X)
  [VAddInvariantMeasure Γ X μ] (E : ℕ → AddSubgroup Γ) [∀ n, Fintype (E n)]
  (hE : Monotone E) (hcover : ∀ γ : Γ, ∃ n, γ ∈ E n)

include hE hcover

theorem exists_condExp_cubeMeasure_compl (n : ℕ) {a : X → ℝ}
    (ha : Measurable a) (ha1 : ∀ x, 0 ≤ a x ∧ a x ≤ 1) :
    ∃ b : X → ℝ, Measurable b ∧ (∀ x, 0 ≤ b x ∧ b x ≤ 1) ∧
      ∀ v : Fin n → Bool, let ν := (cubeMeasure Γ μ n : Measure ((Fin n → Bool) → X))
        ν[fun c => a (c v) | coordinateSigma {v}ᶜ] =ᵐ[ν] fun c => b (c v) := by
  let ν := (cubeMeasure Γ μ n : Measure ((Fin n → Bool) → X))
  let o := fun _ : Fin n => false
  let K := ({o} : Set (Fin n → Bool))ᶜ
  let A := fun c : (Fin n → Bool) → X => a (c o)
  have hA : Measurable[coordinateSigma {o}] A :=
    ha.comp (measurable_coordinateSigma_apply (Set.mem_singleton o))
  have hi : Integrable A ν := integrable_of_bound (hA.mono (coordinateSigma_le _) le_rfl)
    (C := 1) fun c => by
      rw [Real.norm_eq_abs, abs_of_nonneg (ha1 _).1]
      exact (ha1 _).2
  have hc := condExp_condExp_comm_cubeMeasure μ E hE hcover hi
  change ν[ν[A | coordinateSigma K] | coordinateSigma {o}] =ᵐ[ν]
    ν[ν[A | coordinateSigma {o}] | coordinateSigma K] at hc
  rw [condExp_of_stronglyMeasurable (coordinateSigma_le _) hA.stronglyMeasurable hi] at hc
  have hm : Measurable[coordinateSigma {o}] (ν[ν[A | coordinateSigma K] | coordinateSigma {o}]) :=
    stronglyMeasurable_condExp.measurable
  obtain ⟨b, hb, eb⟩ :=
    (hm.mono (coordinateSigma_singleton o).le le_rfl).exists_eq_measurable_comp
  rw [eb] at hc
  let g (x : X) := max 0 (min 1 (b x))
  have hg : Measurable g := measurable_const.max (measurable_const.min hb)
  have hg1 : ∀ x, 0 ≤ g x ∧ g x ≤ 1 := fun x =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have h0 : 0 ≤ᵐ[ν] ν[A | coordinateSigma K] := condExp_nonneg (ae_of_all _ fun c => (ha1 _).1)
  have h1 : ν[A | coordinateSigma K] ≤ᵐ[ν] fun _ => (1 : ℝ) := by
    have h := condExp_mono (m := coordinateSigma K) hi (integrable_const (1 : ℝ))
      (ae_of_all _ fun c => (ha1 _).2)
    rwa [condExp_const (coordinateSigma_le _)] at h
  have hbase : ν[A | coordinateSigma K] =ᵐ[ν] fun c => g (c o) := by
    filter_upwards [hc, h0, h1] with c h h₀ h₁
    change b (c o) = _ at h
    change 0 ≤ (ν[A | coordinateSigma K]) c at h₀
    rw [show g (c o) = max 0 (min 1 (b (c o))) from rfl, h, min_eq_right h₁, max_eq_right h₀]
  refine ⟨g, hg, hg1, fun v => ?_⟩
  have hvo : cubeXor v o = v := funext fun i => by simp [cubeXor, o]
  have him : cubeXor v '' K = {v}ᶜ := by
    ext w
    constructor
    · rintro ⟨u, hu, rfl⟩ e
      exact hu (cubeXor_injective v ((show cubeXor v u = v from e).trans hvo.symm))
    · intro hw
      exact ⟨cubeXor v w, fun e => hw ((cubeXor_cubeXor v w).symm.trans
        ((congrArg (cubeXor v) (show cubeXor v w = o from e)).trans hvo)), cubeXor_cubeXor _ _⟩
  have hmap : ν.map (fun c => c ∘ cubeXor v) = ν :=
    map_comp_cubeXor_cubeMeasure μ E hE hcover n v
  have h := condExp_comp_coordinateSigma hmap K hi
  rw [him] at h
  have e : A ∘ (fun c => c ∘ cubeXor v) = fun c => a (c v) := by
    funext c
    simp only [A, Function.comp_apply, hvo]
  rw [e] at h
  refine h.trans ?_
  have hp : MeasurePreserving (fun c => c ∘ cubeXor v) ν ν :=
    ⟨measurable_comp_right _, hmap⟩
  filter_upwards [hp.quasiMeasurePreserving.ae hbase] with c hc'
  simpa only [Function.comp_apply, hvo] using hc'

end B0182
