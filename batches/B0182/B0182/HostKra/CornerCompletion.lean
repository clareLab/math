module

public import B0182.HostKra.CubeCorner
public import Mathlib.MeasureTheory.Function.FactorsThrough
public import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal

@[expose] public section

namespace B0182

open MeasureTheory

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]

theorem exists_measurableEmbedding_unitInterval (X : Type*) [MeasurableSpace X]
    [StandardBorelSpace X] :
    ∃ a : X → ℝ, MeasurableEmbedding a ∧ ∀ x, 0 ≤ a x ∧ a x ≤ 1 := by
  obtain ⟨f, hf⟩ := exists_measurableEmbedding_real X
  let u := fun x => Real.exp (f x)
  have hu : Measurable u := Real.continuous_exp.measurable.comp hf.measurable
  have hp : ∀ x, 0 < u x := fun x => Real.exp_pos _
  have hd : ∀ x, 0 < 1 + u x := fun x => add_pos zero_lt_one (hp x)
  refine ⟨fun x => u x / (1 + u x), (hu.div (measurable_const.add hu)).measurableEmbedding ?_,
    fun x => ⟨div_nonneg (hp x).le (hd x).le, (div_le_one (hd x)).2 (by linarith)⟩⟩
  intro x y h
  have e := (div_eq_div_iff (hd x).ne' (hd y).ne').1 h
  have he : u x = u y := by nlinarith
  exact hf.injective (Real.exp_injective he)

variable {Γ : Type*} [AddCommGroup Γ] [Countable Γ] [AddAction Γ X] [MeasurableConstVAdd Γ X]
  (μ : ProbabilityMeasure X) [VAddInvariantMeasure Γ X μ] (E : ℕ → AddSubgroup Γ)
  [∀ n, Fintype (E n)] (hE : Monotone E) (hcover : ∀ γ : Γ, ∃ n, γ ∈ E n)

include hE hcover

theorem condExp_cubeMeasure_compl_ae_eq {k : ℕ}
    (hord : Statements.IsOfOrderAtMost Γ (μ : Measure X) k)
    {a : X → ℝ} (ha : Measurable a) (ha1 : ∀ x, 0 ≤ a x ∧ a x ≤ 1) :
    let ν := (cubeMeasure Γ μ (k + 1) : Measure ((Fin (k + 1) → Bool) → X))
    let o : Fin (k + 1) → Bool := fun _ => false
    ν[fun c => a (c o) | coordinateSigma {o}ᶜ] =ᵐ[ν] fun c => a (c o) := by
  intro ν o
  let K := ({o} : Set (Fin (k + 1) → Bool))ᶜ
  let A := fun c : (Fin (k + 1) → Bool) → X => a (c o)
  have hA : Measurable[coordinateSigma {o}] A :=
    ha.comp (measurable_coordinateSigma_apply (Set.mem_singleton o))
  have hi : Integrable A ν := integrable_of_bound ((hA.mono (coordinateSigma_le _) le_rfl))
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
  let G := fun c : (Fin (k + 1) → Bool) → X => g (c o)
  have eG : G =ᵐ[ν] ν[A | coordinateSigma K] := by
    filter_upwards [hc, h0, h1] with c h h₀ h₁
    change b (c o) = _ at h
    change max 0 (min 1 (b (c o))) = _
    rw [h, min_eq_right h₁]
    exact max_eq_right h₀
  have hiG : Integrable G ν := integrable_condExp.congr eG.symm
  have hZ : ν[A - G | coordinateSigma K] =ᵐ[ν] 0 := by
    refine (condExp_sub hi hiG _).trans ?_
    have hGG := condExp_of_aestronglyMeasurable' (coordinateSigma_le K)
      (stronglyMeasurable_condExp.aestronglyMeasurable.congr eG.symm) hiG
    filter_upwards [hGG.trans eG] with c h
    simp [h]
  have hzero := ae_eq_zero_of_condExp_cubeMeasure_compl_eq_zero μ E hE hcover hord
    (f := a - g) (ha.sub hg) (fun x => by
      rw [Pi.sub_apply, Real.norm_eq_abs]
      exact abs_le.2 ⟨by linarith [(ha1 x).1, (hg1 x).2],
        by linarith [(ha1 x).2, (hg1 x).1]⟩) hZ
  have hmap : ν.map (fun c => c o) = (μ : Measure X) := map_eval_cubeMeasure Γ μ _ _
  rw [← hmap] at hzero
  refine eG.symm.trans ?_
  filter_upwards [ae_of_ae_map (measurable_pi_apply o).aemeasurable hzero] with c h
  exact (sub_eq_zero.mp h).symm

theorem exists_measurable_cornerCompletion {k : ℕ}
    (hord : Statements.IsOfOrderAtMost Γ (μ : Measure X) k) :
    let K := ({fun _ : Fin (k + 1) => false} : Set (Fin (k + 1) → Bool))ᶜ
    ∃ F : (K → X) → X, Measurable F ∧
      ∀ᵐ c ∂(cubeMeasure Γ μ (k + 1) : Measure ((Fin (k + 1) → Bool) → X)),
        F (c ∘ Subtype.val) = c (fun _ => false) := by
  intro K
  let ν := (cubeMeasure Γ μ (k + 1) : Measure ((Fin (k + 1) → Bool) → X))
  let o : Fin (k + 1) → Bool := fun _ => false
  have : Nonempty X := ⟨(ae_of_all (μ : Measure X) fun _ => trivial).exists.choose⟩
  obtain ⟨a, ha, ha1⟩ := exists_measurableEmbedding_unitInterval X
  have h := condExp_cubeMeasure_compl_ae_eq μ E hE hcover hord ha.measurable ha1
  have hm : Measurable[coordinateSigma K] (ν[fun c => a (c o) | coordinateSigma K]) :=
    stronglyMeasurable_condExp.measurable
  obtain ⟨g, hg, eg⟩ :=
    (hm.mono (coordinateSigma_eq_comap_restrict K).le le_rfl).exists_eq_measurable_comp
  refine ⟨ha.invFun ∘ g, ha.measurable_invFun.comp hg, ?_⟩
  filter_upwards [h] with c hc
  have e : g (c ∘ Subtype.val) = a (c o) := (congrFun eg c).symm.trans hc
  exact (congrArg ha.invFun e).trans (ha.leftInverse_invFun _)

end B0182
