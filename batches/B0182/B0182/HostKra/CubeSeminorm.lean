module

public import B0182.HostKra.CubeFormula
public import B0182.HostKra.Recursion

@[expose] public section

namespace B0182

open MeasureTheory Filter Topology Finset
open scoped BigOperators ComplexConjugate

theorem expect_carrierFinset {Γ : Type*} [AddCommGroup Γ] (H : AddSubgroup Γ) [Fintype H]
    (F : Γ → ℝ) : 𝔼 a ∈ carrierFinset H, F a = 𝔼 h : H, F h := by
  rw [carrierFinset, Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card,
    Finset.sum_map, Finset.card_map]
  rfl

variable {Γ X : Type*} [AddCommGroup Γ] [MeasurableSpace X] [AddAction Γ X]
  [MeasurableConstVAdd Γ X]

omit [AddAction Γ X] [MeasurableConstVAdd Γ X] in
theorem measurable_iterate_conj_comp {g : X → ℂ} (hg : Measurable g) (n : ℕ) :
    Measurable fun x => (starRingEnd ℂ)^[n] (g x) :=
  (Complex.continuous_conj.measurable.iterate n).comp hg

omit [MeasurableConstVAdd Γ X] in
theorem cubeAverage_one_eq {μ : Measure X}
    (H : AddSubgroup Γ) [Fintype H] (f : X → ℂ) :
    Statements.cubeAverage μ H 1 f =
      𝔼 a ∈ carrierFinset H, (∫ x, multiplicativeDerivative f a x ∂μ).re := by
  classical
  rw [cubeAverage_eq_re]
  unfold cubeAverageOn
  rw [expect_piFinset_insertNth (Fin.last 0), re_expect]
  refine Finset.expect_congr rfl fun a _ => ?_
  congr 1
  simp only [← cubeProduct_multiplicativeDerivative]
  have e : ∀ h : Fin 0 → Γ, cubeProduct (multiplicativeDerivative f a) h =
      multiplicativeDerivative f a := fun h => funext fun x => by simp [cubeProduct]
  simp_rw [e]
  exact Finset.expect_const (Fintype.piFinset_nonempty.2 fun j => j.elim0) _

variable [StandardBorelSpace X]

omit [MeasurableConstVAdd Γ X] in
theorem integral_prod_cubeMeasure_zero (μ : ProbabilityMeasure X) {g : X → ℂ}
    (hg : Measurable g) :
    ∫ c, ∏ ω : Fin 0 → Bool, (starRingEnd ℂ)^[#{i | ω i}] (g (c ω))
        ∂(cubeMeasure Γ μ 0 : Measure ((Fin 0 → Bool) → X)) = ∫ x, g x ∂(μ : Measure X) := by
  have hc : Measurable fun (x : X) (_ : Fin 0 → Bool) => x :=
    Measurable.of_eval fun _ => measurable_id
  change ∫ c, ∏ ω : Fin 0 → Bool, (starRingEnd ℂ)^[#{i | ω i}] (g (c ω))
      ∂(Measure.map (fun x _ => x) (μ : Measure X)) = _
  rw [integral_map hc.aemeasurable
    (measurable_prod_apply fun ω => measurable_iterate_conj_comp hg _).aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp

variable [Countable Γ]

theorem tendsto_expect_integral_cubeMeasure (μ : ProbabilityMeasure X)
    [VAddInvariantMeasure Γ X μ] (E : ℕ → AddSubgroup Γ) [∀ n, Fintype (E n)] (hE : Monotone E)
    (hcover : ∀ γ : Γ, ∃ n, γ ∈ E n) (s : ℕ) {f : X → ℂ} (hf : Measurable f)
    (hf1 : ∀ x, ‖f x‖ ≤ 1) :
    Tendsto (fun n => 𝔼 h : ↥(E n), ∫ c, ∏ ω : Fin s → Bool,
        (starRingEnd ℂ)^[#{i | ω i}] (multiplicativeDerivative f (h : Γ) (c ω))
          ∂(cubeMeasure Γ μ s : Measure ((Fin s → Bool) → X))) atTop
      (𝓝 (∫ c, ∏ ω : Fin (s + 1) → Bool, (starRingEnd ℂ)^[#{i | ω i}] (f (c ω))
        ∂(cubeMeasure Γ μ (s + 1) : Measure ((Fin (s + 1) → Bool) → X)))) := by
  have key := tendsto_integral_prod_cubeMeasure_succ μ E hE hcover (s := s)
    (fun ω x => (starRingEnd ℂ)^[#{i | ω i}] (f x)) (fun ω => measurable_iterate_conj_comp hf _)
    (fun ω x => by rw [iterate_conj_norm]; exact hf1 x)
  refine key.congr fun n => Finset.expect_congr rfl fun h _ =>
    integral_congr_ae (ae_of_all _ fun c => ?_)
  dsimp only
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun ω _ => ?_
  simp only [card_filter_insertNth]
  simp [multiplicativeDerivative, iterate_conj_conj, Function.iterate_succ_apply']

theorem re_integral_cubeMeasure_eq_ghkPow (μ : ProbabilityMeasure X)
    [VAddInvariantMeasure Γ X μ] (E : ℕ → AddSubgroup Γ) [∀ n, Fintype (E n)] (hE : Monotone E)
    (hcover : ∀ γ : Γ, ∃ n, γ ∈ E n) :
    ∀ (s : ℕ) {f : X → ℂ}, Measurable f → (∀ x, ‖f x‖ ≤ 1) →
      (∫ c, ∏ ω : Fin (s + 1) → Bool, (starRingEnd ℂ)^[#{i | ω i}] (f (c ω))
        ∂(cubeMeasure Γ μ (s + 1) : Measure ((Fin (s + 1) → Bool) → X))).re =
          Statements.ghkPow (Γ := Γ) (μ : Measure X) (s + 1) f
  | 0, f, hf, hf1 => by
    have hlim := (Complex.continuous_re.tendsto _).comp
      (tendsto_expect_integral_cubeMeasure μ E hE hcover 0 hf hf1)
    have e : ∀ n, (𝔼 h : ↥(E n), ∫ c, ∏ ω : Fin 0 → Bool,
        (starRingEnd ℂ)^[#{i | ω i}] (multiplicativeDerivative f (h : Γ) (c ω))
          ∂(cubeMeasure Γ μ 0 : Measure ((Fin 0 → Bool) → X))).re =
        Statements.cubeAverage (μ : Measure X) (E n) 1 f := by
      intro n
      rw [cubeAverage_one_eq, re_expect, expect_carrierFinset]
      refine Finset.expect_congr rfl fun h _ => ?_
      rw [integral_prod_cubeMeasure_zero μ (measurable_multiplicativeDerivative hf _)]
    exact tendsto_nhds_unique (hlim.congr e)
      (tendsto_cubeAverage_ghkPow E hE hcover 0 hf hf1)
  | s + 1, f, hf, hf1 => by
    have hlim := (Complex.continuous_re.tendsto _).comp
      (tendsto_expect_integral_cubeMeasure μ E hE hcover (s + 1) hf hf1)
    have hd1 : ∀ (a : Γ) x, ‖multiplicativeDerivative f a x‖ ≤ 1 := fun a x =>
      (norm_multiplicativeDerivative_le hf1 a x).trans_eq (one_mul 1)
    have e : ∀ n, (𝔼 h : ↥(E n), ∫ c, ∏ ω : Fin (s + 1) → Bool,
        (starRingEnd ℂ)^[#{i | ω i}] (multiplicativeDerivative f (h : Γ) (c ω))
          ∂(cubeMeasure Γ μ (s + 1) : Measure ((Fin (s + 1) → Bool) → X))).re =
        𝔼 a ∈ carrierFinset (E n), Statements.ghkPow (Γ := Γ) (μ : Measure X) (s + 1)
          (multiplicativeDerivative f a) := by
      intro n
      rw [re_expect, expect_carrierFinset]
      refine Finset.expect_congr rfl fun h _ => ?_
      exact re_integral_cubeMeasure_eq_ghkPow μ E hE hcover s
        (measurable_multiplicativeDerivative hf _) (hd1 _)
    exact tendsto_nhds_unique (hlim.congr e)
      (tendsto_expect_ghkPow_multiplicativeDerivative E hE hcover s hf hf1)

end B0182
