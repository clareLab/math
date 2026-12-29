module

public import B0182.HostKra.CubeVertexProjection
public import B0182.Coupling.Commuting

@[expose] public section

namespace B0182

open Finset MeasureTheory

variable {S X : Type*} [MeasurableSpace X]

theorem integral_prod_eq_zero_of_condExp_compl_eq_zero [Fintype S] {ν : Measure (S → X)}
    [IsFiniteMeasure ν] (o : S) {f : X → ℝ} (hf : Measurable f) (hf1 : ∀ x, ‖f x‖ ≤ 1)
    (hz : ν[fun c => f (c o) | coordinateSigma {o}ᶜ] =ᵐ[ν] 0) :
    ∫ c, ∏ i, f (c i) ∂ν = 0 := by
  classical
  let g (c : S → X) := ∏ i ∈ univ.erase o, f (c i)
  have hg : Measurable[coordinateSigma {o}ᶜ] g := Finset.measurable_prod _ fun i hi =>
    hf.comp (measurable_coordinateSigma_apply (ne_of_mem_erase hi : i ∈ ({o} : Set S)ᶜ))
  have hi : Integrable (fun c : S → X => f (c o)) ν :=
    integrable_of_bound (hf.comp (measurable_pi_apply o)) fun c => hf1 _
  have hgi : Integrable (fun c : S → X => g c * f (c o)) ν := by
    refine integrable_of_bound ((hg.mono (coordinateSigma_le _) le_rfl).mul
      (hf.comp (measurable_pi_apply o))) (C := 1) fun c => ?_
    rw [norm_mul]
    refine (mul_le_mul ?_ (hf1 _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    exact (norm_prod _ _).trans_le (prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => hf1 _)
  have e : (fun c : S → X => ∏ i, f (c i)) = fun c => g c * f (c o) := by
    funext c
    rw [mul_comm, ← mul_prod_erase univ _ (mem_univ o)]
  rw [e, integral_mul_eq_integral_mul_condExp (coordinateSigma_le _) hg.stronglyMeasurable hgi hi]
  have e' : (fun c => g c * (ν[fun d => f (d o) | coordinateSigma {o}ᶜ]) c) =ᵐ[ν]
      fun _ => (0 : ℝ) := by
    filter_upwards [hz] with c hc
    simp [hc]
  rw [integral_congr_ae e', integral_zero]

variable {Γ : Type*} [AddCommGroup Γ] [Countable Γ] [StandardBorelSpace X]
  [AddAction Γ X] [MeasurableConstVAdd Γ X] (μ : ProbabilityMeasure X)
  [VAddInvariantMeasure Γ X μ] (E : ℕ → AddSubgroup Γ) [∀ n, Fintype (E n)] (hE : Monotone E)
  (hcover : ∀ γ : Γ, ∃ n, γ ∈ E n)

include hE hcover

theorem condExp_condExp_comm_cubeMeasure {n : ℕ} {f : ((Fin n → Bool) → X) → ℝ}
    (hf : Integrable f (cubeMeasure Γ μ n : Measure ((Fin n → Bool) → X))) :
    let ν := (cubeMeasure Γ μ n : Measure ((Fin n → Bool) → X))
    let o : Fin n → Bool := fun _ => false
    ν[ν[f | coordinateSigma {o}ᶜ] | coordinateSigma {o}] =ᵐ[ν]
      ν[ν[f | coordinateSigma {o}] | coordinateSigma {o}ᶜ] :=
  condExp_condExp_comm_of_aestronglyMeasurable (coordinateSigma_le _) (coordinateSigma_le _)
    (fun _ => aestronglyMeasurable_condExp_cubeMeasure_zero μ E hE hcover) hf

theorem ae_eq_zero_of_condExp_cubeMeasure_compl_eq_zero {k : ℕ}
    (hord : Statements.IsOfOrderAtMost Γ (μ : Measure X) k)
    {f : X → ℝ} (hf : Measurable f) (hf1 : ∀ x, ‖f x‖ ≤ 1)
    (hz : let ν := (cubeMeasure Γ μ (k + 1) : Measure ((Fin (k + 1) → Bool) → X))
          let o : Fin (k + 1) → Bool := fun _ => false
          ν[fun c => f (c o) | coordinateSigma {o}ᶜ] =ᵐ[ν] 0) :
    f =ᵐ[(μ : Measure X)] 0 := by
  let F : X → ℂ := fun x => f x
  have hF : Measurable F := Complex.measurable_ofReal.comp hf
  have hF1 : ∀ x, ‖F x‖ ≤ 1 := fun x => by simpa [F] using hf1 x
  have e : ∀ (n : ℕ) (x : X), (starRingEnd ℂ)^[n] (F x) = F x := by
    intro n x
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih]; simp [F]
  have h0 : Statements.ghkPow (Γ := Γ) (μ : Measure X) (k + 1) F = 0 := by
    rw [← re_integral_cubeMeasure_eq_ghkPow μ E hE hcover k hF hF1]
    simp only [e]
    have h := integral_prod_eq_zero_of_condExp_compl_eq_zero
      (fun _ : Fin (k + 1) => false) hf hf1 hz
    simp only [F, ← Complex.ofReal_prod, integral_complex_ofReal, h, Complex.ofReal_re]
  have h := hord F (memLp_top_of_bound hF.aestronglyMeasurable 1 (ae_of_all _ hF1)) h0
  filter_upwards [h] with x hx
  exact congrArg Complex.re hx

end B0182
