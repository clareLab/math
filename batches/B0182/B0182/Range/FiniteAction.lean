module

public import B0182.Range.CoprimeAbramov
public import B0182.HostKra.Recursion

@[expose] public section

namespace B0182

open Finset MeasureTheory Filter Topology
open scoped BigOperators ComplexConjugate

variable {Γ X : Type*} [AddCommGroup Γ] [MeasurableSpace X] [AddAction Γ X] {μ : Measure X}
  [MeasurableConstVAdd Γ X] [VAddInvariantMeasure Γ X μ]

theorem isPolynomial_mono [Countable Γ] {j k : ℕ} (hjk : j ≤ k) {P : X → UnitAddCircle}
    (hP : Statements.IsPolynomial Γ μ j P) : Statements.IsPolynomial Γ μ k P := by
  refine ⟨hP.1, fun γ => ?_⟩
  have h : ∀ᵐ x ∂μ, B0057.Statements.IsNonclassicalPoly j
      (fun a : Γ => P (a +ᵥ x)) := by
    refine ae_all_iff.2 fun g => ae_all_iff.2 fun a => ?_
    have he := (measurePreserving_vadd a μ).quasiMeasurePreserving.ae (hP.2 g)
    filter_upwards [he] with x hx
    unfold B0057.Statements.cubeDiff
    simpa only [vadd_vadd, add_comm a] using hx
  filter_upwards [h] with x hx
  simpa only [B0057.Statements.cubeDiff, zero_add] using hx.mono hjk γ 0

theorem isOfOrderAtMost_one_of_finite [Finite Γ] [IsProbabilityMeasure μ] :
    Statements.IsOfOrderAtMost Γ μ 1 := by
  classical
  intro f hf h0
  obtain ⟨g, C, hg, hC, e⟩ := exists_measurable_bound_ae_eq hf
  rw [ghkPow_congr_ae (1 + 1) e] at h0
  let : Fintype Γ := Fintype.ofFinite _
  let E := fun _ : ℕ => (⊤ : AddSubgroup Γ)
  let S := carrierFinset (E 0)
  let U := fun γ : Γ => Statements.ghkPow (Γ := Γ) μ 1 (multiplicativeDerivative g γ)
  have he : 𝔼 γ ∈ S, U γ = 0 := by
    have hlim := tendsto_expect_ghkPow_multiplicativeDerivative (μ := μ) E
      (fun _ _ _ => le_rfl) (fun _ => ⟨0, AddSubgroup.mem_top _⟩) 0 hg hC
    exact (tendsto_nhds_unique tendsto_const_nhds hlim).trans h0
  have hs : (0 : Γ) ∈ S := (mem_carrierFinset _ _).2 (zero_mem _)
  have hz : U 0 = 0 := by
    rw [expect_eq_sum_div_card, div_eq_zero_iff] at he
    have hsum := he.resolve_right (by exact_mod_cast (Finset.card_pos.mpr ⟨0, hs⟩).ne')
    exact (Finset.sum_eq_zero_iff_of_nonneg fun γ _ =>
      ghkPow_nonneg (μ := μ) 0 (measurable_multiplicativeDerivative hg γ)
        (norm_multiplicativeDerivative_le hC γ)).1 hsum _ hs
  have h := integral_mul_conj_toCircle_eq_zero (μ := μ) (k := 0)
    (measurable_multiplicativeDerivative hg (0 : Γ))
    (norm_multiplicativeDerivative_le hC _) hz (isPolynomial_zero _)
  have heq : ∫ x, ‖g x‖ ^ 2 ∂μ = 0 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_zero, ← integral_complex_ofReal]
    simpa [multiplicativeDerivative, Complex.mul_conj, Complex.normSq_eq_norm_sq] using h
  have hi : Integrable (fun x => ‖g x‖ ^ 2) μ :=
    (memLp_two_of_bound (μ := μ) hg hC).integrable_norm_pow (by norm_num)
  have hzero := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hi).1 heq
  refine e.trans ?_
  filter_upwards [hzero] with x hx
  simpa using hx

theorem hasAbramovProperty_of_finite {G : Type} [AddCommGroup G] [Finite G] {k : ℕ}
    (hk : 1 ≤ k) : HasAbramovProperty G k := by
  classical
  intro Y _ _ ν hs he _
  have := hs.standardBorelSpace
  have := hs.isProbabilityMeasure
  have := hs.measurableConstVAdd
  have := hs.vaddInvariantMeasure
  let : Fintype G := Fintype.ofFinite _
  let E := fun _ : ℕ => (⊤ : AddSubgroup G)
  have h := isAbramov_one he isOfOrderAtMost_one_of_finite E (fun _ _ _ => le_rfl)
    (fun _ => ⟨0, AddSubgroup.mem_top _⟩)
  intro f hf ε hε
  obtain ⟨n, c, P, hp, ha⟩ := h f hf ε hε
  exact ⟨n, c, P, fun i => isPolynomial_mono hk (hp i), ha⟩

end B0182
