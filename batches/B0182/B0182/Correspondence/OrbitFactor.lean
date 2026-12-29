module

public import B0182.Correspondence.OrbitMap
public import B0182.Correspondence.Seminorm
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Measure.Regular

@[expose] public section

namespace B0182

open Finset MeasureTheory Filter Topology Metric
open scoped BigOperators ComplexConjugate ENNReal

attribute [local instance] shiftAction measurableConstVAdd_closedBall

variable {Γ X : Type*} [AddCommGroup Γ] [AddAction Γ X] [MeasurableSpace X]
  [MeasurableConstVAdd Γ X]

def coordinateMap (γ : Γ) : C(Γ → closedBall (0 : ℂ) 1, ℂ) :=
  ⟨fun ζ => (ζ γ : ℂ), continuous_subtype_val.comp (continuous_apply γ)⟩

noncomputable def orbitStarSubalgebra (u : X → ℂ) (μ : Measure X) (E : ℕ → AddSubgroup Γ)
    [∀ n, Fintype (E n)] (s : ℕ) : StarSubalgebra ℂ C(Γ → closedBall (0 : ℂ) 1, ℂ) where
  carrier := {q | (fun x => q (orbitMap u x)) ∈ Submodule.span ℂ (dualLimitFunctions μ E s)}
  mul_mem' := fun {a b} ha hb => by
    change (fun x => a (orbitMap u x)) * (fun x => b (orbitMap u x)) ∈
      Submodule.span ℂ (dualLimitFunctions μ E s)
    exact mul_mem_span_dualLimitFunctions ha hb
  add_mem' := fun {a b} ha hb => by
    change (fun x => a (orbitMap u x)) + (fun x => b (orbitMap u x)) ∈
      Submodule.span ℂ (dualLimitFunctions μ E s)
    exact Submodule.add_mem _ ha hb
  algebraMap_mem' r := by
    have e : (fun x => (algebraMap ℂ C(Γ → closedBall (0 : ℂ) 1, ℂ) r) (orbitMap u x)) =
        r • fun _ => (1 : ℂ) := by
      funext x
      simp [Algebra.algebraMap_eq_smul_one]
    change (fun x => (algebraMap ℂ C(Γ → closedBall (0 : ℂ) 1, ℂ) r) (orbitMap u x)) ∈
      Submodule.span ℂ (dualLimitFunctions μ E s)
    rw [e]
    exact Submodule.smul_mem _ r (Submodule.subset_span one_mem_dualLimitFunctions)
  star_mem' := fun {a} ha => by
    change (fun x => conj (a (orbitMap u x))) ∈ Submodule.span ℂ (dualLimitFunctions μ E s)
    exact conj_mem_span_dualLimitFunctions ha

variable {μ : Measure X} [IsProbabilityMeasure μ] [VAddInvariantMeasure Γ X μ]
  {E : ℕ → AddSubgroup Γ} [∀ n, Fintype (E n)]

omit [IsProbabilityMeasure μ] in
theorem vaddInvariantMeasure_map_orbitMap {u : X → ℂ} (hu : Measurable u) :
    VAddInvariantMeasure Γ (Γ → closedBall (0 : ℂ) 1) (Measure.map (orbitMap u) μ) :=
  ⟨fun γ s hs => by
    rw [Measure.map_apply (measurable_orbitMap hu) (measurable_const_vadd γ hs),
      Measure.map_apply (measurable_orbitMap hu) hs]
    have e : orbitMap u ⁻¹' ((fun ζ => γ +ᵥ ζ) ⁻¹' s) =
        (fun x => γ +ᵥ x) ⁻¹' (orbitMap (Γ := Γ) u ⁻¹' s) := by
      ext x
      simp only [Set.mem_preimage, orbitMap_vadd]
    rw [e]
    exact VAddInvariantMeasure.measure_preimage_vadd γ (measurable_orbitMap hu hs)⟩

omit [IsProbabilityMeasure μ] in
theorem separatesPoints_orbitStarSubalgebra {s : ℕ} {u : X → ℂ}
    (hu : u ∈ dualLimitFunctions μ E s) : (orbitStarSubalgebra u μ E s).SeparatesPoints := by
  intro ζ ζ' h
  obtain ⟨γ, hγ⟩ := Function.ne_iff.1 h
  refine ⟨_, ⟨coordinateMap γ, ?_, rfl⟩, fun e => hγ (Subtype.ext e)⟩
  have e : (fun x => coordinateMap γ (orbitMap u x)) = fun x => u (γ +ᵥ x) := by
    funext x
    exact coe_orbitMap_apply hu.1 x γ
  show (fun x => coordinateMap γ (orbitMap u x)) ∈ Submodule.span ℂ (dualLimitFunctions μ E s)
  rw [e]
  exact Submodule.subset_span ⟨⟨hu.1.1.comp (measurable_const_vadd γ), fun x => hu.1.2 _⟩,
    fun n => (hu.2 n).vadd hu.1.1 γ⟩

theorem isOfOrderAtMost_map_orbitMap [Countable Γ] (hE : Monotone E)
    (hcover : ∀ γ : Γ, ∃ n, γ ∈ E n) {k : ℕ} {u : X → ℂ}
    (hu : u ∈ dualLimitFunctions μ E (k + 1)) :
    Statements.IsOfOrderAtMost Γ (Measure.map (orbitMap (Γ := Γ) u) μ) k := by
  set ν := Measure.map (orbitMap (Γ := Γ) u) μ with hν
  have hπ : Measurable (orbitMap (Γ := Γ) u) := measurable_orbitMap hu.1.1
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hπ.aemeasurable).2 inferInstance
  have : VAddInvariantMeasure Γ (Γ → closedBall (0 : ℂ) 1) ν :=
    vaddInvariantMeasure_map_orbitMap hu.1.1
  have : CompactSpace (closedBall (0 : ℂ) 1) := compactSpace_closedBall_complex
  intro g hg h0
  obtain ⟨g₀, C, hg₀, hC, hgg⟩ := exists_measurable_bound_ae_eq hg
  rw [ghkPow_congr_ae (k + 1) hgg] at h0
  have hG0 : Statements.ghkPow (Γ := Γ) μ (k + 1) (g₀ ∘ orbitMap (Γ := Γ) u) = 0 := by
    rw [← h0]
    unfold Statements.ghkPow
    refine iInf_congr fun H => ?_
    exact @cubeAverage_comp Γ (Γ → closedBall (0 : ℂ) 1) X _ _ _ _ _ ν μ _ (orbitMap u) hπ rfl
      (orbitMap_vadd u) H.1 (@Fintype.ofFinite _ H.2) (k + 1) g₀ hg₀
  set C' : ℝ := max C 0 with hC'
  have hC'0 : 0 ≤ C' := le_max_right _ _
  have hC'g : ∀ ζ, ‖g₀ ζ‖ ≤ C' := fun ζ => (hC ζ).trans (le_max_left _ _)
  have hq : ∀ q ∈ orbitStarSubalgebra u μ E (k + 1), ∫ ζ, g₀ ζ * q ζ ∂ν = 0 := by
    intro q hqA
    have hm : AEStronglyMeasurable (fun ζ => g₀ ζ * q ζ) (Measure.map (orbitMap u) μ) :=
      (hg₀.mul q.continuous.measurable).aestronglyMeasurable
    rw [hν, integral_map hπ.aemeasurable hm]
    exact integral_mul_eq_zero_of_mem_span hE hcover (hg₀.comp hπ)
      (fun x => hC (orbitMap u x)) hG0 hqA
  have hint : ∀ φ : (Γ → closedBall (0 : ℂ) 1) → ℂ, Measurable φ → ∀ B : ℝ,
      (∀ ζ, ‖φ ζ‖ ≤ B) → Integrable (fun ζ => g₀ ζ * φ ζ) ν := fun φ hφ B hB =>
    integrable_of_bound (hg₀.mul hφ) (C := C' * max B 0) fun ζ => by
      rw [norm_mul]
      exact mul_le_mul (hC'g ζ) ((hB ζ).trans (le_max_left _ _)) (norm_nonneg _) hC'0
  set φ : (Γ → closedBall (0 : ℂ) 1) → ℂ := fun ζ => conj (g₀ ζ) with hφ
  have hφm : Measurable φ := Complex.continuous_conj.measurable.comp hg₀
  have hφC : ∀ ζ, ‖φ ζ‖ ≤ C' := fun ζ => by simpa [hφ] using hC'g ζ
  have hsmall : ∀ ε : ℝ, 0 < ε → ‖∫ ζ, g₀ ζ * φ ζ ∂ν‖ ≤ 2 * C' * ε := by
    intro ε hε
    obtain ⟨c, hc, -⟩ :=
      (integrable_of_bound (μ := ν) hφm hφC).exists_boundedContinuous_integral_sub_le hε
    have hcl : c.toContinuousMap ∈ (orbitStarSubalgebra u μ E (k + 1)).topologicalClosure := by
      rw [ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _
        (separatesPoints_orbitStarSubalgebra hu)]
      exact StarSubalgebra.mem_top
    rw [← SetLike.mem_coe, StarSubalgebra.topologicalClosure_coe] at hcl
    obtain ⟨q, hqA, hcq⟩ := Metric.mem_closure_iff.1 hcl ε hε
    have hcq' : ∀ ζ, ‖c ζ - q ζ‖ ≤ ε := fun ζ => by
      rw [← dist_eq_norm]
      exact ((ContinuousMap.dist_apply_le_dist (f := c.toContinuousMap) (g := q) ζ)).trans
        hcq.le
    have hcm : Measurable c := c.continuous.measurable
    have hqm : Measurable q := q.continuous.measurable
    have hcB : ∀ ζ, ‖c ζ‖ ≤ ‖c‖ := fun ζ => c.norm_coe_le_norm ζ
    have hqB : ∀ ζ, ‖q ζ‖ ≤ ‖q‖ := fun ζ => q.norm_coe_le_norm ζ
    have i1 := hint (fun ζ => φ ζ - c ζ) (hφm.sub hcm) (C' + ‖c‖) fun ζ =>
      (norm_sub_le _ _).trans (add_le_add (hφC ζ) (hcB ζ))
    have i2 := hint (fun ζ => c ζ - q ζ) (hcm.sub hqm) ε hcq'
    have i3 := hint q hqm ‖q‖ hqB
    have e : ∫ ζ, g₀ ζ * φ ζ ∂ν = ∫ ζ, g₀ ζ * (φ ζ - c ζ) ∂ν +
        ∫ ζ, g₀ ζ * (c ζ - q ζ) ∂ν + ∫ ζ, g₀ ζ * q ζ ∂ν := by
      rw [← integral_add i1 i2, ← integral_add
        (f := fun ζ => g₀ ζ * (φ ζ - c ζ) + g₀ ζ * (c ζ - q ζ)) (i1.add i2) i3]
      refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
      ring
    have b1 : ‖∫ ζ, g₀ ζ * (φ ζ - c ζ) ∂ν‖ ≤ C' * ε := by
      refine (norm_integral_le_integral_norm _).trans ?_
      calc ∫ ζ, ‖g₀ ζ * (φ ζ - c ζ)‖ ∂ν ≤ ∫ ζ, C' * ‖φ ζ - c ζ‖ ∂ν := by
            refine integral_mono_of_nonneg (ae_of_all _ fun ζ => norm_nonneg _)
              (((integrable_of_bound (μ := ν) hφm hφC).sub
                (integrable_of_bound (μ := ν) hcm hcB)).norm.const_mul C')
              (ae_of_all _ fun ζ => ?_)
            show ‖g₀ ζ * (φ ζ - c ζ)‖ ≤ C' * ‖φ ζ - c ζ‖
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_right (hC'g ζ) (norm_nonneg _)
        _ = C' * ∫ ζ, ‖φ ζ - c ζ‖ ∂ν := integral_const_mul _ _
        _ ≤ C' * ε := mul_le_mul_of_nonneg_left hc hC'0
    have b2 : ‖∫ ζ, g₀ ζ * (c ζ - q ζ) ∂ν‖ ≤ C' * ε := by
      refine (norm_integral_le_of_norm_le_const (C := C' * ε) (ae_of_all _ fun ζ => ?_)).trans
        (by simp)
      rw [norm_mul]
      exact mul_le_mul (hC'g ζ) (hcq' ζ) (norm_nonneg _) hC'0
    rw [e, hq q hqA, add_zero]
    calc ‖∫ ζ, g₀ ζ * (φ ζ - c ζ) ∂ν + ∫ ζ, g₀ ζ * (c ζ - q ζ) ∂ν‖
        ≤ C' * ε + C' * ε := (norm_add_le _ _).trans (add_le_add b1 b2)
      _ = 2 * C' * ε := by ring
  have hzero : ∫ ζ, g₀ ζ * φ ζ ∂ν = 0 := by
    refine norm_eq_zero.1 (le_antisymm ?_ (norm_nonneg _))
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have h := hsmall (ε / (2 * C' + 1)) (by positivity)
    refine h.trans ?_
    rw [zero_add, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  have hsq : ∫ ζ, ‖g₀ ζ‖ ^ 2 ∂ν = 0 := by
    have e : ∫ ζ, g₀ ζ * φ ζ ∂ν = ((∫ ζ, ‖g₀ ζ‖ ^ 2 ∂ν : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
      simp only [hφ, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rw [e] at hzero
    exact_mod_cast hzero
  have hsqi : Integrable (fun ζ => ‖g₀ ζ‖ ^ 2) ν :=
    integrable_of_bound (hg₀.norm.pow_const 2) (C := C' ^ 2) fun ζ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hC'g ζ) 2
  have hae := (integral_eq_zero_iff_of_nonneg (fun ζ => by positivity) hsqi).1 hsq
  refine hgg.trans ?_
  filter_upwards [hae] with ζ hζ
  simpa using hζ

end B0182
