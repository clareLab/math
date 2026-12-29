module

public import B0182.ShiftSystem.Pattern
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section

namespace B0182

open MeasureTheory Finset B0057 Filter Topology
open scoped BigOperators Classical ENNReal

attribute [local instance] shiftAction

variable {q : ℕ} [NeZero q] {E : Type} [AddCommGroup E] [Fintype E] [TopologicalSpace E]
  [DiscreteTopology E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

variable (R : AffineInvariantFamily q E)

noncomputable def cosetMeasure (ω : (ℕ →₀ ZMod q) → E) : Measure ((ℕ →₀ ZMod q) → E) :=
  Measure.map (ω + ·) (haarOn (diffGroup R))

instance isProbabilityMeasure_cosetMeasure (ω : (ℕ →₀ ZMod q) → E) :
    IsProbabilityMeasure (cosetMeasure R ω) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_const_add ω).aemeasurable).2 inferInstance

variable {R}

theorem cosetMeasure_apply (ω : (ℕ →₀ ZMod q) → E) {B : Set ((ℕ →₀ ZMod q) → E)}
    (hB : MeasurableSet B) :
    cosetMeasure R ω B = ∫⁻ u, B.indicator 1 (ω + u) ∂haarOn (diffGroup R) := by
  rw [cosetMeasure, Measure.map_apply (measurable_const_add ω) hB,
    ← lintegral_indicator_one (measurable_const_add ω hB)]
  rfl

theorem measurable_cosetMeasure_apply {B : Set ((ℕ →₀ ZMod q) → E)} (hB : MeasurableSet B) :
    Measurable fun ω => cosetMeasure R ω B := by
  simp_rw [cosetMeasure_apply _ hB]
  exact Measurable.lintegral_prod_right' (f := fun z : ((ℕ →₀ ZMod q) → E) ×
    ((ℕ →₀ ZMod q) → E) => B.indicator 1 (z.1 + z.2)) ((measurable_one.indicator hB).comp
      measurable_add)

theorem lintegral_cosetMeasure {B : Set ((ℕ →₀ ZMod q) → E)} (hB : MeasurableSet B) :
    ∫⁻ ω, cosetMeasure R ω B ∂haarOn (subshift R) = haarOn (subshift R) B := by
  simp_rw [cosetMeasure_apply _ hB]
  rw [lintegral_lintegral_swap
    (f := fun ω u => B.indicator (1 : ((ℕ →₀ ZMod q) → E) → ℝ≥0∞) (ω + u))
    (((measurable_one.indicator hB).comp measurable_add).aemeasurable)]
  have h2 : ∀ᵐ u ∂haarOn (diffGroup R),
      ∫⁻ ω, B.indicator 1 (ω + u) ∂haarOn (subshift R) = haarOn (subshift R) B := by
    filter_upwards [ae_mem_haarOn (diffGroup R)] with u hu
    rw [show (fun ω => B.indicator (1 : ((ℕ →₀ ZMod q) → E) → ℝ≥0∞) (ω + u)) =
        ((· + u) ⁻¹' B).indicator 1 from rfl,
      lintegral_indicator_one (measurable_add_const u hB),
      ← Measure.map_apply (measurable_add_const u) hB, map_add_right_haarOn (subshift R) hu.1]
  rw [lintegral_congr_ae h2, lintegral_const, measure_univ, mul_one]

theorem ae_cosetMeasure_of_ae {P : ((ℕ →₀ ZMod q) → E) → Prop}
    (h : ∀ᵐ V ∂haarOn (subshift R), P V) :
    ∀ᵐ ω ∂haarOn (subshift R), ∀ᵐ V ∂cosetMeasure R ω, P V := by
  rw [ae_iff] at h
  set N := toMeasurable (haarOn (subshift R)) {V | ¬P V} with hNdef
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : haarOn (subshift R) N = 0 := by rw [measure_toMeasurable]; exact h
  have h1 := lintegral_cosetMeasure (R := R) hNm
  rw [hN0] at h1
  have h2 := (lintegral_eq_zero_iff' (measurable_cosetMeasure_apply hNm).aemeasurable).1 h1
  filter_upwards [h2] with ω hω
  rw [ae_iff]
  exact measure_mono_null (subset_toMeasurable _ _) hω

theorem map_shift_cosetMeasure {ω : (ℕ →₀ ZMod q) → E} (hω : ω ∈ subshift R)
    (γ : ℕ →₀ ZMod q) : Measure.map (fun V => γ +ᵥ V) (cosetMeasure R ω) = cosetMeasure R ω := by
  rw [cosetMeasure, Measure.map_map (measurable_shift γ) (measurable_const_add ω)]
  set d := (γ +ᵥ ω) - ω with hd
  have hdm : d ∈ diffGroup R := shift_sub_mem_diffGroup hω γ
  have e : (fun V => γ +ᵥ V) ∘ (ω + ·) = (ω + ·) ∘ (d + ·) ∘ (fun V => γ +ᵥ V) := by
    funext u
    simp only [Function.comp]
    rw [← shiftHom_apply, map_add, shiftHom_apply, shiftHom_apply, hd]
    abel
  rw [e, ← Measure.map_map (measurable_const_add ω)
      ((measurable_const_add d).comp (measurable_shift γ)),
    ← Measure.map_map (measurable_const_add d) (measurable_shift γ), map_shift_haarOn_diffGroup,
    map_add_left_haarOn _ hdm]

theorem vaddInvariantMeasure_cosetMeasure {ω : (ℕ →₀ ZMod q) → E} (hω : ω ∈ subshift R) :
    VAddInvariantMeasure (ℕ →₀ ZMod q) ((ℕ →₀ ZMod q) → E) (cosetMeasure R ω) :=
  ⟨fun γ s hs => by
    rw [← Measure.map_apply (measurable_shift γ) hs, map_shift_cosetMeasure hω]⟩

omit [NeZero q] [AddCommGroup E] [Fintype E] [TopologicalSpace E] [DiscreteTopology E]
  [SecondCountableTopology E] [BorelSpace E] in
theorem measurableConstVAdd_shift :
    MeasurableConstVAdd (ℕ →₀ ZMod q) ((ℕ →₀ ZMod q) → E) :=
  ⟨measurable_shift⟩

omit [Fintype E] in
theorem measurableSet_subshift :
    MeasurableSet (subshift R : Set ((ℕ →₀ ZMod q) → E)) :=
  (isClosed_subshift R).measurableSet

theorem ae_mem_cosetMeasure {ω : (ℕ →₀ ZMod q) → E} (hω : ω ∈ subshift R) :
    ∀ᵐ V ∂cosetMeasure R ω, V ∈ subshift R ∧
      ∀ M, restrictionHom q E M V - restrictionHom q E M ω ∈ R.derivSubgroup M 1 := by
  have hmeas : MeasurableSet {V : (ℕ →₀ ZMod q) → E | V ∈ subshift R ∧
      ∀ M, restrictionHom q E M V - restrictionHom q E M ω ∈ R.derivSubgroup M 1} := by
    have e : {V : (ℕ →₀ ZMod q) → E | V ∈ subshift R ∧
        ∀ M, restrictionHom q E M V - restrictionHom q E M ω ∈ R.derivSubgroup M 1} =
        (subshift R : Set ((ℕ →₀ ZMod q) → E)) ∩ ⋂ M : ℕ,
          {V | restrictionHom q E M V - restrictionHom q E M ω ∈ R.derivSubgroup M 1} := by
      ext V
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, SetLike.mem_coe]
    rw [e]
    exact measurableSet_subshift.inter (MeasurableSet.iInter fun M =>
      ((measurable_of_finite fun w => w - restrictionHom q E M ω).comp
        (measurable_restrictionHom M)) (Set.toFinite _).measurableSet)
  rw [cosetMeasure, ae_map_iff (measurable_const_add ω).aemeasurable hmeas]
  filter_upwards [ae_mem_haarOn (diffGroup R)] with u hu
  refine ⟨(subshift R).add_mem hω hu.1, fun M => ?_⟩
  rw [map_add, add_sub_cancel_left]
  exact hu.2 M

end B0182
