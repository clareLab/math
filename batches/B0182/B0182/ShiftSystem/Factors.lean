module

public import B0182.ShiftSystem.NonAbramov
public import B0182.ShiftSystem.Abramov
public import B0182.HostKra.Factor
public import B0057.PrimeField
public import B0057.PrimeSquare
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.Instances.Discrete
public import Mathlib.Topology.Instances.ZMod

@[expose] public section

namespace B0182

open MeasureTheory Finset B0057 Filter Topology
open scoped BigOperators Classical ENNReal

attribute [local instance] shiftAction

instance borelSpace_residueTriple_pi {p q : ℕ} [Fact p.Prime] [NeZero q] :
    BorelSpace ((ℕ →₀ ZMod q) → ResidueTriple p) :=
  @Pi.borelSpace (ℕ →₀ ZMod q) (fun _ => ResidueTriple p) inferInstance (fun _ => inferInstance)
    (fun _ => inferInstance) (fun _ => inferInstance) (fun _ => inferInstance)

theorem exists_generic_coset {p q a b k e : ℕ} [hp : Fact p.Prime] [NeZero q] (hq : q = p ^ e)
    (he : 1 ≤ e) (A : AdmissibleFamily p q a b k) :
    ∃ ω : (ℕ →₀ ZMod q) → ResidueTriple p, ω ∈ subshift A.family ∧
      ∀ᵐ V ∂cosetMeasure A.family ω, V ∈ subshift A.family ∧
        (∀ (N : ℕ) (π : Finset (Fin 0) → (Fin N → ZMod q) → ResidueTriple p),
          Tendsto (fun n => patternDeviation A.family N n 0 π V) atTop (𝓝 0)) ∧
        (∀ (M : ℕ) (π : Finset (Fin (k + 1)) → (Fin M → ZMod q) → ResidueTriple p),
          Tendsto (fun n => patternDeviation A.family M n (k + 1) π V) atTop (𝓝 0)) := by
  have h1 : ∀ᵐ V ∂haarOn (subshift A.family), V ∈ subshift A.family ∧
      (∀ (N : ℕ) (π : Finset (Fin 0) → (Fin N → ZMod q) → ResidueTriple p),
        Tendsto (fun n => patternDeviation A.family N n 0 π V) atTop (𝓝 0)) ∧
      (∀ (M : ℕ) (π : Finset (Fin (k + 1)) → (Fin M → ZMod q) → ResidueTriple p),
        Tendsto (fun n => patternDeviation A.family M n (k + 1) π V) atTop (𝓝 0)) :=
    (ae_mem_haarOn _).and ((ae_all_iff.2 fun N => ae_all_iff.2 fun π =>
      ae_tendsto_patternDeviation hq he N 0 π).and (ae_all_iff.2 fun M => ae_all_iff.2 fun π =>
        ae_tendsto_patternDeviation hq he M (k + 1) π))
  obtain ⟨ω, hω1, hω2⟩ := ((ae_mem_haarOn (subshift A.family)).and
    (ae_cosetMeasure_of_ae h1)).exists
  exact ⟨ω, hω1, hω2⟩

theorem measurableConstVAdd_shiftAction (Γ β : Type*) [AddCommGroup Γ] [MeasurableSpace β] :
    MeasurableConstVAdd Γ (Γ → β) :=
  ⟨fun _ => measurable_pi_iff.2 fun _ => measurable_pi_apply _⟩

theorem nonAbramovFactors_of_admissible {p q a b k e : ℕ} [hp : Fact p.Prime] [NeZero q]
    (hq : q = p ^ e) (he : 1 ≤ e) (hk : 1 ≤ k) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hab : k + 1 ≤ p * a + b) (hba : k + 1 ≤ a + p * b) (A : AdmissibleFamily p q a b k) :
    ∃ (X Y : Type) (_ : MeasurableSpace X) (_ : MeasurableSpace Y)
      (_ : AddAction (ℕ →₀ ZMod q) X) (_ : AddAction (ℕ →₀ ZMod q) Y)
      (μ : Measure X) (ν : Measure Y) (π : Y → X),
      Statements.IsSystem (ℕ →₀ ZMod q) μ ∧ Statements.IsSystem (ℕ →₀ ZMod q) ν ∧
      Statements.IsErgodicAction (ℕ →₀ ZMod q) μ ∧
      Statements.IsOfOrderAtMost (ℕ →₀ ZMod q) μ k ∧
      ¬ Statements.IsAbramov (ℕ →₀ ZMod q) μ k ∧
      Statements.IsErgodicAction (ℕ →₀ ZMod q) ν ∧ Statements.IsAbramov (ℕ →₀ ZMod q) ν k ∧
      Measurable π ∧ Measure.map π ν = μ ∧ ∀ (γ : ℕ →₀ ZMod q) y, π (γ +ᵥ y) = γ +ᵥ π y := by
  obtain ⟨ω, hω, hgood⟩ := exists_generic_coset hq he A
  set ν := cosetMeasure A.family ω with hν
  set μ := Measure.map (phaseSeq (p := p) (q := q)) ν with hμ
  have hYc : MeasurableConstVAdd (ℕ →₀ ZMod q) ((ℕ →₀ ZMod q) → ResidueTriple p) :=
    measurableConstVAdd_shiftAction _ _
  have hXc : MeasurableConstVAdd (ℕ →₀ ZMod q) ((ℕ →₀ ZMod q) → ℂ) :=
    measurableConstVAdd_shiftAction _ _
  have hYi : VAddInvariantMeasure (ℕ →₀ ZMod q) ((ℕ →₀ ZMod q) → ResidueTriple p) ν :=
    vaddInvariantMeasure_cosetMeasure hω
  have hXi : VAddInvariantMeasure (ℕ →₀ ZMod q) ((ℕ →₀ ZMod q) → ℂ) μ := by
    refine ⟨fun γ s hs => ?_⟩
    rw [hμ, Measure.map_apply measurable_phaseSeq (measurable_const_vadd γ hs),
      Measure.map_apply measurable_phaseSeq hs]
    exact measure_preimage_vadd ν γ (phaseSeq ⁻¹' s)
  have hμp : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff measurable_phaseSeq.aemeasurable).2 inferInstance
  have hYA : Statements.IsAbramov (ℕ →₀ ZMod q) ν k :=
    isAbramov_of_ae_mem_subshift A ν (hgood.mono fun V hV => hV.1)
  have hYe : Statements.IsErgodicAction (ℕ →₀ ZMod q) ν :=
    isErgodicAction_cosetMeasure hω (hgood.mono fun V hV => hV.2.1)
  refine ⟨(ℕ →₀ ZMod q) → ℂ, (ℕ →₀ ZMod q) → ResidueTriple p, inferInstance, inferInstance,
    shiftAction _ _, shiftAction _ _, μ, ν, phaseSeq, ⟨inferInstance, hμp, hXc, hXi⟩,
    ⟨inferInstance, inferInstance, hYc, hYi⟩,
    isErgodicAction_of_factor measurable_phaseSeq rfl (fun γ y => phaseSeq_shift γ y) hYe,
    isOfOrderAtMost_of_factor measurable_phaseSeq rfl (fun γ y => phaseSeq_shift γ y)
      (isOfOrderAtMost_of_isAbramov hYA),
    not_isAbramov_map_phaseSeq hk ha hb hab hba hω
      (hgood.mono fun V hV => ⟨hV.1, hV.2.2⟩),
    hYe, hYA, measurable_phaseSeq, rfl, fun γ y => phaseSeq_shift γ y⟩

theorem nonAbramovFactors_pullback {Γ Γ' : Type} [AddCommGroup Γ] [AddCommGroup Γ']
    (ψ : Γ →+ Γ') (hψ : Function.Surjective ψ) {k : ℕ}
    (h : ∃ (X Y : Type) (_ : MeasurableSpace X) (_ : MeasurableSpace Y)
      (_ : AddAction Γ' X) (_ : AddAction Γ' Y) (μ : Measure X) (ν : Measure Y) (π : Y → X),
      Statements.IsSystem Γ' μ ∧ Statements.IsSystem Γ' ν ∧ Statements.IsErgodicAction Γ' μ ∧
      Statements.IsOfOrderAtMost Γ' μ k ∧ ¬ Statements.IsAbramov Γ' μ k ∧
      Statements.IsErgodicAction Γ' ν ∧ Statements.IsAbramov Γ' ν k ∧
      Measurable π ∧ Measure.map π ν = μ ∧ ∀ (γ : Γ') y, π (γ +ᵥ y) = γ +ᵥ π y) :
    Statements.HasNonAbramovFactor Γ k {γ | ψ γ = 0} := by
  obtain ⟨X, Y, mX, mY, aX, aY, μ, ν, π, hsX, hsY, heX, -, hnX, heY, hAY, hπm, hπmap, hπeq⟩ := h
  let _ : AddAction Γ X := AddAction.compHom X ψ
  let _ : AddAction Γ Y := AddAction.compHom Y ψ
  have hcX : MeasurableConstVAdd Γ X :=
    ⟨fun γ => hsX.measurableConstVAdd.measurable_const_vadd (ψ γ)⟩
  have hcY : MeasurableConstVAdd Γ Y :=
    ⟨fun γ => hsY.measurableConstVAdd.measurable_const_vadd (ψ γ)⟩
  have hiX : VAddInvariantMeasure Γ X μ :=
    ⟨fun γ s hs => hsX.vaddInvariantMeasure.measure_preimage_vadd (ψ γ) hs⟩
  have hiY : VAddInvariantMeasure Γ Y ν :=
    ⟨fun γ s hs => hsY.vaddInvariantMeasure.measure_preimage_vadd (ψ γ) hs⟩
  have hpY : IsProbabilityMeasure ν := hsY.isProbabilityMeasure
  have hAY' : Statements.IsAbramov Γ ν k := (isAbramov_compHom_iff ψ hψ ν k).2 hAY
  refine ⟨X, Y, mX, mY, AddAction.compHom X ψ, AddAction.compHom Y ψ, μ, ν, π,
    ⟨hsX.standardBorelSpace, hsX.isProbabilityMeasure, hcX, hiX⟩,
    ⟨hsY.standardBorelSpace, hpY, hcY, hiY⟩,
    (isErgodicAction_compHom_iff ψ hψ μ).2 heX,
    isOfOrderAtMost_of_factor hπm hπmap (fun γ y => hπeq (ψ γ) y)
      (isOfOrderAtMost_of_isAbramov hAY'),
    fun h => hnX ((isAbramov_compHom_iff ψ hψ μ k).1 h),
    (isErgodicAction_compHom_iff ψ hψ ν).2 heY, hAY', isOfOrderAtMost_of_isAbramov hAY',
    hπm, hπmap, fun γ y => hπeq (ψ γ) y, fun γ hγ => ?_⟩
  change ψ γ = 0 at hγ
  change (∀ x : X, ψ γ +ᵥ x = x) ∧ ∀ y : Y, ψ γ +ᵥ y = y
  simp [hγ]

theorem Statements.HasNonAbramovFactor.exists_factor {Γ : Type} [AddCommGroup Γ] {k : ℕ}
    {K : Set Γ} (h : Statements.HasNonAbramovFactor Γ k K) :
    ∃ (X Y : Type) (_ : MeasurableSpace X) (_ : MeasurableSpace Y)
      (_ : AddAction Γ X) (_ : AddAction Γ Y) (μ : Measure X) (ν : Measure Y) (π : Y → X),
      Statements.IsSystem Γ μ ∧ Statements.IsSystem Γ ν ∧ Statements.IsErgodicAction Γ μ ∧
      Statements.IsOfOrderAtMost Γ μ k ∧ ¬ Statements.IsAbramov Γ μ k ∧
      Statements.IsErgodicAction Γ ν ∧ Statements.IsAbramov Γ ν k ∧
      Measurable π ∧ Measure.map π ν = μ ∧ ∀ (γ : Γ) y, π (γ +ᵥ y) = γ +ᵥ π y := by
  obtain ⟨X, Y, mX, mY, aX, aY, μ, ν, π, sx, sy, ex, ox, nx, ey, ay, -, hm, hp, he, -⟩ := h
  exact ⟨X, Y, mX, mY, aX, aY, μ, ν, π, sx, sy, ex, ox, nx, ey, ay, hm, hp, he⟩

theorem surjective_mapRange_castHom {m n : ℕ} [NeZero n] (h : n ∣ m) :
    Function.Surjective (Finsupp.mapRange.addMonoidHom
      (ZMod.castHom h (ZMod n)).toAddMonoidHom : (ℕ →₀ ZMod m) →+ (ℕ →₀ ZMod n)) := by
  intro y
  refine ⟨Finsupp.mapRange (fun z : ZMod n => ((z.val : ℕ) : ZMod m)) (by simp) y, ?_⟩
  ext i
  simp

theorem nonAbramovFactors : Statements.NonAbramovFactors := by
  intro p _ e k hcase
  have hp2 := (Fact.out : p.Prime).two_le
  rcases hcase with ⟨rfl, hk⟩ | ⟨he, hk⟩
  · obtain ⟨t, rfl⟩ : ∃ t, k = p + 3 + t := ⟨k - (p + 3), by omega⟩
    have hba : p + 3 + t + 1 ≤ 2 + p * (p + 3 + t - p - 1) := by
      rw [show p + 3 + t - p - 1 = t + 2 by omega]
      nlinarith
    have : NeZero p := ⟨by omega⟩
    exact Statements.HasNonAbramovFactor.exists_factor (nonAbramovFactors_pullback _
      (surjective_mapRange_castHom (m := p ^ 1) (n := p) (by simp))
      (nonAbramovFactors_of_admissible (q := p) (e := 1) (pow_one p).symm le_rfl (by omega)
        (by norm_num) (by omega) (by omega) hba (PrimeField.admissible (p + 3 + t) hk)))
  · obtain ⟨t, rfl⟩ : ∃ t, k = t + 2 := ⟨k - 2, by omega⟩
    have hba : t + 2 + 1 ≤ 1 + p * (t + 2 - 1) := by
      rw [show t + 2 - 1 = t + 1 by omega]
      nlinarith
    exact Statements.HasNonAbramovFactor.exists_factor (nonAbramovFactors_pullback _
      (surjective_mapRange_castHom (m := p ^ e) (n := p ^ 2) (pow_dvd_pow p he))
      (nonAbramovFactors_of_admissible (q := p ^ 2) (e := 2) rfl (by norm_num) (by omega)
        le_rfl (by omega) (by omega) hba (PrimeSquare.admissible (t + 2) hk)))

end B0182
