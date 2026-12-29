module

public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Algebra.BigOperators.Expect

@[expose] public section

namespace B0182

open MeasureTheory Measure TopologicalSpace Finset
open scoped BigOperators

variable {Z : Type*} [AddCommGroup Z] [TopologicalSpace Z] [IsTopologicalAddGroup Z]
  [MeasurableSpace Z] [BorelSpace Z]

variable (K : AddSubgroup Z) [CompactSpace K]

noncomputable def haarOn : Measure Z :=
  Measure.map Subtype.val (addHaarMeasure (⊤ : PositiveCompacts K))

theorem haarOn_univ : haarOn K Set.univ = 1 := by
  rw [haarOn, map_apply measurable_subtype_coe MeasurableSet.univ, Set.preimage_univ]
  have := addHaarMeasure_self (K₀ := (⊤ : PositiveCompacts K))
  rwa [PositiveCompacts.coe_top] at this

instance isProbabilityMeasure_haarOn : IsProbabilityMeasure (haarOn K) :=
  ⟨haarOn_univ K⟩

omit [IsTopologicalAddGroup Z] [MeasurableSpace Z] [BorelSpace Z] in
theorem isClosed_of_compactSpace [T2Space Z] : IsClosed (K : Set Z) := by
  have := (isCompact_range (continuous_subtype_val (p := fun x => x ∈ K))).isClosed
  rwa [Subtype.range_coe] at this

theorem haarOn_compl [T2Space Z] : haarOn K (K : Set Z)ᶜ = 0 := by
  rw [haarOn, map_apply measurable_subtype_coe (isClosed_of_compactSpace K).measurableSet.compl]
  have : (Subtype.val : K → Z) ⁻¹' (K : Set Z)ᶜ = ∅ := by
    ext x
    simp
  rw [this, measure_empty]

theorem ae_mem_haarOn [T2Space Z] : ∀ᵐ V ∂haarOn K, V ∈ K := by
  rw [ae_iff]
  exact haarOn_compl K

theorem map_add_left_haarOn {c : Z} (hc : c ∈ K) : Measure.map (c + ·) (haarOn K) = haarOn K := by
  rw [haarOn, map_map (measurable_const_add c) measurable_subtype_coe]
  have e : (c + ·) ∘ (Subtype.val : K → Z) = Subtype.val ∘ ((⟨c, hc⟩ : K) + ·) := rfl
  rw [e, ← map_map measurable_subtype_coe (measurable_const_add _), map_add_left_eq_self]

theorem map_add_right_haarOn {c : Z} (hc : c ∈ K) :
    Measure.map (· + c) (haarOn K) = haarOn K := by
  have e : (· + c) = (c + · : Z → Z) := funext fun x => add_comm x c
  rw [e, map_add_left_haarOn K hc]

theorem map_haarOn_of_surjective [SecondCountableTopology Z] (σ : Z →+ Z) (hσc : Continuous σ)
    (hσK : ∀ x ∈ K, σ x ∈ K)
    (hσs : ∀ y ∈ K, ∃ x ∈ K, σ x = y) : Measure.map σ (haarOn K) = haarOn K := by
  let σK : K →+ K :=
    { toFun := fun x => ⟨σ (x : Z), hσK (x : Z) x.2⟩
      map_zero' := Subtype.ext (map_zero σ)
      map_add' := fun x y => Subtype.ext (map_add σ (x : Z) (y : Z)) }
  have hσKc : Continuous σK := (hσc.comp continuous_subtype_val).subtype_mk _
  have : SecondCountableTopology K := TopologicalSpace.Subtype.secondCountableTopology (K : Set Z)
  set ν : Measure K := addHaarMeasure (⊤ : PositiveCompacts K) with hν
  have hνu : ν Set.univ = 1 := by
    have := addHaarMeasure_self (K₀ := (⊤ : PositiveCompacts K))
    rwa [PositiveCompacts.coe_top] at this
  have hmapu : Measure.map σK ν Set.univ = 1 := by
    rw [map_apply hσKc.measurable MeasurableSet.univ, Set.preimage_univ, hνu]
  have : IsFiniteMeasure (Measure.map σK ν) := ⟨by rw [hmapu]; exact ENNReal.one_lt_top⟩
  have : (Measure.map σK ν).IsAddLeftInvariant := by
    refine ⟨fun a => ?_⟩
    obtain ⟨b, hb, hba⟩ := hσs a a.2
    rw [map_map (measurable_const_add a) hσKc.measurable]
    have e : (a + ·) ∘ σK = σK ∘ ((⟨b, hb⟩ : K) + ·) := by
      funext x
      apply Subtype.ext
      simp [σK, hba]
    rw [e, ← map_map hσKc.measurable (measurable_const_add _), map_add_left_eq_self]
  have heq := isAddLeftInvariant_eq_smul (Measure.map σK ν) ν
  have hc : (Measure.map σK ν).addHaarScalarFactor ν = 1 := by
    have h1 := congrArg (fun m : Measure K => m Set.univ) heq
    have h2 : ((Measure.map σK ν).addHaarScalarFactor ν : ENNReal) = 1 := by
      simpa [hmapu, hνu] using h1.symm
    exact_mod_cast h2
  rw [hc, one_smul] at heq
  rw [haarOn, map_map hσc.measurable measurable_subtype_coe]
  have e : σ ∘ (Subtype.val : K → Z) = Subtype.val ∘ σK := rfl
  rw [e, ← map_map measurable_subtype_coe hσKc.measurable, heq]

theorem haarOn_preimage_eq {F : Type*} [AddCommGroup F] [MeasurableSpace F]
    [MeasurableSingletonClass F] (ψ : Z →+ F) (hψ : Measurable ψ) {c : Z} (hc : c ∈ K) (y : F) :
    haarOn K (ψ ⁻¹' {y + ψ c}) = haarOn K (ψ ⁻¹' {y}) := by
  conv_lhs => rw [← map_add_left_haarOn K hc]
  rw [map_apply (measurable_const_add c) (hψ (measurableSet_singleton _))]
  congr 1
  ext x
  simp [add_comm y]

open scoped Classical in
theorem integral_comp_haarOn [T2Space Z] {F : Type*} [AddCommGroup F] [Fintype F] [DecidableEq F]
    [MeasurableSpace F] [MeasurableSingletonClass F] (ψ : Z →+ F) (hψ : Measurable ψ)
    (L : AddSubgroup F) (hKL : ∀ x ∈ K, ψ x ∈ L) (hLK : ∀ y ∈ L, ∃ x ∈ K, ψ x = y)
    (G : F → ℝ) : ∫ V, G (ψ V) ∂haarOn K = 𝔼 y : L, G y := by
  classical
  have hfib : ∀ y ∈ L, haarOn K (ψ ⁻¹' {y}) = haarOn K (ψ ⁻¹' {0}) := by
    intro y hy
    obtain ⟨c, hc, rfl⟩ := hLK y hy
    have := haarOn_preimage_eq K ψ hψ hc 0
    rwa [zero_add] at this
  have hoff : ∀ y ∉ L, haarOn K (ψ ⁻¹' {y}) = 0 := by
    intro y hy
    refine measure_mono_null (fun x hx => ?_) (haarOn_compl K)
    intro hxK
    exact hy (Set.mem_singleton_iff.1 hx ▸ hKL x hxK)
  have htot : ∑ y : F, haarOn K (ψ ⁻¹' {y}) = 1 := by
    have := sum_measure_singleton (μ := Measure.map ψ (haarOn K)) (s := (univ : Finset F))
    simp only [map_apply hψ (measurableSet_singleton _), coe_univ,
      map_apply hψ MeasurableSet.univ, Set.preimage_univ, measure_univ] at this
    exact this
  set a := haarOn K (ψ ⁻¹' {0}) with ha
  have hsplit : ∑ y : F, haarOn K (ψ ⁻¹' {y}) = (Fintype.card L : ENNReal) * a := by
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun y => y ∈ L)]
    rw [Finset.sum_congr rfl fun y hy => hfib y (mem_filter.1 hy).2,
      Finset.sum_congr rfl fun y hy => hoff y (mem_filter.1 hy).2, sum_const_zero, add_zero,
      sum_const, nsmul_eq_mul]
    congr 1
    rw [Fintype.card_subtype]
  have hcard : (0 : ℝ) < Fintype.card L := by exact_mod_cast Fintype.card_pos
  have ha' : a.toReal = 1 / Fintype.card L := by
    have h1 : (Fintype.card L : ENNReal) * a = 1 := hsplit ▸ htot
    have h2 := congrArg ENNReal.toReal h1
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_one] at h2
    field_simp
    linarith
  rw [← integral_map hψ.aemeasurable (measurable_of_finite G).aestronglyMeasurable,
    integral_fintype _]
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun y => y ∈ L)]
  have e1 : ∀ y ∈ univ.filter (fun y => y ∈ L),
      (Measure.map ψ (haarOn K)).real {y} • G y = (1 / Fintype.card L) * G y := by
    intro y hy
    rw [measureReal_def, map_apply hψ (measurableSet_singleton _), hfib y (mem_filter.1 hy).2,
      ha', smul_eq_mul]
  have e2 : ∀ y ∈ univ.filter (fun y => y ∉ L), (Measure.map ψ (haarOn K)).real {y} • G y = 0 := by
    intro y hy
    rw [measureReal_def, map_apply hψ (measurableSet_singleton _), hoff y (mem_filter.1 hy).2,
      ENNReal.toReal_zero, zero_smul]
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, sum_const_zero, add_zero,
    ← Finset.mul_sum, Fintype.expect_eq_sum_div_card,
    Finset.sum_subtype (univ.filter fun y => y ∈ L) (p := fun y => y ∈ L) (fun y => by simp) G]
  ring
  exact Integrable.of_finite

end B0182
