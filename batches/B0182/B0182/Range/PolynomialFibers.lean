module

public import B0182.Nilspace.CyclicSeparation
public import B0182.Range.CyclicReduction

@[expose] public section

namespace B0182

open Finset MeasureTheory MeasurableSpace
open scoped ENNReal

variable {Γ Z X : Type} [AddCommGroup Γ] [TopologicalSpace Z] [AddAction Γ Z]
  [mX : MeasurableSpace X] [AddAction Γ X] {μ : Measure X} [IsProbabilityMeasure μ]
  {π : X → Z} {k : ℕ}

omit [IsProbabilityMeasure μ] in
theorem IsOrbitPolynomial.comp_isPolynomial [MeasurableSpace Z] [BorelSpace Z]
    (hπ : Measurable π) (he : ∀ γ : Γ, ∀ᵐ x ∂μ, π (γ +ᵥ x) = γ +ᵥ π x)
    {P : Z → UnitAddCircle} (hp : IsOrbitPolynomial Γ k P) :
    Statements.IsPolynomial Γ μ k (P ∘ π) :=
  isPolynomial_comp hπ rfl he
    ⟨hp.1.continuous.measurable, fun γ => ae_of_all _ (hp.mem γ)⟩

theorem exists_approx_of_isPolynomial {P : X → UnitAddCircle}
    (hP : Statements.IsPolynomial Γ μ k P) (a : UnitAddCircle)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (c : Fin n → ℂ) (R : Fin n → X → UnitAddCircle),
      (∀ i, Statements.IsPolynomial Γ μ k (R i)) ∧
        eLpNorm (fun x => (P ⁻¹' {a}).indicator (fun _ => (1 : ℂ)) x -
          ∑ i, c i * (AddCircle.toCircle (R i x) : ℂ)) 2 μ < ENNReal.ofReal ε := by
  let I := ContinuousMap.id UnitAddCircle
  let L := AddSubgroup.zmultiples I
  have hsep : ∀ x y, x ≠ y → ∃ Q ∈ L, Q x ≠ Q y :=
    fun x y h => ⟨I, AddSubgroup.mem_zmultiples _, h⟩
  let f := ({a} : Set UnitAddCircle).indicator fun _ => (1 : ℂ)
  have hf : Measurable f := measurable_const.indicator (measurableSet_singleton a)
  have hf1 : ∀ x, ‖f x‖ ≤ 1 := fun x => norm_indicator_one_le _ _
  have : IsProbabilityMeasure (μ.map P) :=
    (Measure.isProbabilityMeasure_map_iff hP.1.aemeasurable).2 inferInstance
  obtain ⟨n, c, Q, hQ, hlt⟩ := exists_eLpNorm_sub_sum_lt L (μ.map P) hsep
    (memLp_two_of_bound hf hf1) hε
  refine ⟨n, c, fun i => Q i ∘ P, fun i => ?_, ?_⟩
  · obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 (hQ i)
    dsimp only
    rw [← hm]
    refine ⟨(m • I).continuous.measurable.comp hP.1, fun γ => ?_⟩
    filter_upwards [hP.2 γ] with x hx
    simp only [Function.comp_apply, ContinuousMap.smul_apply, I, ContinuousMap.id_apply,
      smul_comm _ m, ← Finset.smul_sum, hx, smul_zero]
  · have hmeas : Measurable fun x => f x - ∑ i, c i * (AddCircle.toCircle (Q i x) : ℂ) :=
      hf.sub (measurable_sum_mul_toCircle c fun i => (Q i).continuous.measurable)
    rw [eLpNorm_map_measure hmeas.aestronglyMeasurable hP.1.aemeasurable] at hlt
    convert hlt using 2
    funext x
    by_cases h : P x = a <;> simp [f, h]

variable [Countable Γ] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]

omit [IsProbabilityMeasure μ] in
theorem generateFrom_of_separating_pair (hc : ∀ γ : Γ, Continuous fun x : Z => γ +ᵥ x)
    (H : AddSubgroup Γ) {P Q : Z → UnitAddCircle}
    (hp : IsOrbitPolynomial Γ k P) (hq : IsOrbitPolynomial Γ k Q)
    (hsep : ∀ γ ∈ H, ∀ z, P (γ +ᵥ z) = P z → Q (γ +ᵥ z) = Q z → γ +ᵥ z = z)
    (hπ : Measurable π) (he : ∀ γ : Γ, ∀ᵐ x ∂μ, π (γ +ᵥ x) = γ +ᵥ π x)
    (B : Set Z) (hB : MeasurableSet B) :
    MeasurableSet[generateFrom (invariantSets H μ ∪ {s | ∃ R, Statements.IsPolynomial Γ μ k R ∧
      ∃ a : UnitAddCircle, s = R ⁻¹' {a}})] (π ⁻¹' B) := by
  classical
  let G := generateFrom (invariantSets H μ ∪ {s | ∃ R, Statements.IsPolynomial Γ μ k R ∧
    ∃ a : UnitAddCircle, s = R ⁻¹' {a}})
  let : MeasurableSpace X := mX
  let F : LocallyConstant Z (UnitAddCircle × UnitAddCircle) :=
    ⟨fun z => (P z, Q z), hp.1.prodMk hq.1⟩
  let A := fun u : UnitAddCircle × UnitAddCircle => (P ⁻¹' {u.1}) ∩ (Q ⁻¹' {u.2})
  have hA (u) : MeasurableSet (A u) :=
    (hp.1.continuous.measurable (measurableSet_singleton _)).inter
      (hq.1.continuous.measurable (measurableSet_singleton _))
  have hg (u) : MeasurableSet[G] (π ⁻¹' A u) :=
    (show MeasurableSet[G] ((P ∘ π) ⁻¹' {u.1}) from measurableSet_generateFrom
      (Or.inr ⟨_, hp.comp_isPolynomial hπ he, _, rfl⟩)).inter
    (show MeasurableSet[G] ((Q ∘ π) ⁻¹' {u.2}) from measurableSet_generateFrom
      (Or.inr ⟨_, hq.comp_isPolynomial hπ he, _, rfl⟩))
  have hsat (u) : MeasurableSet[G] (π ⁻¹' orbitSaturation H (B ∩ A u)) := by
    refine measurableSet_generateFrom (Or.inl ⟨?_, ?_⟩)
    · apply hπ
      simp only [orbitSaturation, Set.ofPred_exists]
      exact MeasurableSet.iUnion fun γ => (hc γ.val).measurable (hB.inter (hA u))
    · intro γ hγ
      filter_upwards [he γ] with x hx
      simp only [Set.mem_preimage, hx]
      exact Set.ext_iff.1 (orbitSaturation_vadd H (B ∩ A u) γ hγ) (π x)
  have e : B = ⋃ u ∈ Set.range F, A u ∩ orbitSaturation H (B ∩ A u) := by
    ext z
    rw [Set.mem_iUnion₂]
    constructor
    · intro hz
      have ha : z ∈ A (F z) := ⟨rfl, rfl⟩
      exact ⟨F z, Set.mem_range_self _, ha, 0, by simpa using And.intro hz ha⟩
    · rintro ⟨u, -, ⟨h₁, h₂⟩, γ, hγ, h₃, h₄⟩
      exact hsep γ γ.property z ((show P (γ.val +ᵥ z) = u.1 from h₃).trans
        (Eq.symm h₁)) ((show Q (γ.val +ᵥ z) = u.2 from h₄).trans (Eq.symm h₂)) ▸ hγ
  rw [e, Set.preimage_iUnion₂]
  exact MeasurableSet.biUnion F.range_finite.countable fun u _ => (hg u).inter (hsat u)

end B0182
