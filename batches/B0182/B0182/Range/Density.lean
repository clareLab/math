module

public import B0182.Range.AbramovOne

@[expose] public section

namespace B0182

open Finset MeasureTheory Filter Topology
open scoped BigOperators ComplexConjugate ENNReal

variable {Γ X : Type*} [AddCommGroup Γ] [MeasurableSpace X] [AddAction Γ X] {μ : Measure X}

theorem isPolynomial_comp_of_mem_addSubgroupClosure {k : ℕ} {π : X → ℕ → UnitAddCircle}
    (hπ : ∀ n, Statements.IsPolynomial Γ μ k fun x => π x n)
    {Q : C(ℕ → UnitAddCircle, UnitAddCircle)}
    (hQ : Q ∈ AddSubgroup.closure (Set.range fun n : ℕ =>
      (⟨fun y => y n, continuous_apply n⟩ : C(ℕ → UnitAddCircle, UnitAddCircle)))) :
    Statements.IsPolynomial Γ μ k fun x => Q (π x) := by
  induction hQ using AddSubgroup.closure_induction with
  | mem Q hQ =>
    obtain ⟨n, rfl⟩ := hQ
    exact hπ n
  | zero => exact isPolynomial_zero k
  | add Q R _ _ hQ hR => exact isPolynomial_add hQ hR
  | neg Q _ hQ => exact isPolynomial_neg hQ

theorem isAbramov_of_forall_integral_mul_conj_eq_zero [MeasurableSpace.CountablyGenerated X]
    [IsProbabilityMeasure μ] {k : ℕ}
    (hH : ∀ u : X → ℂ, Measurable u → ∀ C : ℝ, (∀ x, ‖u x‖ ≤ C) →
      (∀ P, Statements.IsPolynomial Γ μ k P →
        ∫ x, u x * conj (AddCircle.toCircle (P x) : ℂ) ∂μ = 0) → u =ᵐ[μ] 0) :
    Statements.IsAbramov Γ μ k := by
  classical
  let Phase := {P : X → UnitAddCircle // Statements.IsPolynomial Γ μ k P}
  have hmem : ∀ P : Phase, MemLp (fun x => (AddCircle.toCircle (P.1 x) : ℂ)) 2 μ := fun P =>
    memLp_two_of_bound (measurable_toCircle_comp P.2.1) (C := 1) fun x => by simp
  let T : Phase → Lp ℂ 2 μ := fun P => (hmem P).toLp _
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  have : SecondCountableTopology (Lp ℂ 2 μ) := Lp.SecondCountableTopology
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (Set.range T)
  have : Nonempty (Set.range T) := ⟨⟨T ⟨_, isPolynomial_zero k⟩, ⟨_, rfl⟩⟩⟩
  obtain ⟨s, hs⟩ := hDc.exists_eq_range hDd.nonempty
  choose Pseq hPseq using fun n => (s n).2
  have hdense : ∀ P : Phase, T P ∈ closure (Set.range fun n => T (Pseq n)) := by
    intro P
    have h1 : (⟨T P, ⟨P, rfl⟩⟩ : Set.range T) ∈ closure D := by
      rw [hDd.closure_eq]
      exact Set.mem_univ _
    have h2 := mem_closure_image continuous_subtype_val.continuousAt h1
    refine closure_mono ?_ h2
    rintro _ ⟨v, hv, rfl⟩
    rw [hs] at hv
    obtain ⟨n, rfl⟩ := hv
    exact ⟨n, hPseq n⟩
  let π : X → ℕ → UnitAddCircle := fun x n => (Pseq n).1 x
  have hπm : Measurable π := measurable_pi_iff.2 fun n => (Pseq n).2.1
  let w : ℕ → (ℕ → UnitAddCircle) → ℂ := fun n y => (AddCircle.toCircle (y n) : ℂ)
  have hw : ∀ n, Measurable (w n) := fun n => measurable_toCircle_comp (measurable_pi_apply n)
  have hw1 : ∀ n y, ‖w n y‖ ≤ 1 := fun n y => by simp [w]
  have hH' : ∀ u : X → ℂ, Measurable u → (∃ C, ∀ x, ‖u x‖ ≤ C) →
      (∀ n, ∫ x, u x * conj (w n (π x)) ∂μ = 0) → u =ᵐ[μ] 0 := by
    rintro u hu ⟨C, hC⟩ horth
    refine hH u hu C hC fun P hP => ?_
    have hU := memLp_two_of_bound (μ := μ) hu hC
    have hcl : IsClosed {v : Lp ℂ 2 μ | inner ℂ v (hU.toLp u) = 0} :=
      isClosed_eq (continuous_id.inner continuous_const) continuous_const
    have hsub : Set.range (fun n => T (Pseq n)) ⊆ {v : Lp ℂ 2 μ | inner ℂ v (hU.toLp u) = 0} := by
      rintro _ ⟨n, rfl⟩
      show inner ℂ (T (Pseq n)) (hU.toLp u) = 0
      rw [inner_toLp_toLp]
      exact horth n
    have h3 := closure_minimal hsub hcl (hdense ⟨P, hP⟩)
    rw [Set.mem_ofPred_eq, inner_toLp_toLp] at h3
    exact h3
  let L : AddSubgroup C(ℕ → UnitAddCircle, UnitAddCircle) := AddSubgroup.closure
    (Set.range fun n : ℕ => (⟨fun y => y n, continuous_apply n⟩ : C(ℕ → UnitAddCircle,
      UnitAddCircle)))
  have hsep : ∀ x y : ℕ → UnitAddCircle, x ≠ y → ∃ P ∈ L, P x ≠ P y := by
    intro x y hxy
    obtain ⟨n, hn⟩ := Function.ne_iff.1 hxy
    exact ⟨⟨fun y => y n, continuous_apply n⟩, AddSubgroup.subset_closure ⟨n, rfl⟩, hn⟩
  have : IsProbabilityMeasure (Measure.map π μ) :=
    (Measure.isProbabilityMeasure_map_iff hπm.aemeasurable).2 inferInstance
  intro f hf ε hε
  obtain ⟨g0, hg0, -⟩ := hf.exists_simpleFunc_eLpNorm_sub_lt (by norm_num)
    (ENNReal.ofReal_pos.2 (half_pos hε)).ne'
  obtain ⟨C, hC⟩ := g0.exists_forall_norm_le
  obtain ⟨g, hg, hgg⟩ := exists_measurable_comp_ae_eq (m := MeasurableSpace.comap π inferInstance)
    hπm hπm.comap_le (comap_measurable π) le_rfl w hw hw1 hH' g0.measurable hC
  have hgL : MemLp g 2 (Measure.map π μ) :=
    (memLp_map_measure_iff hg.aestronglyMeasurable hπm.aemeasurable).2
      ((memLp_two_of_bound g0.measurable hC).ae_eq hgg)
  obtain ⟨n, c, Q, hQ, hlt⟩ := exists_eLpNorm_sub_sum_lt L (Measure.map π μ) hsep hgL
    (half_pos hε)
  refine ⟨n, c, fun i x => Q i (π x), fun i =>
    isPolynomial_comp_of_mem_addSubgroupClosure (fun n => (Pseq n).2) (hQ i), ?_⟩
  have hsum : Measurable fun y : ℕ → UnitAddCircle =>
      g y - ∑ i, c i * (AddCircle.toCircle (Q i y) : ℂ) :=
    hg.sub (Finset.measurable_sum _ fun i _ =>
      measurable_const.mul (measurable_toCircle_comp (Q i).continuous.measurable))
  have e2 : eLpNorm (fun x => g0 x - ∑ i, c i * (AddCircle.toCircle (Q i (π x)) : ℂ)) 2 μ =
      eLpNorm (fun y => g y - ∑ i, c i * (AddCircle.toCircle (Q i y) : ℂ)) 2
        (Measure.map π μ) := by
    rw [eLpNorm_map_measure hsum.aestronglyMeasurable hπm.aemeasurable]
    refine eLpNorm_congr_ae ?_
    filter_upwards [hgg] with x hx
    simp only [Function.comp_apply, hx]
  have hsplit : (fun x => f x - ∑ i, c i * (AddCircle.toCircle (Q i (π x)) : ℂ)) =
      (f - ⇑g0) + fun x => g0 x - ∑ i, c i * (AddCircle.toCircle (Q i (π x)) : ℂ) := by
    funext x
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  rw [hsplit]
  calc eLpNorm ((f - ⇑g0) + fun x => g0 x - ∑ i, c i * (AddCircle.toCircle (Q i (π x)) : ℂ)) 2 μ
      ≤ eLpNorm (f - ⇑g0) 2 μ +
        eLpNorm (fun x => g0 x - ∑ i, c i * (AddCircle.toCircle (Q i (π x)) : ℂ)) 2 μ :=
        eLpNorm_add_le (by norm_num)
    _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := by
        rw [e2]
        exact ENNReal.add_lt_add hg0 hlt
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

end B0182
