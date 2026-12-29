module

public import B0185.Covering.Rectangles
public import B0185.Rigidity.Equality

@[expose] public section

noncomputable section

namespace B0185

open B0184

open Finset Real Classical Filter Topology

open MeasureTheory
open scoped ENNReal

variable {A B : Type} [Fintype A] [Fintype B] {P : Table A B}

theorem approximation_of_cover {U V : Type} [MeasurableSpace U] [MeasurableSpace V]
    (hP : IsLaw P) (h : IndependentCoveringOn P U V) : LabelApproximation P := by
  obtain ⟨ν, q, r, hi, hm, hind, hmeas, hp, hl, hr⟩ := h
  let μ := ∑ z, ν z
  have hμ : IsProbabilityMeasure μ := hi
  have hν : ∀ z, IsFiniteMeasure (ν z) := fun z => ⟨by rw [hm z]; exact ENNReal.ofReal_lt_top⟩
  intro ε he
  let τ := ε / 2
  have ht : 0 < τ := by unfold τ; positivity
  let f := fun u => bin τ (q u)
  let g := fun v => bin τ (r v)
  let F : U × V → Bins A B τ := fun x => f x.1
  let G : U × V → Bins A B τ := fun x => g x.2
  have hf : Measurable f := measurable_bin _ fun z => (hmeas z).1
  have hg : Measurable g := measurable_bin _ fun z => (hmeas z).2
  have hF : ∀ i, MeasurableSet (F ⁻¹' {i}) :=
    fun i => measurable_fst (hf (measurableSet_singleton i))
  have hG : ∀ j, MeasurableSet (G ⁻¹' {j}) :=
    fun j => measurable_snd (hg (measurableSet_singleton j))
  let α := fun i => μ.real (F ⁻¹' {i})
  let β := fun j => μ.real (G ⁻¹' {j})
  have hα : IsLaw α := fiber_law μ hF
  have hβ : IsLaw β := fiber_law μ hG
  have heq : ∀ i j, μ.real (F ⁻¹' {i} ∩ G ⁻¹' {j}) = α i * β j := by
    intro i j
    have e := hind _ (hf (measurableSet_singleton i)) _ (hg (measurableSet_singleton j))
    exact (congrArg ENNReal.toReal e).trans ENNReal.toReal_mul
  obtain ⟨K, hK, hrow, hcol⟩ := rectangle_kernel hP ν hF hG heq
  let m : LabelModel A B := ⟨_, _, α, β, K, hα, hβ, hK⟩
  refine ⟨m, ?_, ?_, ?_⟩
  · intro z
    have hs : m.source z = P z := by
      change ∑ i, α i * rowTable β K i z = P z
      simp only [hrow]
      have hsum := fiber_sum (ν z) hF Set.univ
      simpa [measureReal_def, hm z, ENNReal.toReal_ofReal (hP.1 z)] using hsum
    simpa [hs] using he.le
  · have hh := partition_distance (μ := μ) (q := fun x => q x.1)
      (fun z => (hmeas z).1.comp measurable_fst) (hp.mono fun _ hx => hx.1) ht hα
      (fun i => F ⁻¹' {i}) hF (fun _ _ hx _ hy => Eq.trans hx (Eq.symm hy))
      (fun _ => rfl) m.rowLaw (fun i z =>
        (hrow i z).trans (hl z _ (hf (measurableSet_singleton i))))
    exact hh.trans (by unfold τ; linarith)
  · have hh := partition_distance (μ := μ) (q := fun x => r x.2)
      (fun z => (hmeas z).2.comp measurable_snd) (hp.mono fun _ hx => hx.2) ht hβ
      (fun j => G ⁻¹' {j}) hG (fun _ _ hx _ hy => Eq.trans hx (Eq.symm hy))
      (fun _ => rfl) m.colLaw (fun j z =>
        (hcol j z).trans (hr z _ (hg (measurableSet_singleton j))))
    exact hh.trans (by unfold τ; linarith)

theorem T_zero_of_cover {U V : Type} [MeasurableSpace U] [MeasurableSpace V]
    (hP : IsLaw P) (h : IndependentCoveringOn P U V) : T P = 0 :=
  T_zero_of_linearTests hP (linearTests_of_approximation (approximation_of_cover hP h))

theorem T_zero_of_compact_cover (hP : IsLaw P) (h : CompactIndependentCovering P) : T P = 0 := by
  obtain ⟨U, V, _, _, _, _, _, _, _, _, hc⟩ := h
  exact T_zero_of_cover hP hc

theorem zero_cost : B0185.Statements.ZeroCost := by
  intro A B _ _ P hP
  refine ⟨⟨compact_cover_of_zero hP, T_zero_of_compact_cover hP⟩,
    ⟨linearTests_of_zero hP, T_zero_of_linearTests hP⟩,
    ⟨fun h => arrayTests_of_linearTests hP (linearTests_of_zero hP h), T_zero_of_arrayTests hP⟩,
    ⟨sharpArrayTests_of_zero hP, T_zero_of_sharpArrayTests hP⟩,
    ⟨fun h => independent_of_arrays hP (arrayTests_of_linearTests hP (linearTests_of_zero hP h)),
      T_zero_of_independent⟩,
    fun _ hk _ _ h => array_extension hP hk h, ?_⟩
  intro τ ht
  obtain ⟨r, hr, hs, hu⟩ := finite_cap hP ht (by norm_num : (2 : ℝ) < 3)
  exact ⟨r, hr, hs, by linarith [entropyModulus_nonneg (cellCount P) ht.le]⟩

theorem equality_characterization : B0185.Statements.EqualityCharacterization :=
  equality_characterization_of zero_cost

end B0185
