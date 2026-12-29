module

public import B0182.HostKra.CubeInvariance
public import B0182.Range.DegreeOne

@[expose] public section

namespace B0182

open MeasureTheory Filter Topology Set
open scoped ComplexConjugate

variable {Γ X : Type*} [AddCommGroup Γ] [Countable Γ] [mX : MeasurableSpace X] [AddAction Γ X]
  [MeasurableConstVAdd Γ X] {μ : Measure X} [VAddInvariantMeasure Γ X μ]

omit [VAddInvariantMeasure Γ X μ] in
theorem exists_measurable_invariantSigma_ae_eq {W : X → ℂ} (hW : Measurable W)
    (hinv : ∀ γ : Γ, (fun x => W (γ +ᵥ x)) =ᵐ[μ] W) :
    ∃ W' : X → ℂ, Measurable[invariantSigma Γ mX] W' ∧ W' =ᵐ[μ] W := by
  classical
  set Z : Set X := ⋂ γ : Γ, {x | W (γ +ᵥ x) = W x} with hZ
  have hZm : MeasurableSet Z :=
    MeasurableSet.iInter fun γ => measurableSet_eq_fun (hW.comp (measurable_const_vadd γ)) hW
  have mem_Z : ∀ x, x ∈ Z ↔ ∀ γ : Γ, W (γ +ᵥ x) = W x := fun x => by simp [hZ]
  have hZinv : ∀ (γ' : Γ) x, γ' +ᵥ x ∈ Z ↔ x ∈ Z := by
    intro γ' x
    rw [mem_Z, mem_Z]
    constructor
    · intro h γ
      have h1 := h (γ - γ')
      have h2 := h (-γ')
      rw [vadd_vadd, sub_add_cancel] at h1
      rw [vadd_vadd, neg_add_cancel, zero_vadd] at h2
      rw [h1, ← h2]
    · intro h γ
      rw [vadd_vadd, h, h]
  set W' : X → ℂ := fun x => if x ∈ Z then W x else 0 with hW'
  have hW'meas : Measurable W' := Measurable.ite hZm hW measurable_const
  have hW'inv : ∀ (γ : Γ) x, W' (γ +ᵥ x) = W' x := by
    intro γ x
    by_cases hx : x ∈ Z
    · simp only [hW', hx, (hZinv γ x).2 hx, ite_true]
      exact (mem_Z x).1 hx γ
    · simp only [hW', hx, mt (hZinv γ x).1 hx, ite_false]
  refine ⟨W', fun ⦃B⦄ hB => ⟨hW'meas hB, fun γ => ?_⟩, ?_⟩
  · ext x
    simp only [mem_preimage, hW'inv]
  · have hnull : μ Zᶜ = 0 := by
      rw [hZ, compl_iInter]
      refine measure_iUnion_null fun γ => ?_
      have := hinv γ
      rw [Filter.EventuallyEq, ae_iff] at this
      rw [Set.compl_ofPred]
      exact this
    filter_upwards [compl_mem_ae_iff.2 hnull] with x hx
    have hx' : x ∈ Z := by simpa using hx
    simp only [hW', hx', ite_true]

omit [Countable Γ] in
theorem setIntegral_orbitAverage_of_invariant [IsFiniteMeasure μ] (H : AddSubgroup Γ)
    [Fintype H] {s : Set X} (hs : MeasurableSet[invariantSigma Γ mX] s) {G : X → ℂ}
    (hG : Measurable G) {C : ℝ} (hGC : ∀ x, ‖G x‖ ≤ C) :
    ∫ x in s, orbitAverage H G x ∂μ = ∫ x in s, G x ∂μ := by
  unfold orbitAverage
  rw [integral_expect Finset.univ (fun (h : H) x => G ((h : Γ) +ᵥ x)) fun h _ =>
    integrable_of_bound (hG.comp (measurable_const_vadd _)) fun x => hGC _]
  simp_rw [setIntegral_vadd_of_invariant hs]
  exact Finset.expect_const Finset.univ_nonempty _

theorem tendsto_integral_mul_orbitAverage [IsFiniteMeasure μ] (E : ℕ → AddSubgroup Γ)
    [∀ n, Fintype (E n)] (hE : Monotone E) (hcover : ∀ γ : Γ, ∃ n, γ ∈ E n) {F G : X → ℂ}
    (hF : Measurable F) (hG : Measurable G) {C : ℝ} (hFC : ∀ x, ‖F x‖ ≤ C)
    (hGC : ∀ x, ‖G x‖ ≤ C) :
    Tendsto (fun n => ∫ x, F x * orbitAverage (E n) G x ∂μ) atTop
      (𝓝 (∫ x, F x * (μ[G | invariantSigma Γ mX]) x ∂μ)) := by
  have hL : ∀ n, MemLp (isotypicProjection (E n) 1 G) 2 μ := fun n =>
    memLp_two_of_bound (measurable_isotypicProjection (E n) 1 hG)
      (norm_isotypicProjection_le (E n) 1 hGC)
  obtain ⟨W, hW, heig⟩ := exists_tendsto_isotypicProjection (μ := μ) E hE (fun _ => 1)
    (fun _ _ _ _ => rfl) hG hGC hL
  have hinv : ∀ γ : Γ, (fun x => W (γ +ᵥ x)) =ᵐ[μ] W := by
    intro γ
    obtain ⟨N, hN⟩ := hcover γ
    filter_upwards [heig N ⟨γ, hN⟩] with x hx
    simpa using hx
  obtain ⟨W', hW'm, hW'eq⟩ :=
    exists_measurable_invariantSigma_ae_eq (Lp.stronglyMeasurable W).measurable hinv
  have hWint : Integrable W' μ :=
    ((Lp.memLp W).integrable one_le_two).congr hW'eq.symm
  have hiG : Integrable G μ := integrable_of_bound hG hGC
  have hcond : W' =ᵐ[μ] μ[G | invariantSigma Γ mX] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq (invariantSigma_le Γ mX) hiG
      (fun s _ _ => hWint.integrableOn) (fun s hs _ => ?_)
      (hW'm.stronglyMeasurable.aestronglyMeasurable)
    have h1 : MemLp (s.indicator fun _ => (1 : ℂ)) 2 μ :=
      memLp_two_of_bound (measurable_const.indicator hs.1) (C := 1) fun x => by
        by_cases hx : x ∈ s <;> simp [hx]
    have hlim : Tendsto (fun n => inner ℂ (h1.toLp _)
        ((hL n).toLp (isotypicProjection (E n) 1 G))) atTop (𝓝 (inner ℂ (h1.toLp _) W)) :=
      tendsto_const_nhds.inner hW
    have hconst : ∀ n, inner ℂ (h1.toLp _) ((hL n).toLp (isotypicProjection (E n) 1 G)) =
        ∫ x in s, G x ∂μ := by
      intro n
      rw [inner_toLp_toLp, isotypicProjection_one, ← setIntegral_orbitAverage_of_invariant
        (E n) hs hG hGC, ← integral_indicator hs.1]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      by_cases hx : x ∈ s <;> simp [hx]
    simp_rw [hconst] at hlim
    have hWs : inner ℂ (h1.toLp _) W = ∫ x in s, W' x ∂μ := by
      rw [inner_toLp_left, ← integral_indicator hs.1]
      refine integral_congr_ae ?_
      filter_upwards [hW'eq] with x hx
      by_cases hxs : x ∈ s <;> simp [hxs, hx]
    rw [← hWs]
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  have hcF : MemLp (fun x => conj (F x)) 2 μ :=
    memLp_two_of_bound (Complex.continuous_conj.measurable.comp hF) (C := C) fun x => by
      rw [Complex.norm_conj]
      exact hFC x
  have hlim : Tendsto (fun n => inner ℂ (hcF.toLp _)
      ((hL n).toLp (isotypicProjection (E n) 1 G))) atTop (𝓝 (inner ℂ (hcF.toLp _) W)) :=
    tendsto_const_nhds.inner hW
  have hn : ∀ n, inner ℂ (hcF.toLp _) ((hL n).toLp (isotypicProjection (E n) 1 G)) =
      ∫ x, F x * orbitAverage (E n) G x ∂μ := by
    intro n
    rw [inner_toLp_toLp, isotypicProjection_one]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [Complex.conj_conj]
    exact mul_comm _ _
  have hW2 : inner ℂ (hcF.toLp _) W = ∫ x, F x * (μ[G | invariantSigma Γ mX]) x ∂μ := by
    rw [inner_toLp_left]
    refine integral_congr_ae ?_
    filter_upwards [hW'eq, hcond] with x hx hy
    simp only [Complex.conj_conj]
    rw [← hx, hy, mul_comm]
  simp_rw [hn, hW2] at hlim
  exact hlim

end B0182
