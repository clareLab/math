module

public import B0182.HostKra.Order

@[expose] public section

namespace B0182

open Finset MeasureTheory
open scoped BigOperators ComplexConjugate

section Factor

variable {Γ X Y : Type*} [AddCommGroup Γ] [MeasurableSpace X] [MeasurableSpace Y]
  [AddAction Γ X] [AddAction Γ Y] {μ : Measure X} {ν : Measure Y}

omit [MeasurableSpace X] [MeasurableSpace Y] in
theorem cubeProduct_comp {π : Y → X} (hequiv : ∀ (γ : Γ) y, π (γ +ᵥ y) = γ +ᵥ π y) {s : ℕ}
    (f : X → ℂ) (h : Fin s → Γ) (y : Y) : cubeProduct (f ∘ π) h y = cubeProduct f h (π y) := by
  simp only [cubeProduct, Function.comp, hequiv]

theorem cubeAverage_comp [MeasurableConstVAdd Γ X] {π : Y → X} (hπ : Measurable π)
    (hmap : Measure.map π ν = μ) (hequiv : ∀ (γ : Γ) y, π (γ +ᵥ y) = γ +ᵥ π y)
    (H : AddSubgroup Γ) [Fintype H] (s : ℕ) {f : X → ℂ} (hf : Measurable f) :
    Statements.cubeAverage ν H s (f ∘ π) = Statements.cubeAverage μ H s f := by
  change (𝔼 h : Fin s → H, ∫ y, cubeProduct (f ∘ π) (fun i => (h i : Γ)) y ∂ν).re =
    (𝔼 h : Fin s → H, ∫ x, cubeProduct f (fun i => (h i : Γ)) x ∂μ).re
  congr 1
  refine Finset.expect_congr rfl fun h _ => ?_
  simp only [cubeProduct_comp hequiv]
  rw [← hmap, integral_map hπ.aemeasurable (measurable_cubeProduct hf _).aestronglyMeasurable]

theorem isOfOrderAtMost_of_factor [MeasurableConstVAdd Γ X] [VAddInvariantMeasure Γ X μ]
    {π : Y → X} (hπ : Measurable π) (hmap : Measure.map π ν = μ)
    (hequiv : ∀ (γ : Γ) y, π (γ +ᵥ y) = γ +ᵥ π y) {k : ℕ}
    (hY : Statements.IsOfOrderAtMost Γ ν k) : Statements.IsOfOrderAtMost Γ μ k := by
  intro f hf h0
  obtain ⟨g, C, hg, hC, hfg⟩ := exists_measurable_bound_ae_eq hf
  rw [ghkPow_congr_ae (k + 1) hfg] at h0
  have hgπ : Statements.ghkPow (Γ := Γ) ν (k + 1) (g ∘ π) = 0 := by
    rw [← h0]
    unfold Statements.ghkPow
    refine iInf_congr fun H => ?_
    exact @cubeAverage_comp Γ X Y _ _ _ _ _ μ ν _ π hπ hmap hequiv H.1
      (@Fintype.ofFinite _ H.2) (k + 1) g hg
  have hmem : MemLp (g ∘ π) ⊤ ν :=
    memLp_top_of_bound (hg.comp hπ).aestronglyMeasurable C (ae_of_all _ fun y => hC (π y))
  have h1 := hY (g ∘ π) hmem hgπ
  have h2 : g =ᵐ[μ] 0 := by
    rw [← hmap]
    exact (ae_map_iff hπ.aemeasurable (measurableSet_eq_fun hg measurable_zero)).2 h1
  exact hfg.trans h2

theorem isErgodicAction_of_factor {π : Y → X} (hπ : Measurable π) (hmap : Measure.map π ν = μ)
    (hequiv : ∀ (γ : Γ) y, π (γ +ᵥ y) = γ +ᵥ π y) (hY : Statements.IsErgodicAction Γ ν) :
    Statements.IsErgodicAction Γ μ := by
  intro s hs hinv
  have hmp : MeasurePreserving π ν μ := ⟨hπ, hmap⟩
  have hinv' : ∀ γ : Γ, (γ +ᵥ ·) ⁻¹' (π ⁻¹' s) =ᵐ[ν] π ⁻¹' s := by
    intro γ
    have e : (γ +ᵥ ·) ⁻¹' (π ⁻¹' s) = π ⁻¹' ((γ +ᵥ ·) ⁻¹' s) := by
      ext y
      simp [hequiv]
    rw [e]
    exact hmp.quasiMeasurePreserving.preimage_ae_eq (hinv γ)
  rcases hY (π ⁻¹' s) (hπ hs) hinv' with h | h
  · left
    rw [← hmp.measure_preimage hs.nullMeasurableSet]
    exact h
  · right
    rw [← hmp.measure_preimage hs.compl.nullMeasurableSet]
    exact h

end Factor

section Pullback

variable {Γ Γ' X : Type*} [AddCommGroup Γ] [AddCommGroup Γ'] [MeasurableSpace X]
  [AddAction Γ' X] (ψ : Γ →+ Γ')

theorem isPolynomial_compHom_iff (hψ : Function.Surjective ψ) (μ : Measure X) (k : ℕ)
    (P : X → UnitAddCircle) :
    @Statements.IsPolynomial X _ Γ _ (AddAction.compHom X ψ) μ k P ↔
      Statements.IsPolynomial Γ' μ k P := by
  let _ : AddAction Γ X := AddAction.compHom X ψ
  unfold Statements.IsPolynomial
  refine and_congr Iff.rfl ⟨fun h γ => ?_, fun h γ => ?_⟩
  · choose δ hδ using fun i => hψ (γ i)
    have h' : ∀ᵐ x ∂μ, ∑ S : Finset (Fin (k + 1)),
        ((-1 : ℤ) ^ (k + 1 - S.card)) • P (ψ (∑ i ∈ S, δ i) +ᵥ x) = 0 := h δ
    simp only [map_sum, hδ] at h'
    exact h'
  · have h' := h fun i => ψ (γ i)
    show ∀ᵐ x ∂μ, ∑ S : Finset (Fin (k + 1)),
      ((-1 : ℤ) ^ (k + 1 - S.card)) • P (ψ (∑ i ∈ S, γ i) +ᵥ x) = 0
    simp only [map_sum]
    exact h'

theorem isAbramov_compHom_iff (hψ : Function.Surjective ψ) (μ : Measure X) (k : ℕ) :
    @Statements.IsAbramov X _ Γ _ (AddAction.compHom X ψ) μ k ↔
      Statements.IsAbramov Γ' μ k := by
  unfold Statements.IsAbramov
  simp only [isPolynomial_compHom_iff ψ hψ]

theorem isErgodicAction_compHom_iff (hψ : Function.Surjective ψ) (μ : Measure X) :
    @Statements.IsErgodicAction X _ Γ _ (AddAction.compHom X ψ) μ ↔
      Statements.IsErgodicAction Γ' μ := by
  let _ : AddAction Γ X := AddAction.compHom X ψ
  unfold Statements.IsErgodicAction
  refine forall_congr' fun s => forall_congr' fun _ => imp_congr_left ⟨fun h γ' => ?_,
    fun h γ => h (ψ γ)⟩
  obtain ⟨γ, rfl⟩ := hψ γ'
  exact h γ

end Pullback

end B0182
