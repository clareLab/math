module

public import B0182.Range.CyclicImage

@[expose] public section

namespace B0182

open Finset MeasureTheory
open scoped ENNReal

attribute [local instance] shiftAction

variable {Γ X : Type} [AddCommGroup Γ] [Countable Γ] [MeasurableSpace X] [AddAction Γ X]
  {μ : Measure X} {k m : ℕ} [NeZero m]

theorem isAbramov_of_kernel (ht : ∀ a : Γ, m • a = 0)
    (hs : Statements.IsSystem Γ μ) (he : Statements.IsErgodicAction Γ μ)
    (ho : Statements.IsOfOrderAtMost Γ μ k) (K : AddSubgroup Γ)
    (hK : ∀ γ ∈ K, ∀ᵐ x ∂μ, γ +ᵥ x = x) (hQ : HasAbramovProperty (Γ ⧸ K) k) :
    Statements.IsAbramov Γ μ k := by
  let : AddAction (Γ ⧸ K) X := quotientAddAction K
  have hs' := isSystem_quotientAddAction K hK hs
  have := hs.measurableConstVAdd
  have := hs.vaddInvariantMeasure
  have := hs.isProbabilityMeasure
  have := hs'.measurableConstVAdd
  have := hs'.vaddInvariantMeasure
  obtain ⟨E, hfin, hE, hcover⟩ := exists_exhaustion_of_torsion ht
  let : ∀ n, Fintype (E n) := fun n => @Fintype.ofFinite _ (hfin n)
  refine isAbramov_of_quotientAddAction K hK
    (hQ X μ hs' (isErgodicAction_quotientAddAction K hK he) ?_)
  exact isOfOrderAtMost_of_surjective (QuotientAddGroup.mk' K) (ae_quotientVAdd_mk K hK)
    (QuotientAddGroup.mk'_surjective K) _ hE hcover ho

theorem exists_approx_of_quotient (ht : ∀ a : Γ, m • a = 0)
    (hs : Statements.IsSystem Γ μ) (he : Statements.IsErgodicAction Γ μ)
    (ho : Statements.IsOfOrderAtMost Γ μ k) (K : AddSubgroup Γ)
    (hQ : HasAbramovProperty (Γ ⧸ K) k) {A : Set X} (hA : A ∈ invariantSets K μ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (c : Fin n → ℂ) (P : Fin n → X → UnitAddCircle),
      (∀ i, Statements.IsPolynomial Γ μ k (P i)) ∧
        eLpNorm (fun x => A.indicator (fun _ => (1 : ℂ)) x -
          ∑ i, c i * (AddCircle.toCircle (P i x) : ℂ)) 2 μ < ENNReal.ofReal ε := by
  have := hs.isProbabilityMeasure
  have := hs.measurableConstVAdd
  have := hs.vaddInvariantMeasure
  have : MeasurableConstVAdd Γ (Γ → ℝ) := measurableConstVAdd_pi_shift ℝ
  let ι := AddMonoidHom.id Γ
  let π := orbitIndicator ι A
  have hπ := measurable_orbitIndicator ι hA.1
  have heq := orbitIndicator_vadd ι A
  have hk : ∀ δ ∈ K, ∀ᵐ x ∂μ, π (δ +ᵥ x) = π x :=
    fun δ hδ => orbitIndicator_ae_vadd ι (hA.2 δ hδ)
  have hc : ∀ γ : Γ, ∃ a : Γ, γ - ι a ∈ K := fun γ => ⟨γ, by simp [ι]⟩
  have hinv := vaddInvariantMeasure_map_of_equiv (μ := μ) ι hπ heq
  have hsys : Statements.IsSystem Γ (Measure.map π μ) :=
    ⟨inferInstance, (Measure.isProbabilityMeasure_map_iff hπ.aemeasurable).2 inferInstance,
      inferInstance, hinv⟩
  have hK : ∀ δ ∈ K, ∀ᵐ y ∂μ.map π, δ +ᵥ y = y := by
    intro δ hδ
    refine (ae_map_iff hπ.aemeasurable (measurableSet_eq_fun
      (measurable_const_vadd δ) measurable_id)).2 ?_
    filter_upwards [hk δ hδ] with x hx
    exact (heq δ x).symm.trans hx
  have h := isAbramov_of_kernel ht hsys (isErgodicAction_map ι K hπ heq hk hc he)
    (isOfOrderAtMost_map ι Function.injective_id hπ heq ho) K hK hQ
  have hg : Measurable ({z : Γ → ℝ | z 0 = 1}.indicator fun _ => (1 : ℂ)) :=
    measurable_const.indicator (measurable_pi_apply 0 (measurableSet_singleton 1))
  have hC : ∀ z, ‖({z : Γ → ℝ | z 0 = 1}.indicator (fun _ => (1 : ℂ))) z‖ ≤ 1 := by
    intro z
    classical
    simp only [Set.indicator_apply]
    split_ifs <;> simp
  obtain ⟨n, c, P, hP, hlt⟩ := exists_approx_comp ι K hπ heq hk hc h hg hC hε
  refine ⟨n, c, P, hP, ?_⟩
  simpa only [indicator_orbitIndicator] using hlt

theorem hasAbramovProperty_of_cyclic_image {p : ℕ}
    (ht : ∀ a : Γ, m • a = 0) (hfin : ((p • ·) '' (Set.univ : Set Γ)).Finite)
    (hcyc : ∀ (G : Type) [AddCommGroup G] [Countable G], (∀ g : G, m • g = 0) →
      ∀ t : G, (∀ x, ∃ n : ℕ, p • (x - n • t) = 0) → HasAbramovProperty G k) :
    HasAbramovProperty Γ k := by
  classical
  intro Y _ _ ν hs he ho
  have := hs.standardBorelSpace
  have := hs.isProbabilityMeasure
  have := hs.measurableConstVAdd
  let H := (nsmulAddMonoidHom (α := Γ) p).range
  have hH : (H : Set Γ) = (p • ·) '' (Set.univ : Set Γ) := by
    rw [Set.image_univ]
    rfl
  have : Finite H := (hH.symm ▸ hfin : (H : Set Γ).Finite).to_subtype
  let : Fintype H := Fintype.ofFinite H
  let G := {s | ∃ χ : AddChar H ℂ, s ∈ invariantSets (characterKernel H χ) ν}
  refine isAbramov_of_forall_integral_mul_conj_eq_zero fun u hu C hC horth => ?_
  refine ae_eq_zero_of_generateFrom (P := {R | Statements.IsPolynomial Γ ν k R})
    (G := G) (fun R hR => hR.1) (isPolynomial_zero k)
    (fun Q hQ R hR => ?_) hu hC horth (fun A hA => ?_) (fun A hA ε hε => ?_)
    (fun A hA => ⟨A, generateFrom_characterKernel H ν A hA, Filter.EventuallyEqSet.rfl⟩)
  · show Statements.IsPolynomial Γ ν k (Q - R)
    rw [show Q - R = fun x => Q x + -R x from funext fun _ => sub_eq_add_neg _ _]
    exact isPolynomial_add hQ (isPolynomial_neg hR)
  · obtain ⟨χ, hχ⟩ := hA
    exact hχ.1
  · obtain ⟨χ, hχ⟩ := hA
    let K := characterKernel H χ
    obtain ⟨t, hgen⟩ := exists_nsmul_sub_quotient H (p := p) rfl χ
    refine exists_approx_of_quotient ht hs he ho K (hcyc (Γ ⧸ K) ?_ t hgen) hχ hε
    intro g
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective K g
    rw [← map_nsmul, ht, map_zero]

end B0182
