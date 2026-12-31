module

public import B0195.Bernoulli.Entropy
public import B0195.Bernoulli.Ergodic

public section

namespace B0195

open Finset B0135 MeasureTheory Filter MulAction ProbabilityTheory

theorem exists_witness_index {G : Type} [Group G] {H : Subgroup G} {c : ℕ → Subgroup G}
    (hc : IsResidualChain c) [Infinite H] (hexp : UniformExpansion H c)
    (hnot : ¬ CoinductionCondition H c) :
    ∃ k, 2 ≤ Nat.card (H ⧸ (c k).subgroupOf H) ∧
      ∀ (Z : Type) [MeasurableSpace Z] [MulAction H Z] (μ : Measure Z) [IsProbabilityMeasure μ]
        (p : Z → H ⧸ (c k).subgroupOf H),
        (∀ h : H, Measurable (h • · : Z → Z)) → (∀ h : H, μ.map (h • ·) = μ) →
        (∀ x, MeasurableSet (p ⁻¹' {x})) → (∀ (h : H) (z : Z), p (h • z) = h • p z) →
        (∀ x, μ (p ⁻¹' {x}) = ((Nat.card (H ⧸ (c k).subgroupOf H) : ENNReal))⁻¹) →
        partitionEntropy (Γ := G) (fun j => G ⧸ c j) (coinducedSpaceMeasure H μ) = ⊥ := by
  classical
  obtain ⟨hA, -⟩ := coinduced_entropy_obstruction G H c hc hexp
  have hB := coinduced_eq_bot_of_quotient hc hexp
  obtain ⟨k₁, hk₁⟩ := eventually_atTop.1 (eventually_lt_card_quotient (H := H) hc 1)
  by_cases hcl : ⨅ j, (H ⊔ c j) = H
  · have hidx : H.index ≠ 0 := fun h => hnot (Or.inr ⟨h, hcl⟩)
    have hne : H ≠ ⊤ := fun h => hnot (Or.inl h)
    obtain ⟨J, hJ⟩ := exists_le_of_closed_finiteIndex hc hcl hidx
    obtain ⟨k₂, hk₂⟩ := eventually_atTop.1 (eventually_lt_card_quotient (H := H) hc H.index)
    have h1 : H.index ≠ 1 := fun h => hne (Subgroup.index_eq_one.1 h)
    have h2 : H.index - 1 ≠ 0 := by omega
    set k₀ := max J k₂
    have hk₀ := fun k (hk : k ≥ k₀) => hB hne k ((hc.2.2.1 (le_of_max_le_left hk)).trans hJ)
      ((hk₂ k (le_of_max_le_right hk)).trans_le (Nat.le_self_pow h2 _))
    exact ⟨max k₀ k₁, hk₁ _ (le_max_right _ _), fun Z _ _ μ _ p hact hμ hp heq hunif =>
      hk₀ (max k₀ k₁) (le_max_left _ _) Z μ p hact hμ hp heq hunif⟩
  · refine ⟨k₁, hk₁ _ le_rfl, fun Z _ _ μ _ p hact hμ hp heq hunif => ?_⟩
    have := hc.1 k₁
    have := hc.2.1 k₁
    have := (hc.1 k₁).subgroupOf H
    have := finite_quotient_subgroupOf H (c k₁)
    let _ : Fintype (H ⧸ (c k₁).subgroupOf H) := Fintype.ofFinite _
    refine hA hcl Z μ _ p hact hμ hp heq ⟨k₁, fun h hh x => quotient_smul_eq_self hh x⟩
      fun x => ?_
    rw [hunif x]
    intro h1
    have h2 : (2 : ENNReal) ≤ Nat.card (H ⧸ (c k₁).subgroupOf H) := by
      exact_mod_cast hk₁ k₁ le_rfl
    have h3 : ((Nat.card (H ⧸ (c k₁).subgroupOf H) : ENNReal)) = 1 := by
      rw [← inv_inj, h1, inv_one]
    rw [h3] at h2
    norm_num at h2

theorem infinite_subgroupOf {G : Type} [Group G] {H : Subgroup G} [Infinite H] (N : Subgroup G)
    [N.FiniteIndex] : Infinite (N.subgroupOf H) := by
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  have h1 := Subgroup.card_mul_index (N.subgroupOf H)
  have h2 : Nat.card H ≠ 0 := by
    rw [← h1]
    exact mul_ne_zero Nat.card_pos.ne' Subgroup.FiniteIndex.index_ne_zero
  have := Nat.finite_of_card_ne_zero h2
  exact not_finite H

theorem coinduction_entropy_witnesses : CoinductionEntropyWitnesses := by
  intro G _ _ H c hc hinf hexp hnot
  classical
  obtain ⟨k, hk2, hbot⟩ := exists_witness_index hc hexp hnot
  have := hc.1 k
  have := hc.2.1 k
  have := (hc.1 k).subgroupOf H
  have := finite_quotient_subgroupOf H (c k)
  let _ : Fintype (H ⧸ (c k).subgroupOf H) := Fintype.ofFinite _
  let mL : MeasurableSpace (H ⧸ (c k).subgroupOf H) := ⊤
  have hsing : MeasurableSingletonClass (H ⧸ (c k).subgroupOf H) :=
    ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  have hnt : Nontrivial (H ⧸ (c k).subgroupOf H) := by
    rw [← Fintype.one_lt_card_iff_nontrivial, ← Nat.card_eq_fintype_card]
    exact hk2
  have htriv : ∀ h ∈ (c k).subgroupOf H, ∀ ℓ : H ⧸ (c k).subgroupOf H, h • ℓ = ℓ :=
    fun h hh x => quotient_smul_eq_self hh x
  have hinvU : ∀ h : H, (uniformOn (Set.univ : Set (H ⧸ (c k).subgroupOf H))).map (h • ·) =
      uniformOn Set.univ := fun h => uniformOn_map_bijective (MulAction.bijective h)
  have hH' := infinite_subgroupOf (H := H) (c k)
  refine ⟨H ⧸ (c k).subgroupOf H, inferInstance, hnt, mL, hsing, inferInstance, inferInstance,
    ⟨k, htriv⟩, ?_, ?_, fun B _ _ _ _ => ?_⟩
  · exact (partitionEntropy_finite_action G H c hc hinf _ (uniformOn Set.univ)
      hinvU).2 inferInstance ⟨k, htriv⟩
  · refine hbot _ (uniformOn Set.univ) id (fun _ => Measurable.of_discrete) hinvU
      (fun _ => MeasurableSet.of_discrete) (fun _ _ => rfl) fun x => ?_
    rw [Set.preimage_id, uniformOn_singleton_univ, Nat.card_eq_fintype_card]
  · refine ⟨isEssentiallyFree_bernoulliProduct,
      ergodicSMul_bernoulliProduct ((c k).subgroupOf H) htriv,
      partitionEntropy_bernoulliProduct hc htriv, ?_⟩
    refine hbot (BernoulliProduct H (H ⧸ (c k).subgroupOf H) B)
      (bernoulliProductMeasure H (H ⧸ (c k).subgroupOf H) B)
      (fun z => (z : (H ⧸ (c k).subgroupOf H) × (H → B)).1)
      measurable_bernoulliProduct_smul bernoulliProductMeasure_map_smul (fun x => ?_)
      (fun _ _ => rfl) (fun x => ?_)
    · exact measurable_fst (measurableSet_singleton x)
    · show ((uniformOn (Set.univ : Set (H ⧸ (c k).subgroupOf H))).prod
        (Measure.infinitePi fun _ : H => uniformOn (Set.univ : Set B)))
          ((Prod.fst : (H ⧸ (c k).subgroupOf H) × (H → B) → H ⧸ (c k).subgroupOf H) ⁻¹' {x}) =
            _
      rw [← Set.prod_univ, Measure.prod_prod, measure_univ, mul_one, uniformOn_singleton_univ,
        Nat.card_eq_fintype_card]

end B0195
