module

public import B0195.Restricted.Upper

public section

namespace B0195

open Finset B0135 MeasureTheory Filter MulAction ProbabilityTheory
open scoped Pointwise

theorem uniformOn_map_bijective {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {f : Ω → Ω} (hf : Function.Bijective f) :
    (uniformOn (Set.univ : Set Ω)).map f = uniformOn Set.univ := by
  ext s hs
  rw [Measure.map_apply Measurable.of_discrete hs, uniformOn_univ, uniformOn_univ,
    Measure.count_apply MeasurableSet.of_discrete, Measure.count_apply hs,
    Set.encard_preimage_of_bijective hf]

theorem uniformOn_singleton_univ {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (x : Ω) :
    uniformOn (Set.univ : Set Ω) {x} = (Fintype.card Ω : ENNReal)⁻¹ := by
  rw [uniformOn_univ, Measure.count_singleton, one_div]

theorem finite_action_entropy_le_zero {G : Type} [Group G] {H : Subgroup G}
    {c : ℕ → Subgroup G} (hc : IsResidualChain c) [Infinite H] {L : Type} [Fintype L]
    [MeasurableSpace L] [MeasurableSingletonClass L] [MulAction H L] (ν : Measure L)
    [IsProbabilityMeasure ν] : partitionEntropy (Γ := H) (fun j => G ⧸ c j) ν ≤ 0 := by
  have : ∀ j, Finite (G ⧸ c j) := fun j => by
    have := hc.2.1 j
    infer_instance
  exact partitionEntropy_finite_le_zero (Γ := H) (fun j => G ⧸ c j) (injOn_eventually hc) ν

theorem partitionEntropy_finite_action :
    ∀ (G : Type) [Group G] (H : Subgroup G) (c : ℕ → Subgroup G), IsResidualChain c →
      Infinite H → ∀ (L : Type) [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L]
        [MulAction H L] (ν : Measure L) [IsProbabilityMeasure ν],
        (∀ h : H, ν.map (h • ·) = ν) →
        partitionEntropy (Γ := H) (fun j => G ⧸ c j) ν ≤ 0 ∧
        (MulAction.IsPretransitive H L → (∃ k, ∀ h ∈ (c k).subgroupOf H, ∀ ℓ : L, h • ℓ = ℓ) →
          partitionEntropy (Γ := H) (fun j => G ⧸ c j) ν = 0) := by
  intro G _ H c hc hinf L _ _ _ _ ν _ hν
  have hle := finite_action_entropy_le_zero (H := H) hc ν
  refine ⟨hle, fun htr hk => ?_⟩
  obtain ⟨k, hk⟩ := hk
  exact le_antisymm hle (partitionEntropy_nonneg_of_transitive hc ν hν hk)

theorem exists_finite_witness {G : Type} [Group G] {H : Subgroup G} {c : ℕ → Subgroup G}
    (hc : IsResidualChain c) [Infinite H] (hexp : UniformExpansion H c)
    (hnot : ¬ CoinductionCondition H c) :
    ∃ k, 2 ≤ Nat.card (H ⧸ (c k).subgroupOf H) ∧
      ∀ (_ : MeasurableSpace (H ⧸ (c k).subgroupOf H))
        [MeasurableSingletonClass (H ⧸ (c k).subgroupOf H)] [Fintype (H ⧸ (c k).subgroupOf H)],
        partitionEntropy (Γ := G) (fun j => G ⧸ c j) (coinducedSpaceMeasure H
          (uniformOn (Set.univ : Set (H ⧸ (c k).subgroupOf H)))) = ⊥ := by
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
    refine ⟨max k₀ k₁, hk₁ _ (le_max_right _ _), fun m _ _ => ?_⟩
    have := hc.1 (max k₀ k₁)
    have := (hc.1 (max k₀ k₁)).subgroupOf H
    refine hk₀ (max k₀ k₁) (le_max_left _ _) _ (uniformOn Set.univ) id
      (fun _ => Measurable.of_discrete) (fun h => uniformOn_map_bijective (MulAction.bijective h))
      (fun _ => MeasurableSet.of_discrete) (fun _ _ => rfl) fun x => ?_
    rw [Set.preimage_id, uniformOn_singleton_univ, Nat.card_eq_fintype_card]
  · refine ⟨k₁, hk₁ _ le_rfl, fun m _ _ => ?_⟩
    have := (hc.1 k₁).subgroupOf H
    refine hA hcl _ (uniformOn Set.univ) _ id (fun _ => Measurable.of_discrete)
      (fun h => uniformOn_map_bijective (MulAction.bijective h))
      (fun _ => MeasurableSet.of_discrete)
      (fun _ _ => rfl) ⟨k₁, fun h hh x => quotient_smul_eq_self hh x⟩ fun x => ?_
    rw [Set.preimage_id, uniformOn_singleton_univ]
    have h2 : (2 : ENNReal) ≤ Fintype.card (H ⧸ (c k₁).subgroupOf H) := by
      have := hk₁ k₁ le_rfl
      rw [Nat.card_eq_fintype_card] at this
      exact_mod_cast this
    intro h1
    have : (Fintype.card (H ⧸ (c k₁).subgroupOf H) : ENNReal) = 1 := by
      rw [← inv_inj, h1, inv_one]
    rw [this] at h2
    norm_num at h2

end B0195
