module

public import B0195.Criterion.TopSubgroup
public import B0135.PartitionEntropy.CoinducedEquality

public section

namespace B0195

open Finset B0135 MeasureTheory Filter MulAction ProbabilityTheory

theorem preservesAllActions_of_condition (G : Type) [Group G] [Countable G] (H : Subgroup G)
    (c : ℕ → Subgroup G) (hc : IsResidualChain c) (hcond : CoinductionCondition H c) :
    PreservesAllActions G H c := by
  intro Z _ _ μ _ hact hμ
  rcases hcond with rfl | ⟨hind, hcl⟩
  · have : ∀ j, Finite (G ⧸ c j) := fun j => by
      have := hc.2.1 j
      infer_instance
    exact partitionEntropy_top_coinduced hact μ hμ (fun j => G ⧸ c j)
  · exact le_antisymm (partitionEntropy_coinducedSpaceMeasure_le hact μ hμ hc hcl hind)
      (partitionEntropy_le_coinducedSpaceMeasure hact μ hμ hc hcl hind)

theorem coinduction_entropy_criterion : CoinductionEntropyCriterion := by
  intro G _ _ H c hc hinf hexp
  refine ⟨fun hpres => ?_, preservesAllActions_of_condition G H c hc⟩
  by_contra hnot
  obtain ⟨k, -, hbot⟩ := exists_finite_witness hc hexp hnot
  have := hc.1 k
  have := hc.2.1 k
  have := finite_quotient_subgroupOf H (c k)
  have := (hc.1 k).subgroupOf H
  let m : MeasurableSpace (H ⧸ (c k).subgroupOf H) := ⊤
  have : MeasurableSingletonClass (H ⧸ (c k).subgroupOf H) :=
    ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  let _ : Fintype (H ⧸ (c k).subgroupOf H) := Fintype.ofFinite _
  have hinv : ∀ h : H, (uniformOn (Set.univ : Set (H ⧸ (c k).subgroupOf H))).map (h • ·) =
      uniformOn Set.univ := fun h => uniformOn_map_bijective (MulAction.bijective h)
  have heq := hpres (H ⧸ (c k).subgroupOf H) (uniformOn Set.univ)
    (fun _ => Measurable.of_discrete) hinv
  rw [hbot m] at heq
  have hnn := partitionEntropy_nonneg_of_transitive hc
    (uniformOn (Set.univ : Set (H ⧸ (c k).subgroupOf H))) hinv (k := k)
    fun h hh x => quotient_smul_eq_self hh x
  rw [← heq] at hnn
  exact absurd hnn (not_le.2 EReal.bot_lt_zero)

theorem spectral_gap_coinduction_criterion :
    ∀ (G : Type) [Group G] [Countable G] (H : Subgroup G) (c : ℕ → Subgroup G),
    IsResidualChain c → Infinite H → UniformSpectralGap H c →
    (PreservesAllActions G H c ↔ CoinductionCondition H c) := by
  intro G _ _ H c hc hinf hgap
  exact coinduction_entropy_criterion G H c hc hinf
    ((spectral_cheeger_expansion G H c hc.1).1 hgap)

theorem cheeger_coinduction_criterion :
    ∀ (G : Type) [Group G] [Countable G] (H : Subgroup G) (c : ℕ → Subgroup G),
    IsResidualChain c → Infinite H → H.index = 0 → UniformCayleyCheeger H c →
    (PreservesAllActions G H c ↔ ⨅ j, (H ⊔ c j) = H) := by
  intro G _ _ H c hc hinf hind hch
  rw [coinduction_entropy_criterion G H c hc hinf
    ((spectral_cheeger_expansion G H c hc.1).2 hch)]
  constructor
  · rintro (h | ⟨-, h⟩)
    · rw [h, Subgroup.index_top] at hind
      exact absurd hind one_ne_zero
    · exact h
  · exact fun h => Or.inr ⟨hind, h⟩

end B0195
