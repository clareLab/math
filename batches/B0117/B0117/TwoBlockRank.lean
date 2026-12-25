module

public import B0117.TwoBlock
public import B0117.Statements.Main

@[expose] public section

namespace B0117

open B0055

open Finset Statements B0055.Statements

theorem partitionRankLE_of_twoBlock :
    ∀ m : ℕ, 1 ≤ m → ∃ C : ℕ, ∀ (K V : Type) [Field K] [CharP K 2] [AddCommGroup V] [Module K V]
      (σ : (Fin (m + 1) → V) →ₘₗ[K] K) (β : (Fin (2 * m + 2) → V) →ₘₗ[K] K) (r : ℕ),
      (∀ (π : Equiv.Perm (Fin (m + 1))) h, σ (h ∘ π) = σ h) →
      (∀ π : Equiv.Perm (Fin (2 * m + 2)), π (lastPos m) = lastPos m → ∀ h, β (h ∘ π) = β h) →
      (∀ h, β h + β (h ∘ Equiv.swap (penultPos m) (lastPos m)) = twoBlock σ h) →
      PartitionRankLE (⇑β) r → PartitionRankLE (⇑σ) (C * (1 + r) ^ C) := by
  intro m hm
  obtain ⟨C₁, h₁⟩ := twoBlock_reduce m
    ((2 * m + 2) * (2 * m + 2 + 1) ^ (2 * m + 2) - 2 * (2 * m + 3) ^ (m + 1))
  obtain ⟨C₂, h₂⟩ := twoBlock_final m
  refine ⟨C₂ * (1 + C₁) ^ C₂ + C₁ * C₂, fun K V _ _ _ _ σ β r hσ hβ hid hr => ?_⟩
  have hF : IsTwoBlockCocycle σ ⇑β := isTwoBlockCocycle_of_twoBlock hσ hβ hid
  obtain ⟨ι, _, t, hc, ht, hT⟩ := decompOn_of_partitionRankLE hr Set.univ
  have hw : 2 * (2 * m + 3) ^ (m + 1) ≤ (2 * m + 2) * (2 * m + 2 + 1) ^ (2 * m + 2) := by
    have h1 : (2 * m + 3) ^ (m + 1) ≤ (2 * m + 3) ^ (2 * m + 2) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 2 * m + 2 + 1 = 2 * m + 3 := by ring
    rw [h2]
    calc 2 * (2 * m + 3) ^ (m + 1) ≤ 2 * (2 * m + 3) ^ (2 * m + 2) := Nat.mul_le_mul_left _ h1
      _ ≤ (2 * m + 2) * (2 * m + 3) ^ (2 * m + 2) := Nat.mul_le_mul_right _ (by omega)
  have hexp : IsExpansion Set.univ (⇑β) (2 * (2 * m + 3) ^ (m + 1) +
      ((2 * m + 2) * (2 * m + 2 + 1) ^ (2 * m + 2) - 2 * (2 * m + 3) ^ (m + 1))) t := by
    rw [Nat.add_sub_cancel' hw]
    exact ⟨fun a => ⟨(ht a).1, (ht a).2, weight_le (ht a).1.part⟩, hT⟩
  obtain ⟨F', κ, _, t', hF'm, hF', hc', ht'⟩ :=
    h₁ K V σ hσ (⇑β) (isMultilinearOn_univ β) hF t hexp
  have hd := h₂ K V σ hσ F' hF'm hF' t' ht'
  have hle : polyBound C₂ (Fintype.card κ) ≤ polyBound (C₂ * (1 + C₁) ^ C₂ + C₁ * C₂) r :=
    (polyBound_mono le_rfl (hc'.trans (polyBound_mono le_rfl hc))).trans
      (polyBound_comp le_rfl)
  exact partitionRankLE_of_decompOn (by omega) (hd.mono hle)

end B0117
