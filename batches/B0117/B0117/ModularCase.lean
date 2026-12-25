module

public import B0117.Averaging
public import B0117.TranspositionStepUniv
public import B0117.SymmetrisationInduction

@[expose] public section

namespace B0117

open B0055

open Finset B0055.Statements

def ProperModularTranspositionStep (d C : ℕ) : Prop :=
  ∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] (A : Finset (Fin d)) (a b : Fin d)
    (α : (Fin d → V) →ₘₗ[K] K) (r : ℕ), a ∈ A → b ∈ A → a ≠ b → A.card < d →
    (A.card : K) = 0 → IsSymmetricOn (A.erase a) ⇑α →
    PartitionRankLE (fun h => α h - α (h ∘ Equiv.swap a b)) r →
    ∃ α' : (Fin d → V) →ₘₗ[K] K, IsSymmetricOn A ⇑α' ∧
      PartitionRankLE (fun h => α h - α' h) (C * (1 + r) ^ C)

theorem transpositionStep_of_modular {d C : ℕ} (hP : ProperModularTranspositionStep d C) :
    ∃ C', TranspositionStep d C' := by
  obtain ⟨C₁, hC₁⟩ := transpositionStep_univ d
  refine ⟨C₁ + C + d, fun K V _ _ _ A a b α r haA hbA hab hcond hα hr => ?_⟩
  have hd : 2 ≤ d := by
    have h1 := a.isLt
    have h2 := b.isLt
    have h3 := Fin.val_injective.ne hab
    omega
  have hAd : A.card ≤ d := by
    have := card_le_univ A
    rwa [Fintype.card_fin] at this
  by_cases hc : (A.card : K) = 0
  · by_cases hlt : A.card < d
    · obtain ⟨α', hs, hb⟩ := hP K V A a b α r haA hbA hab hlt hc hα hr
      exact ⟨α', hs, partitionRankLE_mono hd hb (polyBound_mono (by omega) le_rfl)⟩
    · have hA : A = univ := eq_univ_of_card A (by rw [Fintype.card_fin]; omega)
      subst hA
      have hcond' : Odd d ∨ d = 2 ∨ ringChar K ≠ 2 := by
        rw [card_univ, Fintype.card_fin] at hcond
        rcases hcond with h | h | h | h
        · omega
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      obtain ⟨α', hs, hb⟩ := hC₁ K V a b α r hab hcond' hα hr
      exact ⟨α', hs, partitionRankLE_mono hd hb (polyBound_mono (by omega) le_rfl)⟩
  · obtain ⟨α', hs, hb⟩ := exists_symmetric_of_card_ne_zero haA hbA hab hc α hα hr
    refine ⟨α', hs, partitionRankLE_mono hd hb ?_⟩
    calc d * r ≤ d * (1 + r) ^ d :=
          Nat.mul_le_mul_left d (le_trans (by omega : r ≤ 1 + r) (Nat.le_self_pow (by omega) _))
      _ ≤ (C₁ + C + d) * (1 + r) ^ (C₁ + C + d) := polyBound_mono (by omega) le_rfl

end B0117
