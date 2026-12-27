module

public import B0105.Multilinear.WeakInverse

@[expose] public section

namespace B0105

open B0055
open B0057

open Finset Function
open scoped Classical BigOperators

noncomputable section

theorem StrongInverseWith.mono {m C C' : ℕ} (h : StrongInverseWith m C) (hC : C ≤ C') :
    StrongInverseWith m C' := by
  intro K V ι H _ _ _ _ _ _ _ _ _ _ I A c hI hA hc
  obtain ⟨R, J, β, Λ, hR, hJ, hβ⟩ := h K V ι H I A c hI hA hc
  exact ⟨R, J, β, Λ, hR.trans (polyBound_mono hC le_rfl), hJ, hβ⟩

theorem weakInverseWith_zero : WeakInverseWith 0 0 := by
  intro K V ι H _ _ _ _ _ _ _ _ _ _ I A c hI hA hc
  rw [card_eq_zero] at hI
  subst hI
  have hpos : 0 < Nat.card {x // A x = 0} := by
    rcases Nat.eq_zero_or_pos (Nat.card {x // A x = 0}) with h0 | h0
    · rw [h0, mul_zero] at hc
      exact absurd hc (Nat.not_le.2 Fintype.card_pos)
    · exact h0
  obtain ⟨⟨x₀, hx₀⟩⟩ := Nat.card_pos_iff.1 hpos |>.1
  refine ⟨0, Fin.elim0, Fin.elim0, by simp, fun i => i.elim0, fun x _ => ?_⟩
  rw [hA.1.const_of_empty x x₀, hx₀]

theorem exists_inverse_constants :
    ∀ m, ∃ Cw Cs Cin Cco, (∀ k ≤ m, WeakInverseWith k Cw) ∧
      (∀ k ≤ m, StrongInverseWith k Cs) ∧ InnerApproxWith m Cin ∧ DenseColumnsWith m Cco
  | 0 => by
    have hW : ∀ k ≤ 0, WeakInverseWith k 0 := fun k hk => by
      obtain rfl : k = 0 := Nat.le_zero.1 hk
      exact weakInverseWith_zero
    obtain ⟨Cs, hCs⟩ := strongInverseWith_of_weakInverseWith hW
    have hS : ∀ k ≤ 0, StrongInverseWith k Cs := fun k hk => by
      obtain rfl : k = 0 := Nat.le_zero.1 hk
      exact hCs
    obtain ⟨Cin, hCin⟩ := innerApproxWith_of_strongInverseWith hS
    exact ⟨0, Cs, Cin, 0, hW, hS, hCin, denseColumnsWith_zero⟩
  | m + 1 => by
    obtain ⟨Cw, Cs, Cin, Cco, hW, hS, hIn, hCo⟩ := exists_inverse_constants m
    obtain ⟨Cv, hCv⟩ := convApproxWith_all hIn hCo (m + 1)
    obtain ⟨Cw₁, hW₁⟩ := weakInverseWith_of_convApproxWith hCv
    have hW' : ∀ k ≤ m + 1, WeakInverseWith k (Cw + Cw₁) := fun k hk => by
      rcases Nat.lt_or_ge k (m + 1) with h | h
      · exact (hW k (by omega)).mono (Nat.le_add_right _ _)
      · obtain rfl : k = m + 1 := by omega
        exact hW₁.mono (Nat.le_add_left _ _)
    obtain ⟨Cs₁, hS₁⟩ := strongInverseWith_of_weakInverseWith hW'
    have hS' : ∀ k ≤ m + 1, StrongInverseWith k (Cs + Cs₁) := fun k hk => by
      rcases Nat.lt_or_ge k (m + 1) with h | h
      · exact (hS k (by omega)).mono (Nat.le_add_right _ _)
      · obtain rfl : k = m + 1 := by omega
        exact hS₁.mono (Nat.le_add_left _ _)
    obtain ⟨Cin₁, hIn₁⟩ := innerApproxWith_of_strongInverseWith hS'
    obtain ⟨Cco₁, hCo₁⟩ := denseColumnsWith_of_innerApproxWith hIn
    exact ⟨Cw + Cw₁, Cs + Cs₁, Cin₁, Cco₁, hW', hS', hIn₁, hCo₁⟩

theorem exists_strongInverseWith (m : ℕ) : ∃ C, StrongInverseWith m C := by
  obtain ⟨-, Cs, -, -, -, hS, -, -⟩ := exists_inverse_constants m
  exact ⟨Cs, hS m le_rfl⟩

end

end B0105
