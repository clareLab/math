module

public import B0144.CycleCertificateSmall
public import B0144.CycleCertificateSix
public import B0144.CycleCertificateSeven
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.FinCases

@[expose] public noncomputable section

namespace B0144

open Statements

def cycleConstant : ℕ → ℝ
  | 0 | 1 | 2 => 1
  | 3 => 5 / 4
  | 4 => 4 / 3
  | 5 => 7 / 5
  | 6 => 19 / 13
  | 7 => 31 / 21
  | _ => 3 / 2

theorem cycleCondition_le_seven (ℓ : ℕ) [NeZero ℓ] (hℓ : ℓ ≤ 7) (A B : ZMod ℓ → ZMod ℓ → ℝ)
    (hA : IsAdjacencyMatrix A) (hB : IsAdjacencyMatrix B) :
    CycleCondition (cycleConstant ℓ) A B := by
  have h0 := NeZero.ne ℓ
  rcases (show ℓ = 1 ∨ ℓ = 2 ∨ ℓ = 3 ∨ ℓ = 4 ∨ ℓ = 5 ∨ ℓ = 6 ∨ ℓ = 7 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cycleCondition_one A B hA hB
  · exact cycleCondition_two A B hA hB
  · exact cycleCondition_three A B hA hB
  · exact cycleCondition_four A B hA hB
  · exact cycleCondition_five A B hA hB
  · exact cycleCondition_six A B hA hB
  · exact cycleCondition_seven A B hA hB

theorem boundedCycleConstant_eq (L : Fin 9) : boundedCycleConstant L = cycleConstant L := by
  fin_cases L <;> rfl

theorem cycleConstant_le (L : Fin 9) (ℓ : ℕ) (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ L) :
    1 ≤ cycleConstant ℓ ∧ cycleConstant ℓ ≤ boundedCycleConstant L := by
  rw [boundedCycleConstant_eq]
  have hL := L.isLt
  generalize (L : ℕ) = n at hℓ hL ⊢
  interval_cases n <;> interval_cases ℓ <;> norm_num [cycleConstant]

theorem boundedCycleConstant_bounds (L : Fin 9) :
    1 ≤ boundedCycleConstant L ∧ boundedCycleConstant L ≤ 3 := by
  rw [boundedCycleConstant_eq]
  have hL := L.isLt
  generalize (L : ℕ) = n at hL ⊢
  interval_cases n <;> norm_num [cycleConstant]

end B0144
