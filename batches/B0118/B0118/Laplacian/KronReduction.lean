module

public import B0118.Laplacian.Reduction
public import B0118.SwapEnergy.Basic

@[expose] public section

namespace B0118

open Finset Matrix

noncomputable section

variable {n : ℕ}

def KronReductionInequality (p : ℕ) : Prop :=
  ∀ (n : ℕ) (ψ : (Fin n → Fin p) → ℂ) (w : Matrix (Fin n) (Fin n) ℝ), IsWeight w →
    ∀ k : Fin n, ∑ i, ∑ j, vertexElimination w k i j * swapEnergy p ψ i j ≤
      ∑ i, ∑ j, w i j * swapEnergy p ψ i j

theorem sum_eliminateList_le {p : ℕ} (h : KronReductionInequality p)
    (ψ : (Fin n → Fin p) → ℂ) (l : List (Fin n)) :
    ∀ w : Matrix (Fin n) (Fin n) ℝ, IsWeight w →
      ∑ i, ∑ j, eliminateList w l i j * swapEnergy p ψ i j ≤
        ∑ i, ∑ j, w i j * swapEnergy p ψ i j := by
  induction l with
  | nil => exact fun w _ => le_rfl
  | cons k l ih =>
    intro w hw
    exact (ih _ (isWeight_vertexElimination hw k)).trans (h n ψ w hw k)

theorem vertexElimination_row_zero {w : Matrix (Fin n) (Fin n) ℝ} {i : Fin n}
    (hi : ∀ j, w i j = 0) (k j : Fin n) : vertexElimination w k i j = 0 := by
  simp only [vertexElimination, hi, zero_mul, zero_div, add_zero, ite_self]

theorem eliminateList_row_zero {i : Fin n} (l : List (Fin n)) :
    ∀ w : Matrix (Fin n) (Fin n) ℝ, (∀ j, w i j = 0) → ∀ j, eliminateList w l i j = 0 := by
  induction l with
  | nil => exact fun w hw => hw
  | cons k l ih => exact fun w hw => ih _ (vertexElimination_row_zero hw k)

theorem eliminateList_row_eq_zero_of_mem {i : Fin n} (l : List (Fin n)) (hi : i ∈ l) :
    ∀ w : Matrix (Fin n) (Fin n) ℝ, ∀ j, eliminateList w l i j = 0 := by
  induction l with
  | nil => simp at hi
  | cons k l ih =>
    intro w
    rcases List.mem_cons.mp hi with h | h
    · subst h
      exact eliminateList_row_zero l _ fun j => by simp [vertexElimination]
    · exact ih h _

theorem eliminateList_eq_zero_of_mem {w : Matrix (Fin n) (Fin n) ℝ} (hw : IsWeight w)
    (l : List (Fin n)) {i j : Fin n} (h : i ∈ l ∨ j ∈ l) : eliminateList w l i j = 0 := by
  rcases h with h | h
  · exact eliminateList_row_eq_zero_of_mem l h w j
  · rw [← (isWeight_eliminateList hw l).1.apply i j]
    exact eliminateList_row_eq_zero_of_mem l h w i

end

end B0118
