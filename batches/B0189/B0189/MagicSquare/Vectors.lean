module

public import B0189.MagicSquare.Copies
public import B0189.MagicSquare.Relations

@[expose] public section

namespace B0189.MagicSquare

open Statements

def rowIndex (i : Fin 3) (x : Outcome) : SquareOutcome := (⟨i, by omega⟩, x)

def columnIndex (j : Fin 3) (x : Outcome) : SquareOutcome := (⟨j.val + 3, by omega⟩, x)

def amplitude (s : SquareOutcome) : Fin 4 → ℤ :=
  let a : ℤ := if s.2.1 then -1 else 1
  let b : ℤ := if s.2.2 then -1 else 1
  match s.1 with
  | 0 => if s.2.2 then
           if s.2.1 then ![0, 0, 0, 1] else ![0, 0, 1, 0]
         else if s.2.1 then ![0, 1, 0, 0] else ![1, 0, 0, 0]
  | 1 => ![1, b, a, a * b]
  | 2 => ![1, b, a, -(a * b)]
  | 3 => if s.2.1 then ![0, 1, 0, b] else ![1, 0, b, 0]
  | 4 => if s.2.1 then ![0, 0, 1, b] else ![1, b, 0, 0]
  | 5 => if s.2.1 then ![0, 1, b, 0] else ![1, 0, 0, b]

def pairing (s t : SquareOutcome) : ℤ :=
  amplitude s 0 * amplitude t 0 + amplitude s 1 * amplitude t 1 +
    amplitude s 2 * amplitude t 2 + amplitude s 3 * amplitude t 3

def weight (s : SquareOutcome) : ℕ := if s.1 = 0 then 1 else if s.1.val < 3 then 4 else 2

theorem pairing_self : ∀ s, pairing s s = (weight s : ℤ) := by decide +kernel

theorem weight_pos : ∀ s, 0 < weight s := by decide +kernel

theorem amplitude_zero : ∀ s, 4 * amplitude s 0 * amplitude s 0 =
    (overlap s : ℤ) * weight s := by decide +kernel

theorem pairing_context : ∀ (i : Fin 6) (x y : Outcome), x ≠ y →
    pairing (i, x) (i, y) = 0 := by decide +kernel

set_option maxHeartbeats 800000 in
theorem pairing_cross : ∀ (i j : Fin 3) (x y : Outcome), rowBit j x ≠ columnBit i j y →
    pairing (rowIndex i x) (columnIndex j y) = 0 := by decide +kernel

theorem pairing_symm (s t : SquareOutcome) : pairing s t = pairing t s := by
  unfold pairing
  ring

theorem pairing_disagreement {s t : SquareOutcome} (h : squareDisagreement s t) :
    pairing s t = 0 := by
  obtain ⟨i, x⟩ := s
  obtain ⟨j, y⟩ := t
  obtain ⟨hi, hj, he⟩ := h
  change i.val < 3 at hi
  change 3 ≤ j.val at hj
  let a : Fin 3 := ⟨i, hi⟩
  let b : Fin 3 := ⟨j.val - 3, by omega⟩
  have ht : (j, y) = columnIndex b y := Prod.ext (Fin.ext (Nat.sub_add_cancel hj).symm) rfl
  rw [ht] at he ⊢
  change squareSign (rowIndex a x) ((columnIndex b y).1.val - 3) ≠
    squareSign (columnIndex b y) a.val at he
  have hr : ∀ (u v : Fin 3) (z w : Outcome),
      squareSign (rowIndex u z) ((columnIndex v w).1.val - 3) = rowBit v z :=
    by decide +kernel
  have hc : ∀ (u v : Fin 3) (z : Outcome),
      squareSign (columnIndex v z) u.val = columnBit u v z := by decide +kernel
  rw [hr, hc] at he
  exact pairing_cross a b x y he

end B0189.MagicSquare
