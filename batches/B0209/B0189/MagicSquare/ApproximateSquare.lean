module

public import B0189.MagicSquare.Anticommutator
public import B0189.MagicSquare.Relations
public import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section

namespace B0189.MagicSquare

open Statements

variable {A : Type} [CStarAlgebra A] {τ : TracialState A} {r s : ℝ} {a b c d e f : A}

def signed (i j : Fin 3) (z : A) := if i = 2 ∧ j = 2 then -z else z

structure ApproximateSquare (τ : TracialState A) (U V : Fin 3 → Fin 3 → A) (r s : ℝ) : Prop where
  row_norm : ∀ i j, ‖U i j‖ ≤ 1
  col_norm : ∀ i j, ‖V i j‖ ≤ 1
  square : ∀ i j, Close τ (U i j * U i j) 1 s
  row : ∀ i, Close τ (U i 0 * U i 1) (U i 2) s
  col : ∀ j, Close τ (V 0 j * V 1 j) (V 2 j) s
  reverse : ∀ j, Close τ (V 1 j * V 0 j) (V 2 j) s
  cell : ∀ i j, Close τ (U i j) (signed i j (V i j)) r

theorem parity_comparison (h₁ : Close τ a b r) (h₂ : Close τ c d r)
    (h₃ : Close τ (b * d) e s) (h₄ : Close τ e f r)
    (hc : ‖c‖ ≤ 1) (hb : ‖b‖ ≤ 1) : Close τ (a * c) f (3 * r + s) :=
  (((h₁.mul h₂ hc hb).trans h₃).trans h₄).mono (by linarith)

namespace ApproximateSquare

variable {U V : Fin 3 → Fin 3 → A} (h : ApproximateSquare τ U V r s)

include h

theorem column (j : Fin 3) :
    Close τ (U 0 j * U 1 j) (signed 2 j (U 2 j)) (3 * r + s) := by
  apply parity_comparison (b := V 0 j) (d := V 1 j)
    (by simpa [signed] using h.cell 0 j) (by simpa [signed] using h.cell 1 j)
    (h.col j) _ (h.row_norm _ _) (h.col_norm _ _)
  have he := (h.cell 2 j).symm
  by_cases hj : j = 2
  · simpa [signed, hj] using he.neg
  · simpa [signed, hj] using he

theorem reverse_column (j : Fin 3) :
    Close τ (U 1 j * U 0 j) (signed 2 j (U 2 j)) (3 * r + s) := by
  apply parity_comparison (b := V 1 j) (d := V 0 j)
    (by simpa [signed] using h.cell 1 j) (by simpa [signed] using h.cell 0 j)
    (h.reverse j) _ (h.row_norm _ _) (h.col_norm _ _)
  have he := (h.cell 2 j).symm
  by_cases hj : j = 2
  · simpa [signed, hj] using he.neg
  · simpa [signed, hj] using he

theorem commutator : Close τ (U 0 0 * U 1 0) (U 1 0 * U 0 0) (4 * r + 2 * s) := by
  have ha : Close τ (U 0 0) (V 0 0) r := h.cell 0 0
  have hb : Close τ (U 1 0) (V 1 0) r := h.cell 1 0
  have x := (ha.mul hb (h.row_norm _ _) (h.col_norm _ _)).trans (h.col 0)
  have y := (hb.mul ha (h.row_norm _ _) (h.col_norm _ _)).trans (h.reverse 0)
  exact (x.trans y.symm).mono (by linarith)

theorem first_anticommutator :
    Close τ (U 0 0 * U 1 1) (-(U 1 1 * U 0 0)) (9 * r + 10 * s) := by
  have x := h.reverse_column 0
  have y := h.reverse_column 1
  have z := h.reverse_column 2
  simp [signed] at x y z
  have l := (x.mul y (contraction_mul (h.row_norm _ _) (h.row_norm _ _))
    (h.row_norm _ _)).trans (h.row 2)
  have k := ((h.row 1).mul (h.row 0)
    (contraction_mul (h.row_norm _ _) (h.row_norm _ _)) (h.row_norm _ _)).trans z
  have e := k.neg
  rw [neg_neg] at e
  exact (anticommutator (l.trans e.symm) (h.row_norm _ _) (h.row_norm _ _)
    (h.row_norm _ _) (h.row_norm _ _) (h.square _ _) (h.square _ _)).mono (by linarith)

theorem second_anticommutator :
    Close τ (U 0 1 * U 1 0) (-(U 1 0 * U 0 1)) (9 * r + 10 * s) := by
  have x := h.column 0
  have y := h.column 1
  have z := h.column 2
  simp [signed] at x y z
  have l := (x.mul y (contraction_mul (h.row_norm _ _) (h.row_norm _ _))
    (h.row_norm _ _)).trans (h.row 2)
  have k := ((h.row 0).mul (h.row 1)
    (contraction_mul (h.row_norm _ _) (h.row_norm _ _)) (h.row_norm _ _)).trans z
  have e := k.neg
  rw [neg_neg] at e
  have g := (anticommutator (l.trans e.symm) (h.row_norm _ _) (h.row_norm _ _)
    (h.row_norm _ _) (h.row_norm _ _) (h.square _ _) (h.square _ _)).symm.neg
  rw [neg_neg] at g
  exact g.mono (by linarith)

theorem trace_bound :
    2 * ((τ.toLinearMap (U 0 0)).re + (τ.toLinearMap (U 0 1)).re +
      (τ.toLinearMap (U 0 2)).re) ≤ 31 * r + 40 * s := by
  have x := trace_of_anticommutator h.first_anticommutator (h.row_norm _ _)
    (h.row_norm _ _) (h.square _ _)
  have y := trace_of_anticommutator h.second_anticommutator (h.row_norm _ _)
    (h.row_norm _ _) (h.square _ _)
  have z := trace_product h.second_anticommutator h.commutator (h.row_norm _ _)
    (h.row_norm _ _) (h.row_norm _ _) (h.square _ _)
  linarith [(abs_le.mp (h.row 0).trace).1]

end ApproximateSquare

end B0189.MagicSquare

end
