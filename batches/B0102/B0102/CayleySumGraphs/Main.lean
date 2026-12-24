module

public import B0102.CayleySumGraphs.N08
public import B0102.CayleySumGraphs.N14
public import B0102.CayleySumGraphs.N20
public import B0102.CayleySumGraphs.N26
public import B0035.Main
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace B0102.CayleySumGraphs

open Finset B0035.Statements B0102.BranchAndBound

theorem gap_above_four_thirds :
    ((8 : ℝ) ^ 2 * deltaEd (graphG 8 3) (graphH 8 3) = 10 ∧
      (14 : ℝ) ^ 2 * deltaEd (graphG 14 5) (graphH 14 5) = 22 ∧
      (20 : ℝ) ^ 2 * deltaEd (graphG 20 7) (graphH 20 7) = 34 ∧
      (26 : ℝ) ^ 2 * deltaEd (graphG 26 9) (graphH 26 9) = 46) ∧
      0 < deltaOT (graphG 26 9) (graphH 26 9) ∧
      (23 / 17 : ℝ) * deltaOT (graphG 26 9) (graphH 26 9) ≤
        deltaEd (graphG 26 9) (graphH 26 9) := by
  obtain ⟨-, ⟨-, hOT, -⟩, hpos, -⟩ :=
    B0035.three_halves_gap.2 26 9 4 (by norm_num) (by norm_num) (by norm_num)
  refine ⟨⟨deltaEd_8, deltaEd_14, deltaEd_20, deltaEd_26⟩, hpos, ?_⟩
  have hEd := deltaEd_26
  push_cast at hOT
  linarith

end B0102.CayleySumGraphs
