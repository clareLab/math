module

public import B0189.Bounds
public import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section

namespace B0189.MagicSquare

open Statements

def compatible (i j : SquareCopy) : Prop :=
  i = j ∨ (i.1.1 ≠ j.1.1 ∧ ¬ squareDisagreement i.1 j.1 ∧ ¬ squareDisagreement j.1 i.1)

def graph : Graph :=
  ofRelation compatible (fun _ => Or.inl rfl) (by
    rintro i j (h | ⟨h, u, v⟩)
    · exact Or.inl h.symm
    · exact Or.inr ⟨h.symm, v, u⟩)

theorem graph_spec : IsMagicSquareGraph graph := by
  refine ⟨(Fintype.equivFin SquareCopy).symm, fun i j => ?_⟩
  let e := (Fintype.equivFin SquareCopy).symm
  change compatible (e i) (e j) ↔ _
  exact or_congr (show e i = e j ↔ i = j from e.injective.eq_iff) Iff.rfl

theorem context_card (i : Fin 6) :
    (∑ x : Bool × Bool, squareMultiplicity (i, x)) = 240 := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  fin_cases i <;> decide

theorem graph_order : graph.n = 1440 := by
  change Fintype.card SquareCopy = _
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fintype.sum_prod_type]
  simp [context_card]

def overlap (s : SquareOutcome) : ℕ :=
  if s.1.val = 0 then (if s.2.1 = false ∧ s.2.2 = false then 4 else 0)
  else if s.1.val < 3 then 1 else if s.2.1 then 0 else 2

theorem multiplicity_eq (s : SquareOutcome) : squareMultiplicity s = 59 + overlap s := by
  rcases s with ⟨i, a, b⟩
  fin_cases i <;> cases a <;> cases b <;> decide

theorem weighted_multiplicity (s : SquareOutcome) :
    squareMultiplicity s * (62 - overlap s) ≤ 3660 := by
  rcases s with ⟨i, a, b⟩
  fin_cases i <;> cases a <;> cases b <;> decide

theorem radius_gap : (14172 : ℝ) / 59 - 215940 / 899 = 168 / 53041 := by norm_num

theorem radius_lt : (215940 : ℝ) / 899 < (1 - 1 / 1000000) * 14172 / (59 + 1 / 1000000) := by
  norm_num

end B0189.MagicSquare

end
