module

public import B0019.Bound
public import B0019.Statements.Main

@[expose] public section

namespace B0019
open Finset

theorem sparseRankBound : Statements.SparseRankBound := by
  intro K _ I _ M diag
  classical
  have count : Nat.card {p : I × I // M p.1 p.2 ≠ 0} = nonzeroCount M := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter,
      Fintype.sum_prod_type, nonzeroCount]
  rw [count]
  exact sq_card_le_rank_mul_nonzeroCount M diag

end B0019
