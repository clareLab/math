module

public import B0198.RamifiedCharacters.Defs
import Mathlib.Algebra.BigOperators.Finprod

public section

namespace B0198.RamifiedCharacters

theorem average_expectation : Statements.AverageExpectation := by
  intro F _ _ U f X _
  unfold B0198.Twists.average
  rw [Fintype.expect_eq_sum_div_card, ← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype,
    Nat.card_eq_fintype_card]

end B0198.RamifiedCharacters
