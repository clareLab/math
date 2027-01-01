module

public import B0198.RamifiedCharacters.Defs
import Mathlib.Tactic.Abel

public section

namespace B0198.RamifiedCharacters

theorem tame_coboundary : Statements.TameCoboundary := by
  intro G A _ _ φ τ q rel w b
  have sum (n : ℕ) :
      ∑ i ∈ Finset.range n, (b (τ ^ (i + 1)) + b τ - b (τ ^ (i + 1) * τ)) =
        b τ + n • b τ - b (τ ^ (n + 1)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, succ_nsmul, pow_succ τ (n + 1)]
      abel
  dsimp only [tameError]
  rw [Finset.sum_add_distrib, sum, rel]
  abel

end B0198.RamifiedCharacters
