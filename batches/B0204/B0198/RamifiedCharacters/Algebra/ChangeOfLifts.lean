module

public import B0198.RamifiedCharacters.Algebra.Variation
import Mathlib.Tactic.LinearCombination

public section

namespace B0198.RamifiedCharacters

variable {V : Type} [AddCommGroup V] (q : Refinement V)

variable {L : AddSubgroup V} {e h : Coefficients V}

theorem cochain_pair (i j : Bits) (x y p : Coefficients V) (α : R) :
    cochain q i j x y p α = cochain q i j x y 0 α + pair q (x + translate i y) p := by
  have hz : pair q (x + translate i y) 0 = 0 := by simp [pair, q.zero_right]
  simp only [cochain, hz]
  grind

theorem cochain_sub (hL : Isotropic q L) (i j : Bits) (x y : Coefficients V)
    (α : R) (he : Defect L e) (hh : Defect L h) :
    cochain q i j (x - e) (y - h) 0 α =
      cochain q i j x y 0 α - contraction q e (translate i y) +
      pair q x (translate i h) + pair q (translate i y) (translate i h) - pair q y h := by
  have hz : ∀ t : Coefficients V, pair q t 0 = 0 := by
    intro t
    simp [pair, q.zero_right]
  have hk := correction_sub q hL i y hh
  have hp := pair_translate q i y hh
  have ht := hh.translate_mem i
  simp only [cochain, hz, translate_sub, pair_sub_left, contraction_sub_left, contraction_sub_right,
    contraction_defect q _ ht, pair_orthogonal q hL he ht, central_sub q hL i j x y α he hh]
  linear_combination hk - hp

theorem change_of_lifts : Statements.ChangeOfLifts := by
  intro V _ q L hL i j x y p e h l α hp he hh hl
  have ht := hh.translate_mem i
  rw [cochain_pair, cochain_pair q i j (x - e), cochain_sub q hL i j x y α he hh,
    top_defect q he]
  simp only [translate_sub, pair_add_left, pair_sub_left, pair_sub_right, pair_add_right,
    pair_orthogonal q hL he hp, pair_orthogonal q hL he he, pair_orthogonal q hL he ht,
    pair_orthogonal q hL he hl, pair_orthogonal q hL ht hp, pair_orthogonal q hL ht he,
    pair_orthogonal q hL ht ht, pair_orthogonal q hL ht hl, pair_orthogonal q hL hp hl]
  grind

end B0198.RamifiedCharacters
