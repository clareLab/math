module

public import B0198.RamifiedCharacters.Algebra.ChangeOfLifts
public import B0198.RamifiedCharacters.Algebra.Correction
import Mathlib.Tactic.LinearCombination

public section

namespace B0198.RamifiedCharacters

variable {V : Type} [AddCommGroup V] (q : Refinement V)

theorem defect_zero (L : AddSubgroup V) : Defect L 0 := by
  simp [Defect]

theorem translate_zero (i : Bits) : translate i (0 : Coefficients V) = 0 := by
  have h := translate_sub i (0 : Coefficients V) 0
  simpa only [sub_self] using h

theorem coboundary : Statements.Coboundary := by
  intro V _ q L hL i j k x y z p r s α β hp hr hs
  have hu := cochain_sub q hL (compose i j) k (x + translate i y) z
    (centre q j x y α β) hp (defect_zero L)
  have hv := cochain_sub q hL i (compose j k) x (y + translate j z) α (defect_zero L) hr
  have hz : ∀ t : Coefficients V, pair q t 0 = 0 := by
    intro t
    simp [pair, q.zero_right]
  have hm : ∀ t : Coefficients V, contraction q 0 t = 0 := by
    intro t
    simp [contraction, pair, q.zero_left]
  simp only [sub_zero, translate_zero, hz, hm, add_zero] at hu hv
  rw [cochain_pair, cochain_pair q (compose i j), cochain_pair q i (compose j k),
    cochain_pair q i j, hu, hv, top_defect q hp]
  have ht := hr.translate_mem i
  simp only [translate_sub, translate_compose, translate_add, pair_add_left, pair_sub_left,
    pair_sub_right, pair_add_right, pair_orthogonal q hL hp hs, pair_orthogonal q hL ht hp,
    pair_orthogonal q hL ht hs, pair_orthogonal q hL ht ht]
  linear_combination cochain_zero q i j k x y z α β

end B0198.RamifiedCharacters
