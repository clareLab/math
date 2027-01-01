module

public import B0198.RamifiedCharacters.Algebra.Polarization
import Mathlib.Tactic.Abel

public section

namespace B0198.RamifiedCharacters

variable {V : Type} [AddCommGroup V] (q : Refinement V)

theorem translate_add (i : Bits) (x y : Coefficients V) :
    translate i (x + y) = translate i x + translate i y := by
  rcases x with ⟨f, v, w, d⟩
  rcases y with ⟨g, s, t, e⟩
  rcases i with ⟨_ | _, _ | _⟩ <;>
    simp [translate, Prod.mk_add_mk] <;> (repeat' apply And.intro) <;> abel

theorem translate_sub (i : Bits) (x y : Coefficients V) :
    translate i (x - y) = translate i x - translate i y := by
  rw [eq_sub_iff_add_eq, ← translate_add, sub_add_cancel]

theorem translate_compose (i j : Bits) (x : Coefficients V) :
    translate (compose i j) x = translate i (translate j x) := by
  rcases i with ⟨_ | _, _ | _⟩ <;> rcases j with ⟨_ | _, _ | _⟩ <;>
    simp [translate, compose] <;> abel

theorem pair_add_left (x y z : Coefficients V) :
    pair q (x + y) z = pair q x z + pair q y z := by
  simp [pair, q.add]
  grind

theorem pair_add_right (x y z : Coefficients V) :
    pair q x (y + z) = pair q x y + pair q x z := by
  simp [pair, q.add_right]
  grind

theorem pair_sub_left (x y z : Coefficients V) :
    pair q (x - y) z = pair q x z - pair q y z := by
  rw [eq_sub_iff_add_eq, ← pair_add_left, sub_add_cancel]

theorem pair_sub_right (x y z : Coefficients V) :
    pair q x (y - z) = pair q x y - pair q x z := by
  rw [eq_sub_iff_add_eq, ← pair_add_right, sub_add_cancel]

theorem contraction_add_left (x y z : Coefficients V) :
    contraction q (x + y) z = contraction q x z + contraction q y z := by
  simp [contraction, pair_add_left, q.add]
  grind

theorem contraction_add_right (x y z : Coefficients V) :
    contraction q x (y + z) = contraction q x y + contraction q x z := by
  simp [contraction, pair_add_right, q.add_right]
  grind

theorem contraction_sub_left (x y z : Coefficients V) :
    contraction q (x - y) z = contraction q x z - contraction q y z := by
  rw [eq_sub_iff_add_eq, ← contraction_add_left, sub_add_cancel]

theorem contraction_sub_right (x y z : Coefficients V) :
    contraction q x (y - z) = contraction q x y - contraction q x z := by
  rw [eq_sub_iff_add_eq, ← contraction_add_right, sub_add_cancel]

end B0198.RamifiedCharacters
