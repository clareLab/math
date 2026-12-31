module

public import B0198.RamifiedCharacters.Algebra.Translation
import Mathlib.Tactic.LinearCombination

public section

namespace B0198.RamifiedCharacters

variable {V : Type} [AddCommGroup V] (q : Refinement V)

theorem bit_xor (u v : Bool) :
    bit (u ^^ v) = bit u + bit v - 2 * bit u * bit v := by
  cases u <;> cases v <;> decide

set_option maxHeartbeats 600000 in
theorem correction_polar (i : Bits) (y w : Coefficients V) :
    contraction q y w - contraction q (translate i y) (translate i w) +
      (correction q i (y + w) - correction q i y - correction q i w) =
    2 * bit i.a * (q.B y.1 w.2.1 + bit i.u * q.B y.1 w.1) := by
  rcases i with ⟨_ | _, _ | _⟩ <;>
    simp [contraction, pair, correction, bit, translate, sub_eq_add_neg, q.polar, q.add,
      q.add_right, q.neg_left, q.neg_right, q.symm] <;> grind

set_option maxHeartbeats 1200000 in
theorem correction_compose (i j : Bits) (z : Coefficients V) :
    correction q j z + correction q i (translate j z) - correction q (compose i j) z =
    2 * bit i.u * bit j.a * q.Q z.1 := by
  rcases i with ⟨_ | _, _ | _⟩ <;> rcases j with ⟨_ | _, _ | _⟩ <;>
    simp [correction, bit, translate, compose, sub_eq_add_neg, q.polar, q.quadratic_neg,
      q.add, q.add_right, q.neg_left, q.neg_right, q.symm, q.diagonal] <;> grind

set_option maxHeartbeats 1000000 in
theorem central_coboundary (i j k : Bits) (x y z : Coefficients V) (α β : R) :
    2 * (central q j k y z β -
      central q (compose i j) k (x + translate i y) z (centre q j x y α β) +
      central q i (compose j k) x (y + translate j z) α - central q i j x y α) =
    -(2 * bit i.a * (q.B y.1 (translate j z).2.1 + bit i.u * q.B y.1 (translate j z).1) +
      2 * bit i.u * bit j.a * q.Q z.1) := by
  rcases i with ⟨_ | _, a⟩ <;> rcases j with ⟨_ | _, b⟩ <;>
    simp [central, centre, compose, translate, bit_xor, q.polar, q.add, q.add_right,
      sub_eq_add_neg, q.neg_right, show bit false = 0 from rfl, show bit true = 1 from rfl] <;>
    grind

theorem cochain_zero (i j k : Bits) (x y z : Coefficients V) (α β : R) :
    cochain q j k y z 0 β -
      cochain q (compose i j) k (x + translate i y) z 0 (centre q j x y α β) +
      cochain q i (compose j k) x (y + translate j z) 0 α -
      cochain q i j x y 0 α = 0 := by
  have hp := correction_polar q i y (translate j z)
  have hc := correction_compose q i j z
  have hd := central_coboundary q i j k x y z α β
  have hz : ∀ t : Coefficients V, pair q t 0 = 0 := by
    intro t
    simp [pair, q.zero_right]
  simp only [cochain, hz, translate_compose, translate_add, contraction_add_left,
    contraction_add_right]
  linear_combination hp + hc + hd

end B0198.RamifiedCharacters
