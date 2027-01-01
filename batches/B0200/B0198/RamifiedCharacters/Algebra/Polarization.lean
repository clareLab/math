module

public import B0198.RamifiedCharacters.Defs

public section

namespace B0198.RamifiedCharacters

variable {V : Type} [AddCommGroup V] (q : Refinement V)

namespace Refinement

theorem add_right (x y z : V) : q.B x (y + z) = q.B x y + q.B x z := by
  rw [q.symm, q.add, q.symm y, q.symm z]

theorem zero_left (x : V) : q.B 0 x = 0 := by
  have h := q.add 0 0 x
  rw [zero_add] at h
  exact (add_left_cancel (show q.B 0 x + q.B 0 x = q.B 0 x + 0 by rw [← h, add_zero]))

theorem zero_right (x : V) : q.B x 0 = 0 := by rw [q.symm, q.zero_left]

theorem neg_left (x y : V) : q.B (-x) y = -q.B x y := by
  symm
  apply neg_eq_of_add_eq_zero_left
  rw [← q.add, neg_add_cancel, q.zero_left]

theorem neg_right (x y : V) : q.B x (-y) = -q.B x y := by
  rw [q.symm, q.neg_left, q.symm]

theorem quadratic_zero : q.Q 0 = 0 := by
  have h := q.polar 0 0
  rw [zero_add, q.zero_left, add_zero] at h
  exact add_left_cancel (show q.Q 0 + q.Q 0 = q.Q 0 + 0 by rw [← h, add_zero])

theorem quadratic_neg (x : V) : q.Q (-x) = q.Q x := by
  have h := q.polar x (-x)
  rw [add_neg_cancel, q.quadratic_zero, q.neg_right, q.diagonal] at h
  grind

theorem double_left {x : V} (hx : x + x = 0) (y : V) : 2 * q.B x y = 0 := by
  rw [two_mul, ← q.add, hx, q.zero_left]

theorem double_right {y : V} (hy : y + y = 0) (x : V) : 2 * q.B x y = 0 := by
  rw [q.symm, q.double_left hy]

theorem orthogonal {L : AddSubgroup V} (h : Isotropic q L)
    {x y : V} (hx : x ∈ L) (hy : y ∈ L) : q.B x y = 0 := by
  have e := q.polar x y
  rw [h _ (L.add_mem hx hy), h x hx, h y hy, zero_add, zero_add] at e
  exact e.symm

end Refinement

end B0198.RamifiedCharacters
