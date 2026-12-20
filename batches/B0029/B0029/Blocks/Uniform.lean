module

public import B0029.Blocks.Depth
import Mathlib.Tactic.Linarith

@[expose] public section

namespace B0029.Blocks

theorem depth_le (n d : ℕ) :
    n / (d + 3) + (d - 1) / 2 ≤ depth n d := by
  let m := n / width d
  have pos : 0 < width d := by have := enough d; omega
  have round : n < (m + 1) * width d := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _)
  have fill : 2 * width d ≤ (d + 3) * (d + 1) := by
    rw [Nat.mul_comm (d + 3)]
    unfold width
    omega
  have upto : 2 * (d - 1) + (d + 1) * m ≤ 2 * depth n d := by unfold depth m; omega
  have h : 2 * n + (d + 3) * (d - 1) < 2 * (d + 3) * (depth n d + 1) := by
    have a := Nat.mul_le_mul_right (m + 1) fill
    have b := Nat.mul_le_mul_left (d + 3) upto
    have c := Nat.mul_le_mul_left (d + 3) (show d ≤ d - 1 + 1 by omega)
    nlinarith only [round, a, b, c]
  have x := Nat.div_mul_le_self n (d + 3)
  have y := Nat.mul_le_mul_left (d + 3) (Nat.div_mul_le_self (d - 1) 2)
  by_contra! no
  have := Nat.mul_le_mul_left (2 * (d + 3)) (show depth n d + 1 ≤ n / (d + 3) + (d - 1) / 2 from no)
  nlinarith only [x, y, h, this]

theorem uniform {n d : ℕ} (pos : 0 < d) (le : d ≤ n) :
    Reaches n d (n / (d + 3) + (d - 1) / 2) :=
  lower (linear pos le) (depth_le ..)

end B0029.Blocks
