module

public import B0029.ResidueColoring.Linear
import Mathlib.Tactic.Linarith

@[expose] public section

namespace B0029.ResidueColoring

theorem le_linearQ (n d : ℕ) :
    n / (d + 3) + (d - 1) / 2 ≤ linearQ n d := by
  let m := n / baseModulus d
  have pos : 0 < baseModulus d := by have := baseModulus_ge d; omega
  have round : n < (m + 1) * baseModulus d := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _)
  have fill : 2 * baseModulus d ≤ (d + 3) * (d + 1) := by
    rw [Nat.mul_comm (d + 3)]
    unfold baseModulus
    omega
  have upto : 2 * (d - 1) + (d + 1) * m ≤ 2 * linearQ n d := by unfold linearQ m; omega
  have h : 2 * n + (d + 3) * (d - 1) < 2 * (d + 3) * (linearQ n d + 1) := by
    have a := Nat.mul_le_mul_right (m + 1) fill
    have b := Nat.mul_le_mul_left (d + 3) upto
    have c := Nat.mul_le_mul_left (d + 3) (show d ≤ d - 1 + 1 by omega)
    nlinarith only [round, a, b, c]
  have x := Nat.div_mul_le_self n (d + 3)
  have y := Nat.mul_le_mul_left (d + 3) (Nat.div_mul_le_self (d - 1) 2)
  by_contra! no
  have := Nat.mul_le_mul_left (2 * (d + 3))
    (show linearQ n d + 1 ≤ n / (d + 3) + (d - 1) / 2 from no)
  nlinarith only [x, y, h, this]

theorem hasPartition_div {n d : ℕ} (pos : 0 < d) (le : d ≤ n) :
    HasPartition n d (n / (d + 3) + (d - 1) / 2) :=
  hasPartition_mono (hasPartition_linearQ pos le) (le_linearQ ..)

end B0029.ResidueColoring
