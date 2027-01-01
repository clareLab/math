module

public import B0198.RamifiedCharacters.Defs

public section

namespace B0198.RamifiedCharacters

theorem periodic_discrepancy : Statements.PeriodicDiscrepancy := by
  intro H A _ _ τ φ e d kill w per
  have shift (m i : ℕ) (g : H) :
      w (τ ^ (m * d + i + 1)) g = w (τ ^ (i + 1)) g := by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.succ_mul, Nat.add_right_comm (m * d) d i, per, ih]
  let f (i : ℕ) := w (τ ^ (i + 1)) τ
  have sum (m : ℕ) : ∑ i ∈ Finset.range (m * d), f i = m • ∑ i ∈ Finset.range d, f i := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih, succ_nsmul]
      exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => shift m i τ)
  have last := shift e 0 φ
  rw [Nat.add_zero, Nat.zero_add, pow_one] at last
  unfold tameError
  rw [last, sum, kill, sub_zero]

end B0198.RamifiedCharacters
