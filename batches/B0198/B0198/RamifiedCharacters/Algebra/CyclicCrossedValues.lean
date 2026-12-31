module

public import B0198.RamifiedCharacters.Algebra.InertiaProduct

public section

namespace B0198.RamifiedCharacters

open Multiplicative

theorem cyclic_crossed_values : Statements.CyclicCrossedValues := by
  intro G M _ _ n π x y px py a c t hc zero factor fix act g
  let i := inertiaMultiplicity (π g)
  let j := (π g).2.toAdd.val
  have rep : π g = π (x ^ i * y ^ j) := by
    rw [map_mul, map_pow, map_pow, px, py, inertia_product_pow]
    simp only [i, j, inertiaMultiplicity, ZMod.natCast_zmod_val, ofAdd_toAdd]
  have power (k : ℕ) : c (y ^ k) = (if t then k % 2 else k) • c y := by
    induction k with
    | zero => simp [zero]
    | succ k ih =>
      rw [pow_succ', hc, ih, map_nsmul, act]
      cases t
      · simp [sign, succ_nsmul, add_comm]
      rcases show k % 2 = 0 ∨ k % 2 = 1 by omega with h | h
      · simp [h, show (k + 1) % 2 = 1 by omega]
      simp [sign, h, show (k + 1) % 2 = 0 by omega]
  have small : i < 2 := ZMod.val_lt _
  rw [factor _ _ rep]
  change c (x ^ i * y ^ j) = i • c x + (if t then j % 2 else j) • c y
  rcases show i = 0 ∨ i = 1 by omega with h | h
  · simp [h, power]
  rw [h, pow_one, hc, power, map_nsmul, fix, one_smul]

end B0198.RamifiedCharacters
