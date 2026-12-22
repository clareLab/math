module

public import B0018.ResidueInjectiveSieve
public import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0018
open Finset Nat
variable {a b : ℕ}

def origin (a b : ℕ) (r t : ℤ) : ℤ × ℤ :=
  let v := a.gcdA b * t - r
  (r + v % b, a.gcdB b * t + a * (v / b))

def shear (a b : ℕ) (r c : ℤ) : LatticeMap := fun u =>
  let z := origin a b r (c+u.1)
  (z.1 + (b:ℤ)*u.2, z.2 - (a:ℤ)*u.2)

private theorem bezout (co : a.Coprime b) :
    (a:ℤ)*a.gcdA b + (b:ℤ)*a.gcdB b = 1 := by
  rw [← Nat.gcd_eq_gcd_ab, co.gcd_eq_one, Int.natCast_one]

private theorem on_line (co : a.Coprime b) (r t : ℤ) :
    a * (origin a b r t).1 + b * (origin a b r t).2 = t := by
  dsimp only [origin]
  linear_combination t * bezout co + (a:ℤ) * Int.emod_add_mul_ediv (a.gcdA b*t-r) (b:ℤ)

private theorem read_line (co : a.Coprime b) (r c : ℤ) (u : Pair) :
    (a:ℤ)*(shear a b r c u).1 + (b:ℤ)*(shear a b r c u).2 = c+u.1 := by
  dsimp only [shear]
  linear_combination on_line co r (c+u.1)

private def along (a b : ℕ) (x : ℤ × ℤ) := a.gcdB b * x.1 - a.gcdA b * x.2

private theorem read_along (co : a.Coprime b) (r c : ℤ) (u : Pair) :
    along a b (shear a b r c u) = along a b (origin a b r (c+u.1)) + u.2 := by
  dsimp only [along, shear]
  linear_combination (u.2:ℤ) * bezout co

private theorem join_digits {i j m : ℕ} (same : i/m = j/m) (low : (i:ℤ) ≡ j [ZMOD (m:ℤ)]) :
    i = j := by
  have eq : i % m = j % m := Nat.modEq_iff_dvd.mpr (Int.modEq_iff_dvd.mp low)
  exact (Nat.mod_add_div i m).symm.trans (by rw [eq, same, Nat.mod_add_div])

theorem shear_residueInjective (co : a.Coprime b) (r c : ℤ) : ResidueInjective (shear a b r c) := by
  intro m _ u v s t x y
  have eq := (x.mul_left (a:ℤ)).add (y.mul_left (b:ℤ))
  rw [read_line co, read_line co] at eq
  have line := join_digits s (Int.ModEq.add_left_cancel' c eq)
  have both : along a b (shear a b r c u) ≡ along a b (shear a b r c v) [ZMOD (m:ℤ)] :=
    (x.mul_left _).sub (y.mul_left _)
  rw [read_along co, read_along co, line] at both
  exact Prod.ext line (join_digits t (Int.ModEq.add_left_cancel' _ both))

theorem shear_covers (co : a.Coprime b) (pos : 0 < b) {r c x y : ℤ} {W H : ℕ}
    (left : r ≤ x) (right : x < r+(b:ℤ)*H)
    (low : c ≤ a*x+b*y) (high : a*x+b*y < c+W) :
    ∃ p ∈ box W H, shear a b r c p = (x, y) := by
  let t := (a:ℤ)*x+b*y
  let j := (t-c).toNat
  have cast : c+(j:ℤ) = t := by unfold j t; omega
  have bp : (0:ℤ) < b := by exact_mod_cast pos
  let z := origin a b r t
  let k := along a b (x, y) - along a b z
  have eq : (a:ℤ)*z.1 + (b:ℤ)*z.2 = a*x + b*y := on_line co _ _
  have fst : z.1 + (b:ℤ)*k = x := by
    dsimp only [k, along]
    linear_combination (x-z.1) * bezout co + a.gcdA b * eq
  have snd : z.2 - (a:ℤ)*k = y := by
    dsimp only [k, along]
    linear_combination (y-z.2) * bezout co + a.gcdB b * eq
  have lower : r ≤ z.1 := le_add_of_nonneg_right (Int.emod_nonneg _ bp.ne')
  have upper : z.1 < r+b := add_lt_add_right (Int.emod_lt_of_pos _ bp) _
  have nonneg : 0 ≤ k := by
    by_contra! h
    linarith only [mul_le_mul_of_nonneg_left (show k ≤ -1 by omega) bp.le, upper, left, fst]
  have lt : k < H := by
    by_contra! h
    linarith only [mul_le_mul_of_nonneg_left h bp.le, lower, right, fst]
  refine ⟨(j, k.toNat),
    mem_product.mpr ⟨mem_range.mpr ?_, mem_range.mpr ((Int.toNat_lt nonneg).mpr lt)⟩, ?_⟩
  · change j < W
    unfold t at cast
    omega
  dsimp only [shear]
  rw [cast, Int.toNat_of_nonneg nonneg]
  exact Prod.ext fst snd

end B0018
