module

public import B0198.Moment.Local.Conditions
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel

public section

namespace B0198.Moment.Local

open B0198.RamifiedCharacters

theorem unramified_local_entry : UnramifiedLocalEntry := by
  intro G _ _ n hn ψ hψ sψ ω z hz zc
  have : NeZero (4 * n) := ⟨by omega⟩
  let π := ZMod.castHom (dvd_mul_left n 4) (ZMod n)
  let Ω : ZMod (4 * n) → ZMod (4 * n) → R := fun x y => ω (π x) (π y)
  have pre : ∀ x : ZMod (4 * n), ∃ g, (ψ g).toAdd = x := by
    intro x
    obtain ⟨g, hg⟩ := sψ (Multiplicative.ofAdd x)
    exact ⟨g, by simp [hg]⟩
  have cocycle : ∀ x y w, Ω x y + Ω (x + y) w = Ω y w + Ω x (y + w) := by
    intro x y w
    obtain ⟨g, rfl⟩ := pre x
    obtain ⟨h, rfl⟩ := pre y
    obtain ⟨k, rfl⟩ := pre w
    have e := zc g h k
    simp only [hz, map_mul, toAdd_mul] at e
    exact e
  have right0 : ∀ x, Ω x 0 = Ω 0 0 := by
    intro x
    have e := cocycle x 0 0
    simp only [add_zero] at e
    exact add_right_cancel e
  let a : ℕ → R := fun k => Nat.rec (Ω 0 0) (fun i s => s - Ω (i : ZMod (4 * n)) 1) k
  have ha0 : a 0 = Ω 0 0 := rfl
  have key : ∀ k l : ℕ, a k + a l - a (k + l) = Ω k l := by
    intro k l
    induction l with
    | zero =>
      rw [Nat.cast_zero, right0, Nat.add_zero, ha0]
      abel
    | succ l ih =>
      have e1 : a (l + 1) = a l - Ω l 1 := rfl
      have e2 : a (k + (l + 1)) = a (k + l) - Ω ((k + l : ℕ) : ZMod (4 * n)) 1 := rfl
      rw [e1, e2, Nat.cast_succ, Nat.cast_add]
      linear_combination ih + cocycle (k : ZMod (4 * n)) l 1
  have shift : ∀ k : ℕ, a (k + n) = a k + a n - Ω 0 0 := by
    intro k
    have e := key k n
    have en : Ω (k : ZMod (4 * n)) (n : ZMod (4 * n)) = Ω 0 0 := by
      rw [← right0 (k : ZMod (4 * n))]
      change ω (π k) (π n) = ω (π k) (π 0)
      rw [map_natCast π n, ZMod.natCast_self, map_zero]
    rw [en] at e
    linear_combination -e
  have multiple : ∀ m : ℕ, a (m * n) = Ω 0 0 + (m : R) * (a n - Ω 0 0) := by
    intro m
    induction m with
    | zero => simp [ha0]
    | succ m ih =>
      rw [add_one_mul, shift, ih, Nat.cast_succ]
      ring
  have full : a (4 * n) = Ω 0 0 := by
    rw [multiple 4]
    have h4 : ((4 : ℕ) : R) = 0 := by decide
    rw [h4, zero_mul, add_zero]
  have period : ∀ k : ℕ, a (k + 4 * n) = a k := by
    intro k
    have e := key k (4 * n)
    have en : Ω (k : ZMod (4 * n)) ((4 * n : ℕ) : ZMod (4 * n)) = Ω 0 0 := by
      rw [ZMod.natCast_self, right0]
    rw [en, full] at e
    linear_combination -e
  have periodic : ∀ q r : ℕ, a (r + 4 * n * q) = a r := by
    intro q r
    induction q with
    | zero => rw [Nat.mul_zero, Nat.add_zero]
    | succ q ih => rw [mul_add_one, ← Nat.add_assoc, period, ih]
  have reduce : ∀ m : ℕ, a (m % (4 * n)) = a m := by
    intro m
    conv_rhs => rw [← Nat.mod_add_div m (4 * n)]
    exact (periodic _ _).symm
  let A : ZMod (4 * n) → R := fun x => a x.val
  have ident : ∀ x y : ZMod (4 * n), A x + A y - A (x + y) = Ω x y := by
    intro x y
    change a x.val + a y.val - a (x + y).val = Ω x y
    rw [ZMod.val_add, reduce, key, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  refine ⟨fun g => A (ψ g).toAdd, hψ.comp fun m => A (Multiplicative.toAdd m), fun g h => ?_⟩
  simp only [hz, map_mul, toAdd_mul]
  exact (ident _ _).symm

end B0198.Moment.Local
