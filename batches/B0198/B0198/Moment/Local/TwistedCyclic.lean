module

public import B0198.Moment.Local.Conditions
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

public section

namespace B0198.Moment.Local

open B0198.RamifiedCharacters

theorem twisted_unramified_local_entry : TwistedUnramifiedLocalEntry := by
  intro G _ _ n hn ψ hψ sψ ν ω u z hu um u2 hz zc
  have : NeZero (4 * n) := ⟨by omega⟩
  let π := ZMod.castHom (dvd_mul_left n 4) (ZMod n)
  let Ω : ZMod (4 * n) → ZMod (4 * n) → R := fun x y => ω (π x) (π y)
  let U : ZMod (4 * n) → R := fun x => ν (π x)
  have pre : ∀ x : ZMod (4 * n), ∃ g, (ψ g).toAdd = x := by
    intro x
    obtain ⟨g, hg⟩ := sψ (Multiplicative.ofAdd x)
    exact ⟨g, by simp [hg]⟩
  have cocycle : ∀ x y w, U x * Ω y w - Ω (x + y) w + Ω x (y + w) - Ω x y = 0 := by
    intro x y w
    obtain ⟨g, rfl⟩ := pre x
    obtain ⟨h, rfl⟩ := pre y
    obtain ⟨k, rfl⟩ := pre w
    have e := zc g h k
    simp only [hz, hu, map_mul, toAdd_mul] at e
    exact e
  have Umul : ∀ x y, U (x + y) = U x * U y := by
    intro x y
    obtain ⟨g, rfl⟩ := pre x
    obtain ⟨h, rfl⟩ := pre y
    have e := um g h
    simp only [hu, map_mul, toAdd_mul] at e
    exact e
  have U0 : U 0 = 1 := by
    have h2 : 2 * U 0 = 2 := by
      have e := u2 1
      rw [hu, map_one, toAdd_one] at e
      exact e
    have hs : U 0 * U 0 = U 0 := by rw [← Umul, add_zero]
    have key : ∀ r : R, 2 * r = 2 → r * r = r → r = 1 := by decide
    exact key _ h2 hs
  have right0 : ∀ x, Ω x 0 = U x * Ω 0 0 := by
    intro x
    have e := cocycle x 0 0
    simp only [add_zero] at e
    linear_combination -e
  let a : ℕ → R := fun k => Nat.rec (Ω 0 0) (fun i s => s - Ω (i : ZMod (4 * n)) 1) k
  have ha0 : a 0 = Ω 0 0 := rfl
  have key : ∀ k l : ℕ, a k + U k * a l - a (k + l) = Ω k l := by
    intro k l
    induction l with
    | zero =>
      rw [Nat.cast_zero, right0, Nat.add_zero, ha0]
      ring
    | succ l ih =>
      have e1 : a (l + 1) = a l - Ω l 1 := rfl
      have e2 : a (k + (l + 1)) = a (k + l) - Ω ((k + l : ℕ) : ZMod (4 * n)) 1 := rfl
      rw [e1, e2, Nat.cast_succ, Nat.cast_add]
      linear_combination ih - cocycle (k : ZMod (4 * n)) l 1
  have Un : ∀ k : ℕ, U ((k * n : ℕ) : ZMod (4 * n)) = 1 := by
    intro k
    change ν (π _) = 1
    rw [map_natCast π, Nat.cast_mul, ZMod.natCast_self, mul_zero, ← map_zero π]
    exact U0
  have Ωn : ∀ x : ZMod (4 * n), ∀ k : ℕ, Ω x ((k * n : ℕ) : ZMod (4 * n)) = Ω x 0 := by
    intro x k
    change ω (π x) (π _) = ω (π x) (π 0)
    rw [map_natCast π, Nat.cast_mul, ZMod.natCast_self, mul_zero, map_zero]
  have multiple : ∀ m : ℕ, a (m * n) = Ω 0 0 + (m : R) * (a n - Ω 0 0) := by
    intro m
    induction m with
    | zero => simp [ha0]
    | succ m ih =>
      have e := key (m * n) n
      have en : Ω ((m * n : ℕ) : ZMod (4 * n)) (n : ZMod (4 * n)) =
          U ((m * n : ℕ) : ZMod (4 * n)) * Ω 0 0 := by
        rw [← right0]
        have h1 := Ωn ((m * n : ℕ) : ZMod (4 * n)) 1
        rw [one_mul] at h1
        exact h1
      rw [en, Un] at e
      rw [add_one_mul, Nat.cast_succ]
      linear_combination -e + ih
  have full : a (4 * n) = Ω 0 0 := by
    rw [multiple 4]
    have h4 : ((4 : ℕ) : R) = 0 := by decide
    rw [h4, zero_mul, add_zero]
  have period : ∀ k : ℕ, a (k + 4 * n) = a k := by
    intro k
    have e := key k (4 * n)
    rw [Ωn (k : ZMod (4 * n)) 4, right0, full] at e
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
  have ident : ∀ x y : ZMod (4 * n), A x + U x * A y - A (x + y) = Ω x y := by
    intro x y
    change a x.val + U x * a y.val - a (x + y).val = Ω x y
    have e := key x.val y.val
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at e
    rw [ZMod.val_add, reduce, e]
  refine ⟨fun g => A (ψ g).toAdd, hψ.comp fun m => A (Multiplicative.toAdd m), fun g h => ?_⟩
  simp only [hz, hu, map_mul, toAdd_mul]
  exact (ident _ _).symm

end B0198.Moment.Local
