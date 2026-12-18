module

public import B0018.Statements.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Int.ModEq

@[expose] public section

namespace B0018.Statements

/-- R0053 Explicit bound on rough composites between consecutive squares: for all natural
  numbers n, k and h with 2^(10k+72h) ≤ n, h²·R ≤ 3276·k·n, where R is the number of non-prime
  integers x with n² < x < (n+1)² whose least prime factor exceeds ⌊n/2^k⌋ -/
def RoughCompositeBound : Prop :=
  ∀ n k h : ℕ, 2 ^ (10 * k + 72 * h) ≤ n →
    h ^ 2 * (roughComposites n (n / 2 ^ k)).card ≤ 3276 * k * n

/-- R0054 Rough composites between consecutive squares are O(n/log² n) in every window: for
  every natural number n, ⌊log₂ n⌋²·C ≤ 3276·80²·n, where C is the number of non-prime
  integers x with n² < x < (n+1)² whose least prime factor exceeds ⌊n/2⌋ (with ⌊log₂ 0⌋ = 0) -/
def HalfSieveBound : Prop :=
  ∀ n : ℕ, (Nat.log 2 n) ^ 2 * (roughComposites n (n / 2)).card ≤ 3276 * 80 ^ 2 * n

def ChartBound : Prop :=
  ∀ f : ℕ × ℕ → ℤ × ℤ,
    (∀ m : ℕ, 0 < m → ∀ u v : ℕ × ℕ, u.1 / m = v.1 / m → u.2 / m = v.2 / m →
      (f u).1 ≡ (f v).1 [ZMOD (m : ℤ)] → (f u).2 ≡ (f v).2 [ZMOD (m : ℤ)] → u = v) →
    ∀ h W H : ℕ, (2 ^ h) ^ 8 ≤ W → (2 ^ h) ^ 8 ≤ H →
    ∀ S : Finset (ℕ × ℕ), (∀ z ∈ S, 2 ^ h < z.1.minFac ∧ 2 ^ h < z.2.minFac) →
      (∀ z ∈ S, ∃ p ∈ Finset.range W ×ˢ Finset.range H, f p = ((z.1 : ℤ), (z.2 : ℤ))) →
      h ^ 2 * S.card ≤ 64 * W * H

def CofactorCollision : Prop :=
  ∀ n x y : ℕ, 7 ≤ n → x ∈ roughComposites n (n / 2) → y ∈ roughComposites n (n / 2) →
    x < y → x.minFac = y.minFac →
      y / y.minFac = x / x.minFac + 2 ∧ x / x.minFac ∈ twinStarts n

def CompositeCount : Prop :=
  ∀ n : ℕ, 7 ≤ n →
    (roughComposites n (n / 2)).card ≤
      (bandPrimes n).card + min (bandPrimes n).card (twinStarts n).card

end B0018.Statements
