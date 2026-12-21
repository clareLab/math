module

public import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Bitwise

@[expose] public section

namespace B0032

def glue (w : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => x + (glue w xs <<< w)

def field (z b w : ℕ) : ℕ := (z >>> b) % 2 ^ w

def allBelow (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => f n && allBelow f n

theorem of_allBelow {f : ℕ → Bool} {n : ℕ} (h : allBelow f n = true) :
    ∀ m < n, f m = true := by
  induction n with
  | zero => intro m hm; omega
  | succ n ih =>
    rw [allBelow, Bool.and_eq_true] at h
    intro m hm
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hm) with lt | rfl
    · exact ih h.2 m lt
    · exact h.1

def allFrom (f : ℕ → Bool) (a : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => f (a + n) && allFrom f a n

theorem of_allFrom {f : ℕ → Bool} {a n : ℕ} (h : allFrom f a n = true) :
    ∀ m, a ≤ m → m < a + n → f m = true := by
  induction n with
  | zero => intro m h1 h2; omega
  | succ n ih =>
    rw [allFrom, Bool.and_eq_true] at h
    intro m h1 h2
    rcases Nat.lt_or_ge m (a + n) with lt | ge
    · exact ih h.2 m h1 lt
    · obtain rfl : m = a + n := by omega
      exact h.1

theorem allFrom_append {f : ℕ → Bool} {a m n : ℕ} (h1 : allFrom f a m = true)
    (h2 : allFrom f (a + m) n = true) : allFrom f a (m + n) = true := by
  induction n with
  | zero => simpa using h1
  | succ n ih =>
    rw [allFrom, Bool.and_eq_true] at h2
    rw [← Nat.add_assoc, allFrom, Bool.and_eq_true]
    exact ⟨by simpa [Nat.add_assoc] using h2.1, ih h2.2⟩

def bits (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => Nat.bit (f 0) (bits (fun m => f (m + 1)) n)

theorem testBit_bits (f : ℕ → Bool) (n m : ℕ) :
    (bits f n).testBit m = (decide (m < n) && f m) := by
  induction n generalizing f m with
  | zero => simp [bits]
  | succ n ih =>
    cases m with
    | zero =>
      simp only [bits]
      rw [Nat.testBit_bit_zero]
      simp
    | succ m =>
      simp only [bits]
      rw [Nat.testBit_bit_succ, ih]
      simp

theorem bits_lt (f : ℕ → Bool) (n : ℕ) : bits f n < 2 ^ n := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [testBit_bits, decide_eq_false (by omega), Bool.false_and]

theorem eq_zero_of_testBit {x : ℕ} (h : ∀ m, x.testBit m = false) : x = 0 :=
  Nat.eq_of_testBit_eq fun m => by rw [h, Nat.zero_testBit]

end B0032
