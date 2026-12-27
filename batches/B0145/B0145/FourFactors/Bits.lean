module

public import Mathlib.Data.Nat.Bitwise

@[expose] public section

namespace B0145.FourFactors

def concatBits (w : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => x + (concatBits w xs <<< w)

def field (table w i : ℕ) : ℕ := (table >>> (w * i)) % 2 ^ w

theorem field_lt (table w i : ℕ) : field table w i < 2 ^ w := Nat.mod_lt _ (Nat.two_pow_pos w)

def allBelow : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n + 1, p => allBelow n p && p n

theorem allBelow_iff {n : ℕ} {p : ℕ → Bool} : allBelow n p = true ↔ ∀ i < n, p i = true := by
  induction n with
  | zero => simp [allBelow]
  | succ n ih =>
    rw [allBelow, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h, hn⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with lt | rfl
      · exact h i lt
      · exact hn
    · intro h
      exact ⟨fun i hi => h i (Nat.lt_succ_of_lt hi), h n (Nat.lt_succ_self n)⟩

def allRange (lo hi : ℕ) (p : ℕ → Bool) : Bool := allBelow (hi - lo) fun i => p (lo + i)

theorem of_allRange {lo hi : ℕ} {p : ℕ → Bool} (h : allRange lo hi p = true) {i : ℕ}
    (left : lo ≤ i) (right : i < hi) : p i = true := by
  have := allBelow_iff.mp h (i - lo) (by omega)
  rwa [Nat.add_sub_of_le left] at this

def anyBelow : ℕ → (ℕ → Bool) → Bool
  | 0, _ => false
  | n + 1, p => anyBelow n p || p n

theorem anyBelow_iff {n : ℕ} {p : ℕ → Bool} : anyBelow n p = true ↔ ∃ i < n, p i = true := by
  induction n with
  | zero => simp [anyBelow]
  | succ n ih =>
    rw [anyBelow, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨i, hi, h⟩ | h)
      · exact ⟨i, Nat.lt_succ_of_lt hi, h⟩
      · exact ⟨n, Nat.lt_succ_self n, h⟩
    · rintro ⟨i, hi, h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with lt | rfl
      · exact Or.inl ⟨i, lt, h⟩
      · exact Or.inr h

theorem bitAt (a c : ℕ) : (1 <<< a).testBit c = decide (a = c) := by
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow]

end B0145.FourFactors
