module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Bitwise

@[expose] public section

namespace B0047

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

def enc {l : ℕ} (x : Fin l → Bool) : ℕ :=
  bits (fun m => if h : m < l then x ⟨m, h⟩ else false) l

theorem testBit_enc {l : ℕ} (x : Fin l → Bool) (i : Fin l) : (enc x).testBit i = x i := by
  rw [enc, testBit_bits]
  simp [i.isLt]

theorem enc_lt {l : ℕ} (x : Fin l → Bool) : enc x < 2 ^ l := bits_lt _ _

def wsum (wt : ℕ → ℕ) (z : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => wsum wt z n + wt n * (if z.testBit n then 1 else 0)

theorem sum_fin_testBit (wt : ℕ → ℕ) (m m' : ℕ) : ∀ n : ℕ,
    ∑ j : Fin n, wt j * (if m.testBit j = m'.testBit j then 0 else 1) = wsum wt (m ^^^ m') n
  | 0 => by simp [wsum]
  | n + 1 => by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [sum_fin_testBit wt m m' n, wsum, Nat.testBit_xor]
    congr 1
    rcases Bool.dichotomy (m.testBit n) with h1 | h1 <;>
      rcases Bool.dichotomy (m'.testBit n) with h2 | h2 <;> simp [h1, h2]

end B0047
