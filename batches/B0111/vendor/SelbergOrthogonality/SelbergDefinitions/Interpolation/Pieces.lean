module

public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

noncomputable section
open Finset Real

namespace Selberg.Interpolation

structure Levels where
  k : ℕ
  two_le : 2 ≤ k
  c : ℝ
  c_pos : 0 < c
  c_lt : c < 1 / (12 * k)
  M : ℕ
  u : ℕ → ℝ
  mono : StrictMono u
  nonneg : 0 ≤ u 0
  first : u 0 < 1 / 2
  last : u M < 1

def primeCount (s t : ℝ) : ℕ := ((Finset.Ico ⌈s⌉₊ ⌈t⌉₊).filter Nat.Prime).card

namespace Levels
variable (D : Levels) (P : ℝ)

def expo (i : ℕ) : ℕ := ⌊D.u i * Real.logb 2 P⌋₊

def count (i : ℕ) : ℕ := 2 ^ D.expo P i

def len (i : ℕ) : ℝ := P / 2 ^ D.expo P i

def left (i j : ℕ) : ℝ := P + j * D.len P i

def piece (i j : ℕ) : Set ℝ := Set.Ico (D.left P i j) (D.left P i j + D.len P i)

def third (i j r : ℕ) : ℝ := D.left P i j + r * D.len P i / D.k + D.len P i / (3 * D.k)

def Admissible (i j : ℕ) : Prop :=
  ∀ r < D.k, D.c * D.len P i / Real.log P ≤
    primeCount (D.third P i j r) (D.third P i j r + D.len P i / (3 * D.k))

def gap (i : ℕ) : ℕ := D.expo P (i+1) - D.expo P i

def Splits (i j : ℕ) : Prop :=
  ∀ j' < D.count P (i+1), j' / 2 ^ D.gap P i = j → D.Admissible P (i+1) j'

def Reached : ℕ → ℕ → Prop
  | 0, j => j < D.count P 0
  | i+1, j => j < D.count P (i+1) ∧ Reached i (j / 2 ^ D.gap P i) ∧
      D.Splits P i (j / 2 ^ D.gap P i)

def Retained (i j : ℕ) : Prop := i ≤ D.M ∧ D.Reached P i j ∧ (i < D.M → ¬ D.Splits P i j)

variable {D P}
end Levels
end Selberg.Interpolation
