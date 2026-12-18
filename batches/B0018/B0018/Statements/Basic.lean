module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

namespace B0018.Statements

def window (n : ℕ) : Finset ℕ := Finset.Ioo (n ^ 2) ((n + 1) ^ 2)

def roughComposites (n m : ℕ) : Finset ℕ :=
  ((window n).filter fun x => m < x.minFac).filter fun x => ¬ x.Prime

def bandPrimes (n : ℕ) : Finset ℕ := (Finset.Ioc (n / 2) n).filter Nat.Prime

def twinStarts (n : ℕ) : Finset ℕ :=
  (Finset.Ioo n (2 * n)).filter fun q => q.Prime ∧ (q + 2).Prime

end B0018.Statements
