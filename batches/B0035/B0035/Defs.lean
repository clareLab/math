module

public import B0035.Statements.Main
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix

@[expose] public section

open Finset

namespace B0035
open Statements

noncomputable section

def fZ (n a : ℕ) (t : ℤ) : ℤ := t / n - (t - a) / n

def fV (n a : ℕ) (x : ZMod n) : ℤ := fZ n a x.val

def abar (n a : ℕ) (i j : ZMod n) : ℤ := fV n a (i + j + 1)

def bbar (n a : ℕ) (u v : ZMod n) : ℤ := fV n a (u + v)

def aadj (n a : ℕ) (i j : ZMod n) : ℤ := if i = j then 0 else abar n a i j

def badj (n a : ℕ) (u v : ZMod n) : ℤ := if u = v then 0 else bbar n a u v

def cost (n a : ℕ) [NeZero n] (Q : Matrix (ZMod n) (ZMod n) ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ u, ∑ v, Q i u * Q j v * |(aadj n a i j : ℝ) - badj n a u v|

def costBar (n a : ℕ) [NeZero n] (Q : Matrix (ZMod n) (ZMod n) ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ u, ∑ v, Q i u * Q j v * |(abar n a i j : ℝ) - bbar n a u v|

def IsBInt (n : ℕ) (b : ℕ) (Q : Matrix (ZMod n) (ZMod n) ℝ) : Prop :=
  ∀ i u, ∃ k : ℤ, (b : ℝ) * Q i u = k

structure Params (n a : ℕ) : Prop where
  four_le : 4 ≤ n
  even : Even n
  odd : Odd a
  three_a : n ≤ 3 * a
  two_a : 2 * a ≤ n

def db (n a b : ℕ) [NeZero n] : ℝ :=
  ⨅ Q : {Q : Matrix (ZMod n) (ZMod n) ℝ // Q ∈ doublyStochastic ℝ (ZMod n) ∧ IsBInt n b Q},
    cost n a Q.1

def dinf (n a : ℕ) [NeZero n] : ℝ :=
  ⨅ Q : {Q : Matrix (ZMod n) (ZMod n) ℝ // Q ∈ doublyStochastic ℝ (ZMod n)}, cost n a Q.1

def ncnt (n : ℕ) (c x y : ℤ) : ℤ := (y - c) / n - (x - c) / n

def lift (n : ℕ) (x : ZMod n) : ℤ := if 2 * x.val ≤ n then x.val else (x.val : ℤ) - n

end

end B0035
