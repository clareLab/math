module

public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.Instances.AddCircle.Real

@[expose] public section

namespace B0075

open Finset

variable {V G : Type*} [AddCommGroup V] [AddCommGroup G] {k : ℕ}

def mixedDiff (P : V → G) (h : Fin k → V) (A : Finset (Fin k)) (x : V) : G :=
  ∑ S ∈ A.powerset, ((-1 : ℤ) ^ (A.card - S.card)) • P (x + ∑ i ∈ S, h i)

def cubeDiff (P : V → G) (h : Fin k → V) (x : V) : G := mixedDiff P h univ x

theorem cubeDiff_eq_sum (P : V → G) (h : Fin k → V) (x : V) :
    cubeDiff P h x = ∑ S : Finset (Fin k), ((-1 : ℤ) ^ (k - S.card)) • P (x + ∑ i ∈ S, h i) := by
  simp only [cubeDiff, mixedDiff, powerset_univ, card_univ, Fintype.card_fin]

def IsNonclassicalPoly (d : ℕ) (P : V → G) : Prop :=
  ∀ (h : Fin (d + 1) → V) (x : V), cubeDiff P h x = 0

end B0075
