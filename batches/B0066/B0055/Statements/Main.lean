module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.Topology.Instances.AddCircle.Real

@[expose] public section

namespace B0055.Statements

open Finset

def PartitionRankLE {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V] {d : ℕ}
    (T : (Fin d → V) → K) (r : ℕ) : Prop :=
  ∃ (A : Fin r → Finset (Fin d)) (a : (j : Fin r) → (A j → V) →ₘₗ[K] K)
    (b : (j : Fin r) → (((A j)ᶜ : Finset (Fin d)) → V) →ₘₗ[K] K),
    (∀ j, (A j).Nonempty ∧ (A j)ᶜ.Nonempty) ∧
      ∀ h, T h = ∑ j, a j (fun i => h i) * b j (fun i => h i)

noncomputable def toCircle (p : ℕ) (a : ZMod p) : UnitAddCircle :=
  (((a.val : ℝ) / p : ℝ) : UnitAddCircle)

def cubeDiff {V G : Type*} [AddCommGroup V] [AddCommGroup G] {k : ℕ} (P : V → G)
    (h : Fin k → V) (x : V) : G :=
  ∑ S : Finset (Fin k), ((-1 : ℤ) ^ (k - S.card)) • P (x + ∑ i ∈ S, h i)

def IsNonclassicalPoly {V G : Type*} [AddCommGroup V] [AddCommGroup G] (d : ℕ)
    (P : V → G) : Prop :=
  ∀ (h : Fin (d + 1) → V) (x : V), cubeDiff P h x = 0

end B0055.Statements
