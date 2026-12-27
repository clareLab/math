module

public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.GroupTheory.Perm.Cycle.Basic

@[expose] public section

open Finset

namespace B0144.Statements

section

variable {V W : Type*} [Fintype V] [Fintype W]

noncomputable def costPerm (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj]
    [DecidableRel H.Adj] (φ : V ≃ W) : ℝ :=
  ∑ v, ∑ v', |G.adjMatrix ℝ v v' - H.adjMatrix ℝ (φ v) (φ v')|

noncomputable def deltaEd (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj]
    [DecidableRel H.Adj] : ℝ :=
  (⨅ φ : V ≃ W, costPerm G H φ) / (Fintype.card V : ℝ) ^ 2

noncomputable def costOT (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj]
    [DecidableRel H.Adj] (Q : Matrix V W ℝ) : ℝ :=
  ∑ v, ∑ v', ∑ w, ∑ w', |G.adjMatrix ℝ v v' - H.adjMatrix ℝ w w'| * Q v w * Q v' w'

noncomputable def halfIntegralCoupling [DecidableEq W] (σ τ : V ≃ W) : Matrix V W ℝ :=
  fun v w => ((if w = σ v then 1 else 0) + (if w = τ v then 1 else 0)) /
    (2 * (Fintype.card V : ℝ))

end

noncomputable def boundedCycleConstant : Fin 9 → ℝ :=
  ![1, 1, 1, 5 / 4, 4 / 3, 7 / 5, 19 / 13, 31 / 21, 3 / 2]

def IsBoundForSeparatedCycles (L : ℕ) (c : ℝ) : Prop :=
  ∀ (V W : Type) [Fintype V] [Fintype W] [DecidableEq W] (G : SimpleGraph V)
    (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj] (σ τ : V ≃ W),
    (∀ v, Function.minimalPeriod (τ.trans σ.symm) v ≤ L) →
    (∀ v v', ¬ Equiv.Perm.SameCycle (τ.trans σ.symm) v v' →
      3 ≤ Function.minimalPeriod (τ.trans σ.symm) v →
      3 ≤ Function.minimalPeriod (τ.trans σ.symm) v' →
      ∀ w ∈ ({σ v, τ v} : Finset W), ∀ w' ∈ ({σ v', τ v'} : Finset W),
        (G.Adj v v' ↔ H.Adj w w')) →
    deltaEd G H ≤ c * costOT G H (halfIntegralCoupling σ τ)

/-- R0352 Edit distance is at most 2 − 2/(1 + √(6L)) times the optimal-transport cost of the
  half-integral coupling of two bijections whose quotient has cycles of length at most L: for simple
  graphs G and H on N vertices each with adjacency matrices A_G and A_H, δ_ed(G, H) is the minimum
  over bijections π of Σ_{v, v′} |A_G(v, v′) − A_H(πv, πv′)|/N²; for bijections σ and τ from V(G) to
  V(H) let Q = (P_σ + P_τ)/(2N), with P_σ and P_τ their permutation matrices; then for every natural
  number L such that every cycle of σ⁻¹τ has length at most L, δ_ed(G, H) ≤ (2 − 2/(1 + √(6L)))
  Σ_{v, v′, w, w′} |A_G(v, v′) − A_H(w, w′)| Q(v, w) Q(v′, w′) -/
def SqrtCycleLengthBound : Prop :=
  ∀ (V W : Type) [Fintype V] [Fintype W] [DecidableEq W] (G : SimpleGraph V)
    (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj] (σ τ : V ≃ W) (L : ℕ),
    (∀ v, Function.minimalPeriod (τ.trans σ.symm) v ≤ L) →
    deltaEd G H ≤ (2 - 2 / (1 + Real.sqrt (6 * L))) * costOT G H (halfIntegralCoupling σ τ)

/-- R0353 Edit distance is at most 3/2 times the optimal-transport cost of the half-integral
  coupling of two bijections whose quotient has cycles of length at most 8: for simple graphs G and
  H on N vertices each with adjacency matrices A_G and A_H, δ_ed(G, H) is the minimum over
  bijections π of Σ_{v, v′} |A_G(v, v′) − A_H(πv, πv′)|/N²; let c_0 = c_1 = c_2 = 1, c_3 = 5/4, c_4
  = 4/3, c_5 = 7/5, c_6 = 19/13, c_7 = 31/21 and c_8 = 3/2; for bijections σ and τ from V(G) to V(H)
  let Q = (P_σ + P_τ)/(2N), with P_σ and P_τ their permutation matrices; then for every L ≤ 8 such
  that every cycle of σ⁻¹τ has length at most L, δ_ed(G, H) ≤ c_L Σ_{v, v′, w, w′} |A_G(v, v′) −
  A_H(w, w′)| Q(v, w) Q(v′, w′) -/
def BoundedCycleLengths : Prop :=
  ∀ (V W : Type) [Fintype V] [Fintype W] [DecidableEq W] (G : SimpleGraph V)
    (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj] (σ τ : V ≃ W) (L : Fin 9),
    (∀ v, Function.minimalPeriod (τ.trans σ.symm) v ≤ L) →
    deltaEd G H ≤ boundedCycleConstant L * costOT G H (halfIntegralCoupling σ τ)

/-- R0354 Optimal constants 6/5 and 5/4 for half-integral couplings whose quotient has cycles of
  length at most 3 and 4 when the graphs agree between distinct cycles of length at least 3: for
  simple graphs G and H on N vertices each with adjacency matrices A_G and A_H, δ_ed(G, H) is the
  minimum over bijections π of Σ_{v, v′} |A_G(v, v′) − A_H(πv, πv′)|/N²; for bijections σ and τ from
  V(G) to V(H) let Q = (P_σ + P_τ)/(2N), with P_σ and P_τ their permutation matrices; then for L = 3
  and L = 4 the least c such that δ_ed(G, H) ≤ c Σ_{v, v′, w, w′} |A_G(v, v′) − A_H(w, w′)| Q(v, w)
  Q(v′, w′) for all G, H, σ and τ such that every cycle of σ⁻¹τ has length at most L and A_G(v, v′)
  = A_H(w, w′) for all v and v′ in distinct cycles of σ⁻¹τ of length at least 3, w ∈ {σv, τv} and w′
  ∈ {σv′, τv′} is 6/5 and 5/4 respectively -/
def SeparatedShortCycleConstants : Prop :=
  IsLeast {c : ℝ | IsBoundForSeparatedCycles 3 c} (6 / 5) ∧
    IsLeast {c : ℝ | IsBoundForSeparatedCycles 4 c} (5 / 4)

end B0144.Statements
