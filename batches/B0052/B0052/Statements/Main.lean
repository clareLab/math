module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

namespace B0052.Statements

noncomputable section

def logIndex {I G : Type} [AddCommGroup G] (p : ℕ) (H : I → AddSubgroup G) (s : Finset I) : ℝ :=
  (Real.log (Nat.card G) - Real.log (Nat.card ↥(s.inf H))) / Real.log p

def IsRepresentable {I : Type} (p : ℕ) (h : Finset I → ℝ) : Prop :=
  ∃ (M : Type) (_ : AddCommGroup M) (_ : Finite M) (_ : Module (ZMod p) M)
    (U : I → Submodule (ZMod p) M), h = logIndex p fun i => (U i).toAddSubgroup

def Linearizable (p : ℕ) {I E : Type} [AddCommGroup E]
    (H : I → AddSubgroup ((Fin 3 → ZMod (p ^ 2)) × E)) : Prop :=
  ∃ (_ : Module (ZMod p) (((Fin 3 → ZMod p) × (Fin 3 → ZMod p)) × E))
    (f : (Fin 3 → ZMod (p ^ 2)) × E ≃ ((Fin 3 → ZMod p) × (Fin 3 → ZMod p)) × E)
    (U : I → Submodule (ZMod p) (((Fin 3 → ZMod p) × (Fin 3 → ZMod p)) × E)),
    ∀ i x, f x ∈ U i ↔ x ∈ H i

end

/-- R0113 Up to seven subgroups of (Z/p^2)^3 × E become F_p-subspaces under one bijection: for every
  odd prime p, every abelian group E with pE = 0 and subgroups H_i, i ∈ I, of (Z/p^2)^3 × E with |I|
  ≤ 7, (i) some bijection f : (Z/p^2)^3 × E → F_p^6 × E and F_p-subspaces U_i of F_p^6 × E have
  f(H_i) = U_i for every i; (ii) if E is finite, h(s) = log_p[(Z/p^2)^3 × E : ∩_{i∈s} H_i] is an
  F_p-representable polymatroid and log_2[(Z/p^2)^3 × E : ∩_{i∈s} H_i] = (log_2 p)·h(s) -/
def SevenSubgroupLinearization : Prop :=
  ∀ (p : ℕ) (I E : Type) [Fintype I] [AddCommGroup E], p.Prime → Odd p →
    (∀ t : E, p • t = 0) → Fintype.card I ≤ 7 →
    ∀ H : I → AddSubgroup ((Fin 3 → ZMod (p ^ 2)) × E),
      Linearizable p H ∧
        (Finite E → IsRepresentable p (logIndex p H) ∧
          logIndex 2 H = Real.logb 2 p • logIndex p H)

end B0052.Statements
