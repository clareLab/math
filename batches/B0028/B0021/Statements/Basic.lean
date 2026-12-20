module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.ENNReal.Inv
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Logic.Equiv.Defs

@[expose] public section

namespace B0021.Statements

open Finset

universe u v w

abbrev Tensor (ι : Type u) (K : Type v) : Type (max u v) := (Fin 4 → ι) → K

section

variable {ι : Type u} {κ : Type w} {K : Type v}

def Restricts [CommSemiring K] [Fintype ι] (S : Tensor ι K) (T : Tensor κ K) : Prop :=
  ∃ A : Fin 4 → κ → ι → K, ∀ y, T y = ∑ x, (∏ i, A i (y i) (x i)) * S x

def tensorPower [CommMonoid K] (S : Tensor ι K) (m : ℕ) : Tensor (Fin m → ι) K :=
  fun x => ∏ k, S fun i => x i k

def relabel (π : Equiv.Perm (Fin 4)) (S : Tensor ι K) : Tensor ι K :=
  fun x => S (x ∘ π)

def GroupedEquivalent (c : Fin 4 → Fin 4) (S T : Tensor ι K) : Prop :=
  ∃ σ : (b : Fin 4) → ({i // c i = b} → ι) ≃ ({i // c i = b} → ι),
    ∀ x, T x = S fun i => σ (c i) (fun j => x j.1) ⟨i, rfl⟩

def castTensor (K : Type v) [NatCast K] (S : Tensor ι ℕ) : Tensor ι K :=
  fun x => ((S x : ℕ) : K)

noncomputable def conversionRate [CommSemiring K] [Fintype ι] (S : Tensor ι K)
    (T : Tensor κ K) : ENNReal :=
  ⨆ (m : ℕ) (h : ℕ) (_ : 0 < m) (_ : Restricts (tensorPower S m) (tensorPower T h)),
    (h : ENNReal) / (m : ENNReal)

end

end B0021.Statements
