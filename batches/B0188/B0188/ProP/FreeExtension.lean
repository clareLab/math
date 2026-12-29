module

public import B0183.ProP.Approximation
public import Mathlib.NumberTheory.Padics.PadicIntegers

@[expose] public section

open B0183

namespace B0188

universe u

def TopologicallyGeneratedByFiniteSet (G : Type u) [Group G] [TopologicalSpace G] : Prop :=
  ∃ S : Finset G, Dense (Subgroup.closure (S : Set G) : Set G)

def TorsionFreeGroup (G : Type u) [Group G] : Prop :=
  ∀ g : G, ∀ n : ℕ, 0 < n → g ^ n = 1 → g = 1

def HasCountableFreeBasis (p : ℕ) (G : Type u) [Group G] [TopologicalSpace G] : Prop :=
  ∃ (X : Type) (_ : Countable X), Nonempty (FreeProPBasis p G X)

def FreeByPadicIntegers (p : ℕ) [Fact p.Prime] (G : Type u) [Group G] [TopologicalSpace G] : Prop :=
  ∃ f : G →* Multiplicative ℤ_[p], Continuous f ∧ Function.Surjective f ∧
    HasCountableFreeBasis p f.ker

def VirtuallyFreeByPadicIntegers (p : ℕ) [Fact p.Prime] (G : Type u)
    [Group G] [TopologicalSpace G] : Prop :=
  ∃ L : OpenSubgroup G, FreeByPadicIntegers p L

end B0188
