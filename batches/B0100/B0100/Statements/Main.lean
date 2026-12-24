module

public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.Solvable
public import Mathlib.RepresentationTheory.Intertwining

@[expose] public section

namespace B0100

def IntegrallyEquivalent {G : Type} [Group G] (H₁ H₂ : Subgroup G) : Prop :=
  Nonempty ((Representation.ofMulAction ℤ G (G ⧸ H₁)).Equiv
    (Representation.ofMulAction ℤ G (G ⧸ H₂)))

def SolvablyEquivalent {G : Type} [Group G] (H₁ H₂ : Subgroup G) : Prop :=
  ∀ K : Subgroup G, Group.IsSolvable K →
    ∃ e : G ⧸ H₁ ≃ G ⧸ H₂, ∀ k ∈ K, ∀ z : G ⧸ H₁, e (k • z) = k • e z

namespace Statements

/-- R0233 Integrally and solvably equivalent core-free subgroups need not be isomorphic: there are N
  and subgroups H₁, H₂ of the symmetric group S_N that are not isomorphic, have trivial normal
  cores, and are integrally and solvably equivalent -/
def CoreFreeEquivalentNonIsomorphic : Prop :=
  ∃ (N : ℕ) (H₁ H₂ : Subgroup (Equiv.Perm (Fin N))),
    IsEmpty (H₁ ≃* H₂) ∧ H₁.normalCore = ⊥ ∧ H₂.normalCore = ⊥ ∧
    IntegrallyEquivalent H₁ H₂ ∧ SolvablyEquivalent H₁ H₂

end Statements

end B0100
