module

public import B0058.Statements.Main
public import Mathlib.Algebra.Group.Subgroup.Basic

@[expose] public section

namespace B0063

open B0058

namespace CubeStructure

def filtered {A : Type*} [AddCommGroup A] (G : ℕ → AddSubgroup A) : CubeStructure A where
  cube n := {c | ∃ a : Finset (Fin n) → A, (∀ S, a S ∈ G S.card) ∧
    ∀ v, c v = ∑ S, if ∀ i ∈ S, v i = 1 then a S else 0}

def IsIsomorphism {X Y : Type*} (S : CubeStructure X) (T : CubeStructure Y) (e : X ≃ Y) :
    Prop :=
  S.IsMorphism T e ∧ T.IsMorphism S e.symm

end CubeStructure

def IsFiltration {A : Type*} [AddCommGroup A] (G : ℕ → AddSubgroup A) : Prop :=
  G 0 = ⊤ ∧ G 1 = ⊤ ∧ ∀ i, G (i + 1) ≤ G i

def IsHomogeneousFiltration {A : Type*} [AddCommGroup A] (p : ℕ) (G : ℕ → AddSubgroup A) :
    Prop :=
  ∀ i, ∀ a ∈ G i, p • a ∈ G (i + p - 1)

namespace Statements

universe u

/-- R0133 Finite p-homogeneous nilspaces of step at most p + 1 are abelian group nilspaces: for
  every prime p and every k ≤ p + 1, every non-empty finite p-homogeneous k-step nilspace is
  isomorphic to the group nilspace of an abelian group with a p-homogeneous filtration of degree at
  most k -/
def HomogeneousNilspacesOfStepAtMostPrimeSucc : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (k : ℕ), k ≤ p + 1 → ∀ (X : Type u) [Finite X] [Nonempty X]
    (N : Nilspace X), N.IsStep k → N.IsHomogeneous p →
      ∃ (A : Type u) (_ : AddCommGroup A) (G : ℕ → AddSubgroup A), IsFiltration G ∧
        IsHomogeneousFiltration p G ∧ G (k + 1) = ⊥ ∧ ∃ e : X ≃ A,
          CubeStructure.IsIsomorphism N.toCubeStructure (CubeStructure.filtered G) e

/-- R0134 Finite p-homogeneous k-step nilspaces with k ≤ p + 2 are sub-abelian of order at most k:
  for every prime p and every k ≤ p + 2, every finite p-homogeneous k-step nilspace has an injective
  morphism into D_k(A) for some abelian group A -/
def SubabelianHomogeneousNilspaces : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (k : ℕ), k ≤ p + 2 → ∀ (X : Type u) [Finite X] (N : Nilspace X),
    N.IsStep k → N.IsHomogeneous p →
      ∃ (A : Type u) (_ : AddCommGroup A) (f : X → A), Function.Injective f ∧
        N.toCubeStructure.IsMorphism (CubeStructure.degree k A) f

end Statements

end B0063
