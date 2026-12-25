module

public import B0063.Statements.Main
public import B0063.Extension.Basic
public import B0063.Filtered.Product
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic

@[expose] public section

namespace B0119

open B0058 B0063

def imageCubeStructure {X Y : Type*} (f : X → Y) (S : CubeStructure X) : CubeStructure Y where
  cube n := {c | ∃ q ∈ S.cube n, c = f ∘ q}

def zmodSquareFiltration (p : ℕ) : ℕ → AddSubgroup (ZMod (p ^ 2)) :=
  fun i => if i ≤ 2 then ⊤ else if i ≤ p + 1 then AddSubgroup.zmultiples (p : ZMod (p ^ 2))
    else ⊥

def twistFiltration (p b : ℕ) : ℕ → AddSubgroup (ZMod p × ZMod (p ^ 2) × ZMod p) :=
  prodFiltration (degreeFiltration (ZMod p) b)
    (prodFiltration (zmodSquareFiltration p) (degreeFiltration (ZMod p) (p + 1 + b)))

def twistMap (p : ℕ) (q : ZMod p × ZMod (p ^ 2) × ZMod p) : ZMod p × ZMod p × ZMod p :=
  (q.1, (q.2.1.val : ZMod p), q.2.2 - q.1 * ((q.2.1.val / p : ℕ) : ZMod p))

def twistedCubes (p b : ℕ) : CubeStructure (ZMod p × ZMod p × ZMod p) :=
  imageCubeStructure (twistMap p) (CubeStructure.filtered (twistFiltration p b))

namespace Statements

universe u

/-- R0284 p-homogeneous nilspaces that are not abelian group nilspaces from step p + 2 on and not
  sub-abelian of order at most their step from step p + 3 on: for every prime p and every b ≥ 1, the
  images of the cubes of D_b(F_p) × (Z/p² filtered by Z/p² in degrees up to 2, pZ/p² in degrees 3 to
  p + 1, 0 beyond) × D_{p+1+b}(F_p) under (x, y, z) ↦ (x, y mod p, z − x⌊y/p⌋), y read in [0, p²),
  are the cubes of a p-homogeneous (p + 1 + b)-step nilspace that is not (p + b)-step and is
  isomorphic to the group nilspace of no filtered abelian group, and for b ≥ 2 it has no injective
  morphism into D_{p+1+b}(A) for any abelian group A -/
def TwistedProductNilspaces : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (b : ℕ), 1 ≤ b →
    ∃ N : Nilspace (ZMod p × ZMod p × ZMod p), N.toCubeStructure = twistedCubes p b ∧
      N.IsStep (p + 1 + b) ∧ ¬ N.IsStep (p + b) ∧ N.IsHomogeneous p ∧
      (∀ (A : Type u) [AddCommGroup A] (G : ℕ → AddSubgroup A), IsFiltration G →
        ∀ e : ZMod p × ZMod p × ZMod p ≃ A,
          ¬ CubeStructure.IsIsomorphism (twistedCubes p b) (CubeStructure.filtered G) e) ∧
      (2 ≤ b → ∀ (A : Type u) [AddCommGroup A] (f : ZMod p × ZMod p × ZMod p → A),
        (twistedCubes p b).IsMorphism (CubeStructure.degree (p + 1 + b) A) f →
          ¬ Function.Injective f)

/-- R0285 Exact steps up to which finite p-homogeneous nilspaces are abelian group nilspaces and
  sub-abelian of order at most their step: for every prime p and every k, k ≤ p + 1 if and only if
  every non-empty finite p-homogeneous k-step nilspace is isomorphic to the group nilspace of an
  abelian group with a p-homogeneous filtration of degree at most k, and k ≤ p + 2 if and only if
  every finite p-homogeneous k-step nilspace has an injective morphism into D_k(A) for some abelian
  group A -/
def HomogeneousNilspaceStepThresholds : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (k : ℕ),
    (k ≤ p + 1 ↔
      ∀ (X : Type u) [Finite X] [Nonempty X] (N : Nilspace X), N.IsStep k → N.IsHomogeneous p →
        ∃ (A : Type u) (_ : AddCommGroup A) (G : ℕ → AddSubgroup A), IsFiltration G ∧
          IsHomogeneousFiltration p G ∧ G (k + 1) = ⊥ ∧ ∃ e : X ≃ A,
            CubeStructure.IsIsomorphism N.toCubeStructure (CubeStructure.filtered G) e) ∧
    (k ≤ p + 2 ↔
      ∀ (X : Type u) [Finite X] (N : Nilspace X), N.IsStep k → N.IsHomogeneous p →
        ∃ (A : Type u) (_ : AddCommGroup A) (f : X → A), Function.Injective f ∧
          N.toCubeStructure.IsMorphism (CubeStructure.degree k A) f)

end Statements

end B0119
