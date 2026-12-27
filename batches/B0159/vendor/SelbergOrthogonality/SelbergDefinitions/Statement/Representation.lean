module

public import SelbergDefinitions.Statement.Langlands
public import Mathlib.LinearAlgebra.Matrix.Block

@[expose] public section

noncomputable section

open Matrix Finset
open scoped ContDiff

namespace Selberg

variable {n : ℕ}

def realSlots (A : List WeilBlock) : List ℕ :=
  A.flatMap fun b => match b with
    | .one _ e => [e.toNat]
    | .two k _ => [0,k]

def realWeight (A : List WeilBlock) (j : ℕ) : ℕ := (realSlots A)[j]?.getD 0

abbrev OrthogonalElement (n : ℕ) := {k : GL (Fin n) ℝ // IsOrthogonal k}

open Classical in
def SmoothFinite (φ : AdelicGL n → ℂ) : Prop :=
  (∀ h : GL (Fin n) FiniteAdeles,
    ContDiffOn ℝ ∞ (fun M : Fin n → Fin n → ℝ =>
      if hM : IsUnit (Matrix.of M) then φ (hM.unit, h) else 0) {M | IsUnit (Matrix.of M)}) ∧
  (∃ U : Subgroup (GL (Fin n) FiniteAdeles),
    IsOpen (U : Set (GL (Fin n) FiniteAdeles)) ∧ ∀ h ∈ U, rightFinite h φ = φ) ∧
  FiniteDimensional ℂ
    (Submodule.span ℂ {ψ | ∃ k : GL (Fin n) ℝ, IsOrthogonal k ∧ ψ = rightReal k φ})

def FiniteMultiplicity (V : Submodule ℂ (AdelicGL n → ℂ)) : Prop :=
  ∀ U : Subgroup (GL (Fin n) FiniteAdeles), IsOpen (U : Set (GL (Fin n) FiniteAdeles)) →
  ∀ E : Submodule ℂ (OrthogonalElement n → ℂ), FiniteDimensional ℂ E →
    ∃ B : Submodule ℂ (AdelicGL n → ℂ), FiniteDimensional ℂ B ∧
      ∀ φ ∈ V, (∀ u ∈ U, rightFinite u φ = φ) →
        (∀ g : AdelicGL n, (fun k : OrthogonalElement n => rightReal k.val φ g) ∈ E) → φ ∈ B

structure AdmissibleRepresentation (n : ℕ) where
  V : Submodule ℂ (AdelicGL n → ℂ)
  W : Submodule ℂ (AdelicGL n → ℂ)
  smooth : ∀ φ ∈ V, SmoothFinite φ
  admissible : FiniteMultiplicity V
  stableV : IsStable V
  stableW : IsStable W
  proper : W < V
  irreducible : ∀ U : Submodule ℂ (AdelicGL n → ℂ), IsStable U → W ≤ U → U ≤ V → U = W ∨ U = V

namespace AdmissibleRepresentation

def TrivialCentralCharacter (π : AdmissibleRepresentation n) : Prop :=
  ∀ (z : ℝˣ) (w : FiniteAdelesˣ) (x : GL (Fin n) ℝ) (y : GL (Fin n) FiniteAdeles),
    (x : Matrix (Fin n) (Fin n) ℝ) = Matrix.scalar _ (z : ℝ) →
    (y : Matrix (Fin n) (Fin n) FiniteAdeles) = Matrix.scalar _ (w : FiniteAdeles) →
    ∀ φ ∈ π.V, (fun g : AdelicGL n => φ (g.1 * x, g.2 * y)) - φ ∈ π.W

end AdmissibleRepresentation

end Selberg
