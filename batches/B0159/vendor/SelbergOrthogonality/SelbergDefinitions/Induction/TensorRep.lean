module

public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import SelbergDefinitions.Automorphic.Arch.CasK
public import SelbergDefinitions.Induction.PadicGlobal
public import SelbergDefinitions.Induction.SmoothDual

@[expose] public section

noncomputable section
open Finset Matrix Filter Topology
open scoped TensorProduct ContDiff
open Selberg.Automorphic Selberg.Automorphic.Cusp Selberg.Automorphic.Reduce
  Selberg.Automorphic.Measure Selberg.Automorphic.Arch Selberg.Automorphic.RS
  Selberg.Automorphic.Local

namespace Selberg.Induction
variable {n : ℕ}
section PureTensorAndEquiv

def tensorSubmodule (M₀ : Submodule ℂ (GL (Fin n) ℝ → ℂ))
    (Pf : Submodule ℂ (GL (Fin n) FiniteAdeles → ℂ)) : Submodule ℂ (AdelicGL n → ℂ) :=
  Submodule.span ℂ {F | ∃ f ∈ M₀, ∃ φ ∈ Pf, F = fun g => f g.1 * φ g.2}

end PureTensorAndEquiv
section StabilitySmoothAdmissible

def ArchModStable (M₀ : Submodule ℂ (GL (Fin n) ℝ → ℂ)) : Prop :=
  (∀ f ∈ M₀, ∀ k : GL (Fin n) ℝ, IsOrthogonal k → rTr k f ∈ M₀) ∧
  (∀ f ∈ M₀, ∀ X : Matrix (Fin n) (Fin n) ℝ, Arch.R X f ∈ M₀)

def ArchIrred (M₀ : Submodule ℂ (GL (Fin n) ℝ → ℂ)) : Prop :=
  M₀ ≠ ⊥ ∧ ∀ U : Submodule ℂ (GL (Fin n) ℝ → ℂ), ArchModStable U → U ≤ M₀ → U = ⊥ ∨ U = M₀

end StabilitySmoothAdmissible
end Selberg.Induction
