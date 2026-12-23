module

public import B0047.Statements.Main
public import Mathlib.Algebra.Notation.Indicator
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank

@[expose] public section

namespace B0067

open B0047

noncomputable def uniformSuperposition {κ : Type} (C : Submodule (ZMod 3) (κ → ZMod 3)) :
    (κ → ZMod 3) → ℂ :=
  (C : Set (κ → ZMod 3)).indicator fun _ => ((Real.sqrt (Nat.card C) : ℝ) : ℂ)⁻¹

namespace Statements

/-- R0143 Ten times the boundary table of R0104 is the entropy table of a uniform superposition over
  a linear code over 𝔽₃: with H as in R0104, the inequality of R0104 is a five-party holographic
  entropy inequality, and there are 666 registers, each assigned to one of A, …, F, and a linear
  code C ⊆ 𝔽₃^666 of dimension 323 such that, for every S ⊆ {A, …, F}, the base-3 von Neumann
  entropy t(S) of the marginal on the registers assigned to S of the uniform superposition over C
  equals 10H(S), and the left side of that inequality at t is 1964 and its right side 1968 -/
def LinearCodeRealisation : Prop :=
  IsHolographicEntropyInequality (fun t => ineq5Left t - ineq5Right t) ∧
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (place : κ → Party5)
      (C : Submodule (ZMod 3) (κ → ZMod 3)),
      Fintype.card κ = 666 ∧ Module.finrank (ZMod 3) C = 323 ∧
      (∀ S : Finset Party5, entropy (q := 3) (Finset.univ.filter fun i => place i ∈ S)
        (uniformSuperposition C) / Real.log 3 = 10 * boundary5 S) ∧
      ineq5Left (fun S => entropy (q := 3) (Finset.univ.filter fun i => place i ∈ S)
        (uniformSuperposition C) / Real.log 3) = 1964 ∧
      ineq5Right (fun S => entropy (q := 3) (Finset.univ.filter fun i => place i ∈ S)
        (uniformSuperposition C) / Real.log 3) = 1968

end Statements

end B0067
