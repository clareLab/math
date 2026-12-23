module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace B0056

open Finset
open scoped BigOperators

noncomputable def gowersNorm {G : Type*} [AddCommGroup G] [Fintype G] (s : ℕ) (f : G → ℂ) : ℝ :=
  ‖𝔼 x : G, 𝔼 h : Fin s → G, ∏ ω : Fin s → Bool,
      (starRingEnd ℂ)^[#{i | ω i}] (f (x + ∑ i, if ω i then h i else 0))‖ ^ ((2 : ℝ) ^ s)⁻¹

end B0056
