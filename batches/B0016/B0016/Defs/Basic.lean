module

public import B0016.Statements.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

@[expose] public section

namespace B0016.Statements

def serBits (w : Word) : List ℕ := w.length :: w.map bitNat

noncomputable def outProb (A : Approximator) (N : ℕ) (G : CNF) (y : Fin N → Bool) : ℝ :=
  ((Finset.univ.filter (fun c : Fin (coinLen A N G) → Bool =>
    A.out N G (List.ofFn c) = y)).card : ℝ) / 2 ^ coinLen A N G

noncomputable def entropy {α : Type} [Fintype α] (p : α → ℝ) : ℝ :=
  ∑ a, Real.negMulLog (p a) / Real.log 2

end B0016.Statements
