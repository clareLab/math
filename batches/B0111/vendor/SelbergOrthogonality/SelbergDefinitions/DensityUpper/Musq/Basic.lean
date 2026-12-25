module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import SelbergDefinitions.Statement.Paper

@[expose] public section

noncomputable section
open Real Finset

namespace Selberg

def MeanSquare (f : Coeff) : Prop :=
  ∀ η : ℝ, 0 < η → Summable (fun n : ℕ => ‖f n‖ ^ 2 / (n : ℝ) ^ (1 + η))

end Selberg
