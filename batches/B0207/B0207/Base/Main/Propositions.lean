module

public import B0207.Base.Statements.Main

@[expose] public section

namespace B0207

open MeasureTheory Filter Topology

namespace Statements

open DiscreteHeisenberg

def HeisenbergBallsDualDistortion : Prop :=
  ∀ D : ℝ, ∃ N : ℕ, ∀ (A : Type) [NonUnitalCStarAlgebra A]
    (f : DiscreteHeisenberg → StrongDual ℂ A),
    ¬ HasDistortionLE (fun g h => (wordDist g h : ℝ)) (‖·‖) (wordBall N) f D

end Statements

end B0207
