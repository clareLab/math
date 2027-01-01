module

public import B0198.Moment.ReferencePairs

@[expose] public section

noncomputable section

namespace B0198.Moment

open B0198.Arithmetic B0198.Twists NumberField Filter Topology

def FullCountMeans : Prop :=
  ∀ (D : Datum) (d : LowDatum D), ∃ C : ℝ, ∀ᶠ X : ℕ in atTop,
    average Set.univ (fun a => (fullCount d X a : ℝ) *
      B0198.Sums.indicator (a ∈ LowGood' D X)) X ≤ C

def DetectionMass : Prop :=
  ∀ (D : Datum) (M : ℕ), ∃ C : ℝ, ∀ᶠ X : ℕ in atTop,
    mass Set.univ (fun a => Arith.Regular (enlargedSet D) (referenceFields' D) lowIntervals
      (regConst' D).1 (regConst' D).2 X a ∧ ¬ DetGood' D X a) X * bOf X ^ M ≤ C

def SmallRankOfDetection : Prop :=
  ∀ (D : Datum) (X : ℕ) (a : SquareClass D.F), DetGood' D X a → SmallRank' D X a

def RequiredChoicesMass : Prop :=
  ∀ (D : Datum) (k : ℕ), 7 ≤ k → ∀ M : ℕ, ∃ C : ℝ, ∀ᶠ X : ℕ in atTop,
    mass Set.univ (fun a => a ∈ LowGood' D X ∧
      Arith.Regular (enlargedSet D) (levelFields' D (k + 1)) (intervalList k)
        (regConstK' D k).1 (regConstK' D k).2 X a ∧ ¬ Req D k X a) X * bOf X ^ M ≤ C

end B0198.Moment
