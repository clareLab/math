module

public import B0207.Statements.Main
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace B0207

open B0207 B0207.DiscreteHeisenberg Filter Statements

def SlowDistortionBlocks : Prop :=
  ∃ C₁ : ℝ, ∀ Nk : ℕ → ℕ, StrictMono Nk → ∀ Dk : ℕ → ℝ, (∀ k, 1 ≤ Dk k) →
    Tendsto Dk atTop atTop → ∃ S : FinDimBlocks,
      (∀ k N, N ≤ Nk k → BallEmbedsWith (lp S.E 2) N (C₁ * Dk k)) ∧
      ∀ D : ℝ, ∀ᶠ N in atTop, ¬ BallEmbedsWith (lp S.E 2) N D

def NoLogPowerLowerBound : Prop :=
  ∃ S : FinDimBlocks,
    (∀ (f : DiscreteHeisenberg → lp S.E 2) (D : ℝ),
      ¬ HasDistortionLE (fun g h => (wordDist g h : ℝ)) (‖·‖) Set.univ f D) ∧
    ∀ θ : ℝ, 0 < θ → ∀ᶠ N in atTop, BallEmbedsWith (lp S.E 2) N (Real.log N ^ θ)

end B0207
