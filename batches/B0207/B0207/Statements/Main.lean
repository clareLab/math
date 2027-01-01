module

public import B0207.Base.Statements.Main
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Module.DoubleDual

@[expose] public section

namespace B0207.Statements

open B0207 B0207.DiscreteHeisenberg Filter

structure FinDimBlocks where
  E : ℕ → Type
  normedAddCommGroup : ∀ k, NormedAddCommGroup (E k)
  normedSpace : ∀ k, NormedSpace ℝ (E k)
  finiteDimensional : ∀ k, FiniteDimensional ℝ (E k)

attribute [instance] FinDimBlocks.normedAddCommGroup FinDimBlocks.normedSpace
  FinDimBlocks.finiteDimensional

def BallEmbedsWith (X : Type*) [NormedAddCommGroup X] (N : ℕ) (D : ℝ) : Prop :=
  ∃ f : DiscreteHeisenberg → X,
    HasDistortionLE (fun g h => (wordDist g h : ℝ)) (‖·‖) (wordBall N) f D

/-- R0565 Arbitrarily slow divergence of Heisenberg word-ball distortion: let B_N be the closed ball
  of radius N ∈ ℕ about 1 in the integral Heisenberg group UT₃(ℤ) with the left-invariant word
  metric for I + E₁₂, I + E₂₃ and their inverses. For every ω : ℕ → ℝ tending to +∞ there is a
  separable reflexive ℓ₂-sum X of a sequence of finite-dimensional real normed spaces such that for
  each real D and all sufficiently large N no bi-Lipschitz embedding B_N → X has distortion at most
  D, and for all sufficiently large N some bi-Lipschitz embedding B_N → X has distortion at most
  ω(N) -/
def ArbitrarilySlowHeisenbergDistortion : Prop :=
  ∀ ω : ℕ → ℝ, Tendsto ω atTop atTop →
    ∃ S : FinDimBlocks,
      TopologicalSpace.SeparableSpace (lp S.E 2) ∧
      Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (lp S.E 2)) ∧
      (∀ D : ℝ, ∀ᶠ N in atTop, ¬ BallEmbedsWith (lp S.E 2) N D) ∧
      ∀ᶠ N in atTop, BallEmbedsWith (lp S.E 2) N (ω N)

end B0207.Statements
