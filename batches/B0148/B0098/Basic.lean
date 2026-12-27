module

public import B0098.Statements.Main

@[expose] public section

namespace B0098

open Matrix Filter Topology Statements
open scoped ComplexOrder MatrixOrder

noncomputable def smoothMinEntropyNormalised {ι : Type} [Fintype ι] [DecidableEq ι] (ε : ℝ)
    (ρ : Matrix ι ι ℂ) : EReal :=
  ⨆ (τ : Matrix ι ι ℂ) (_ : τ.PosSemidef ∧ τ.trace.re = 1 ∧ purifiedDistance ρ τ ≤ ε),
    minEntropy τ

def LaminarIffSmoothing : Prop :=
  ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ] (F : Finset (Finset Λ)),
    SimultaneousSmoothing Λ F ↔ Laminar F

def CrossFreeIffPureSmoothing : Prop :=
  ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ] (F : Finset (Finset Λ)),
    SimultaneousSmoothingPure Λ F ↔ ∀ S ∈ F, ∀ T ∈ F, ¬ Crossing S T

def LaminarSmoothingBound : Prop :=
  ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ] (F : Finset (Finset Λ)), Laminar F →
    ∀ (X : Λ → Type) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
      (ρ : Matrix (Cfg X) (Cfg X) ℂ), Subnormalised ρ → ∀ ε : ℝ, 0 < ε →
      ∃ N : Matrix (Cfg X) (Cfg X) ℂ, (1 - Nᴴ * N).PosSemidef ∧
        purifiedDistance ρ (N * ρ * Nᴴ) ≤ F.card * Real.sqrt (2 * ε) ∧
        ∀ S ∈ F, smoothMinEntropyTrace ε (marginal X S ρ) ≤
          minEntropy (marginal X S (N * ρ * Nᴴ))

def PureSmoothingBound : Prop :=
  ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ] (F : Finset (Finset Λ)),
    (∀ S ∈ F, ∀ T ∈ F, ¬ Crossing S T) →
    ∀ (X : Λ → Type) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
      (ψ : Cfg X → ℂ), (star ψ ⬝ᵥ ψ).re ≤ 1 → ∀ ε : ℝ, 0 < ε →
      ∃ φ : Cfg X → ℂ, (star φ ⬝ᵥ φ).re ≤ (star ψ ⬝ᵥ ψ).re ∧
        purifiedDistance (vecMulVec ψ (star ψ)) (vecMulVec φ (star φ)) ≤
          F.card * Real.sqrt (2 * ε) ∧
        ∀ S ∈ F, smoothMinEntropyTrace ε (marginal X S (vecMulVec ψ (star ψ))) ≤
          minEntropy (marginal X S (vecMulVec φ (star φ)))

def FidelityBounds : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (ρ σ : Matrix ι ι ℂ), Subnormalised ρ →
    Subnormalised σ → 0 ≤ fidelity ρ σ ∧ fidelity ρ σ ≤ 1

def DistanceComparison : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (ρ σ : Matrix ι ι ℂ), Subnormalised ρ →
    Subnormalised σ →
    traceDistance ρ σ ≤ purifiedDistance ρ σ ∧
      purifiedDistance ρ σ ≤ Real.sqrt (2 * traceDistance ρ σ) ∧
      1 - fidelity ρ σ ≤ traceDistance ρ σ

def KrausMonotonicity : Prop :=
  ∀ (ι κ μ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ]
    (K : μ → Matrix κ ι ℂ), (1 - ∑ m, (K m)ᴴ * K m).PosSemidef →
    ∀ ρ σ : Matrix ι ι ℂ, Subnormalised ρ → Subnormalised σ →
      traceDistance (∑ m, K m * ρ * (K m)ᴴ) (∑ m, K m * σ * (K m)ᴴ) ≤ traceDistance ρ σ ∧
        fidelity ρ σ ≤ fidelity (∑ m, K m * ρ * (K m)ᴴ) (∑ m, K m * σ * (K m)ᴴ) ∧
        purifiedDistance (∑ m, K m * ρ * (K m)ᴴ) (∑ m, K m * σ * (K m)ᴴ) ≤
          purifiedDistance ρ σ

def ampliationMap {ι κ : Type} (k : ℕ) (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ)
    (Y : Matrix (Fin k × ι) (Fin k × ι) ℂ) : Matrix (Fin k × κ) (Fin k × κ) ℂ :=
  fun p q => Φ (fun i j => Y (p.1, i) (q.1, j)) p.2 q.2

def CPMonotonicity : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ),
    (∀ (k : ℕ) (Y : Matrix (Fin k × ι) (Fin k × ι) ℂ), Y.PosSemidef →
      (ampliationMap k Φ Y).PosSemidef) →
    (∀ Y : Matrix ι ι ℂ, Y.PosSemidef → (Φ Y).trace.re ≤ Y.trace.re) →
    ∀ ρ σ : Matrix ι ι ℂ, Subnormalised ρ → Subnormalised σ →
      traceDistance (Φ ρ) (Φ σ) ≤ traceDistance ρ σ ∧
        purifiedDistance (Φ ρ) (Φ σ) ≤ purifiedDistance ρ σ

def SmoothingBallInclusion : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (ε : ℝ) (ρ : Matrix ι ι ℂ), Subnormalised ρ →
    smoothMinEntropy ε ρ ≤ smoothMinEntropyTrace ε ρ

def SmoothingOperatorForm : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (ε : ℝ) (ρ σ : Matrix ι ι ℂ), Subnormalised ρ →
    σ.PosSemidef →
    (smoothMinEntropy ε ρ ≤ minEntropy σ ↔
      ∀ τ : Matrix ι ι ℂ, Subnormalised τ → purifiedDistance ρ τ ≤ ε →
        ∀ c : ℝ, (c • (1 : Matrix ι ι ℂ) - τ).PosSemidef → (c • (1 : Matrix ι ι ℂ) - σ).PosSemidef)

def LamMaxLoewner : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] (M : Matrix ι ι ℂ) (l : ℝ),
    M.PosSemidef → (lamMax M ≤ l ↔ (l • (1 : Matrix ι ι ℂ) - M).PosSemidef)

noncomputable def minEntropyBase {ι : Type} [Fintype ι] [DecidableEq ι] (b : ℝ)
    (M : Matrix ι ι ℂ) : EReal :=
  if lamMax M ≤ 0 then ⊤ else ((-Real.logb b (lamMax M) : ℝ) : EReal)

noncomputable def smoothMinEntropyBase {ι : Type} [Fintype ι] [DecidableEq ι] (b ε : ℝ)
    (ρ : Matrix ι ι ℂ) : EReal :=
  ⨆ (τ : Matrix ι ι ℂ) (_ : Subnormalised τ ∧ purifiedDistance ρ τ ≤ ε), minEntropyBase b τ

def BaseIndependence : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (ε b : ℝ) (ρ σ : Matrix ι ι ℂ), 1 < b →
    (smoothMinEntropyBase b ε ρ ≤ minEntropyBase b σ ↔ smoothMinEntropy ε ρ ≤ minEntropy σ)

def SmoothingAttained : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (ε : ℝ) (ρ : Matrix ι ι ℂ), Subnormalised ρ →
    0 ≤ ε → ∃ τ : Matrix ι ι ℂ, Subnormalised τ ∧ purifiedDistance ρ τ ≤ ε ∧
      smoothMinEntropy ε ρ = minEntropy τ

end B0098
