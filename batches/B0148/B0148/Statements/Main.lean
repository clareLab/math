module

public import B0098.Statements.Main

@[expose] public section

namespace B0148.Statements

open Matrix B0098.Statements
open scoped ComplexOrder MatrixOrder

/-- R0360 Simultaneous smoothing of laminar families by one contraction within purified distance
  √(2Σ_S ε_S), sharpening R0227: with F̄ the unsquared generalized fidelity, P the purified
  distance, H_min the min-entropy in nats and H_min^{ε,Δ} the smooth min-entropy over
  subnormalized states at generalized trace distance at most ε, for every finite set Λ of parties,
  every laminar family F of subsets of Λ, all finite-dimensional spaces of the parties, every
  subnormalized state ρ and all reals ε_S ≥ 0 (S ∈ F), put s = Σ_{S∈F} ε_S. There is a matrix
  N with N†N ≤ 1 such that σ = NρN† satisfies F̄(ρ, σ) ≥ 1 − s, P(ρ, σ) ≤ √(2s), P(ρ, σ)² ≤
  s(2 − s) if s ≤ 1, and H_min(σ_S) ≥ H_min^{ε_S,Δ}(ρ_S) for all S ∈ F -/
def LaminarSmoothingSumBound : Prop :=
  ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ] (F : Finset (Finset Λ)), Laminar F →
    ∀ (X : Λ → Type) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
      (ρ : Matrix (Cfg X) (Cfg X) ℂ), Subnormalised ρ →
      ∀ ε : Finset Λ → ℝ, (∀ S ∈ F, 0 ≤ ε S) →
      ∃ N : Matrix (Cfg X) (Cfg X) ℂ, (1 - Nᴴ * N).PosSemidef ∧
        1 - ∑ S ∈ F, ε S ≤ fidelity ρ (N * ρ * Nᴴ) ∧
        purifiedDistance ρ (N * ρ * Nᴴ) ≤ Real.sqrt (2 * ∑ S ∈ F, ε S) ∧
        (∑ S ∈ F, ε S ≤ 1 → purifiedDistance ρ (N * ρ * Nᴴ) ^ 2 ≤
          (∑ S ∈ F, ε S) * (2 - ∑ S ∈ F, ε S)) ∧
        ∀ S ∈ F, smoothMinEntropyTrace (ε S) (marginal X S ρ) ≤
          minEntropy (marginal X S (N * ρ * Nᴴ))

/-- R0361 Simultaneous smoothing of cross-free families with input and output of rank at most one
  within purified distance √(2Σ_S ε_S), sharpening R0228: with F̄, P, H_min and H_min^{ε,Δ} as
  in R0360, for every finite set Λ of parties, every cross-free family F of subsets of Λ, all
  finite-dimensional spaces of the parties, every vector ψ with ‖ψ‖ ≤ 1 and all reals ε_S ≥ 0
  (S ∈ F), put ρ = ψψ† and s = Σ_{S∈F} ε_S. There is a vector φ with ‖φ‖ ≤ ‖ψ‖ such that
  σ = φφ† satisfies F̄(ρ, σ) ≥ 1 − s, P(ρ, σ) ≤ √(2s), P(ρ, σ)² ≤ s(2 − s) if s ≤ 1, and
  H_min(σ_S) ≥ H_min^{ε_S,Δ}(ρ_S) for all S ∈ F -/
def PureSmoothingSumBound : Prop :=
  ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ] (F : Finset (Finset Λ)),
    (∀ S ∈ F, ∀ T ∈ F, ¬ Crossing S T) →
    ∀ (X : Λ → Type) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
      (ψ : Cfg X → ℂ), (star ψ ⬝ᵥ ψ).re ≤ 1 →
      ∀ ε : Finset Λ → ℝ, (∀ S ∈ F, 0 ≤ ε S) →
      ∃ φ : Cfg X → ℂ, (star φ ⬝ᵥ φ).re ≤ (star ψ ⬝ᵥ ψ).re ∧
        1 - ∑ S ∈ F, ε S ≤ fidelity (vecMulVec ψ (star ψ)) (vecMulVec φ (star φ)) ∧
        purifiedDistance (vecMulVec ψ (star ψ)) (vecMulVec φ (star φ)) ≤
          Real.sqrt (2 * ∑ S ∈ F, ε S) ∧
        (∑ S ∈ F, ε S ≤ 1 →
          purifiedDistance (vecMulVec ψ (star ψ)) (vecMulVec φ (star φ)) ^ 2 ≤
            (∑ S ∈ F, ε S) * (2 - ∑ S ∈ F, ε S)) ∧
        ∀ S ∈ F, smoothMinEntropyTrace (ε S) (marginal X S (vecMulVec ψ (star ψ))) ≤
          minEntropy (marginal X S (vecMulVec φ (star φ)))

abbrev Symbol (k M : ℕ) : Type := Option (Option (Fin k) × Fin M)

def singletons (k : ℕ) : Finset (Finset (Option (Fin k))) :=
  Finset.univ.image fun i : Fin k => ({some i} : Finset (Option (Fin k)))

/-- R0362 The √(kε) order in R0360 and R0361 is optimal even for k singleton marginals: with P,
  H_min and H_min^{ε,Δ} as in R0360, for all integers k, M ≥ 1 and all reals ε ≥ 0 with kε ≤ 1,
  take k + 1 parties with a common alphabet of (k + 1)M + 1 letters. The family F of singletons
  of the first k parties is laminar, is cross-free and has k members, and there is a unit vector
  ψ such that, for ρ = ψψ†, every subnormalized state σ with H_min(σ_S) ≥ H_min^{ε,Δ}(ρ_S) for
  all S ∈ F satisfies P(ρ, σ)² ≥ (k + 1)ε − kε² − 2k/√M -/
def SmoothingDistanceLowerBound : Prop :=
  ∀ k M : ℕ, 0 < k → 0 < M → ∀ ε : ℝ, 0 ≤ ε → (k : ℝ) * ε ≤ 1 →
    Laminar (singletons k) ∧ (∀ S ∈ singletons k, ∀ T ∈ singletons k, ¬ Crossing S T) ∧
    (singletons k).card = k ∧
    ∃ ψ : Cfg (fun _ : Option (Fin k) => Symbol k M) → ℂ, (star ψ ⬝ᵥ ψ).re = 1 ∧
      ∀ σ : Matrix (Cfg fun _ : Option (Fin k) => Symbol k M)
          (Cfg fun _ : Option (Fin k) => Symbol k M) ℂ, Subnormalised σ →
        (∀ S ∈ singletons k,
          smoothMinEntropyTrace ε (marginal (fun _ => Symbol k M) S (vecMulVec ψ (star ψ))) ≤
            minEntropy (marginal (fun _ => Symbol k M) S σ)) →
        ((k : ℝ) + 1) * ε - k * ε ^ 2 - 2 * k / Real.sqrt M ≤
          purifiedDistance (vecMulVec ψ (star ψ)) σ ^ 2

end B0148.Statements
