module

public import B0070.Statements.Main
public import Mathlib.Analysis.Asymptotics.Defs

@[expose] public section

namespace B0130

open MeasureTheory ProbabilityTheory Filter Topology Set Real
open scoped RealInnerProductSpace
open B0070

namespace Statements

/-- R0318 Failure of the conjectured monotonicity of normalised Borell deficits near correlation 0:
  in ℝ with H = [0, ∞), A_t = [0, t] ∪ (−∞, −t] for t > 0, deficits Δ_ρ(A) = S_ρ(H) − S_ρ(A) of
  Gaussian noise stability S_ρ, φ the standard normal density and Z a standard normal variable: for
  every t > 0, A_t is measurable of standard Gaussian measure 1/2, Δ_r(A_t)/r → 4φ(t)(φ(0) − φ(t))
  as r ↓ 0 and Δ_ρ(A_t) ≤ 4·P(Z > t) for every ρ ∈ [0, 1); for every k : ℝ → ℝ with k(r) = O(r) as r
  ↓ 0 and k(r) > 0 for all sufficiently small r > 0, every C and every ρ ∈ (0, 1) with k(ρ) ≠ 0, all
  sufficiently large t have C·Δ_ρ(A_t)/k(ρ) < Δ_r(A_t)/k(r) for all sufficiently small r > 0; in
  particular, for every k with k(ρ)/ρ → 1 as ρ ↓ 0, every δ > 0 and all sufficiently large t, ρ ↦
  Δ_ρ(A_t)/k(ρ) is not nondecreasing on (0, δ) -/
def BorellDeficitMonotonicityFailure : Prop :=
  let γ := stdGaussian (EuclideanSpace ℝ (Fin 1))
  let H := halfSpace (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0
  let A : ℝ → Set (EuclideanSpace ℝ (Fin 1)) := fun t ↦ {x | x 0 ∈ Icc 0 t ∪ Iic (-t)}
  let Δ : ℝ → ℝ → ℝ := fun ρ t ↦ noiseStability ρ H - noiseStability ρ (A t)
  let φ : ℝ → ℝ := fun z ↦ (√(2 * π))⁻¹ * exp (-z ^ 2 / 2)
  (∀ t : ℝ, 0 < t →
    MeasurableSet (A t) ∧ γ.real (A t) = 1 / 2 ∧
      Tendsto (fun r ↦ Δ r t / r) (𝓝[>] 0) (𝓝 (4 * φ t * (φ 0 - φ t))) ∧
      ∀ ρ : ℝ, 0 ≤ ρ → ρ < 1 → Δ ρ t ≤ 4 * (gaussianReal 0 1).real (Ioi t)) ∧
  (∀ k : ℝ → ℝ, (∀ᶠ r in 𝓝[>] 0, 0 < k r) → k =O[𝓝[>] 0] (fun r ↦ r) →
    ∀ C ρ : ℝ, 0 < ρ → ρ < 1 → k ρ ≠ 0 →
      ∀ᶠ t in atTop, ∀ᶠ r in 𝓝[>] 0, C * Δ ρ t / k ρ < Δ r t / k r) ∧
  ∀ k : ℝ → ℝ, Tendsto (fun ρ ↦ k ρ / ρ) (𝓝[>] 0) (𝓝 1) → ∀ δ : ℝ, 0 < δ →
    ∀ᶠ t in atTop, ¬ MonotoneOn (fun ρ ↦ Δ ρ t / k ρ) (Ioo 0 δ)

/-- R0319 Comparison of Borell deficits at two correlations with the factor √(1 + ρ − 2r): for every
  n, every measurable A ⊆ ℝⁿ, every H = {x : ⟨u, x⟩ ≥ b} with |u| = 1 of the same standard Gaussian
  measure as A and all r, ρ with 0 ≤ r ≤ ρ < 1, the deficits Δ_σ = S_σ(H) − S_σ(A) of Gaussian noise
  stability S_σ satisfy √(1 − ρ)·Δ_r ≤ √(1 + ρ − 2r)·Δ_ρ -/
def BorellDeficitComparisonFactor : Prop :=
  ∀ (n : ℕ), let γ := stdGaussian (EuclideanSpace ℝ (Fin n))
    ∀ (A : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n)) (b r ρ : ℝ),
      MeasurableSet A → ‖u‖ = 1 → γ.real (halfSpace u b) = γ.real A → 0 ≤ r → r ≤ ρ → ρ < 1 →
      √(1 - ρ) * (noiseStability r (halfSpace u b) - noiseStability r A) ≤
          √(1 + ρ - 2 * r) * (noiseStability ρ (halfSpace u b) - noiseStability ρ A)

/-- R0320 Lower bound for Borell deficits by the barycentre deficit, with the power −1/2 of the
  logarithm, optimal at fixed correlation: for every n, every measurable A ⊆ ℝⁿ, every H = {x : ⟨u,
  x⟩ ≥ b} with |u| = 1 of the same standard Gaussian measure as A and every ρ ∈ [0, 1), with γ the
  standard Gaussian measure and ε(A) = |∫_H x dγ|² − |∫_A x dγ|², Gaussian noise stability S_ρ
  satisfies S_ρ(H) − S_ρ(A) ≥ 2⁻¹⁸·e^(−|b|)·(1 + |b|)⁻³·√(1 − ρ)·min(ρ, log(e/ε(A))^(−1/2))·ε(A),
  the right side read as 0 if ε(A) = 0; and in ℝ with H = [0, ∞), for every t ≥ 2 the set A_t = [0,
  t] ∪ (−∞, −t] is measurable with γ(A_t) = 1/2, ε(A_t) > 0 and S_ρ(H) − S_ρ(A_t) ≤
  4·ε(A_t)·log(e/ε(A_t))^(−1/2) for every ρ ∈ [0, 1), and ε(A_t) → 0 as t → ∞ -/
def BarycentreDeficitBound : Prop :=
  (∀ (n : ℕ), let γ := stdGaussian (EuclideanSpace ℝ (Fin n))
    ∀ (A : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n)) (b ρ : ℝ),
      MeasurableSet A → ‖u‖ = 1 → γ.real (halfSpace u b) = γ.real A → 0 ≤ ρ → ρ < 1 →
      let ε := ‖∫ x in halfSpace u b, x ∂γ‖ ^ 2 - ‖∫ x in A, x ∂γ‖ ^ 2
      (2 ^ 18)⁻¹ * exp (-|b|) * ((1 + |b|) ^ 3)⁻¹ * √(1 - ρ) *
          min ρ (√(log (exp 1 / ε)))⁻¹ * ε ≤
        noiseStability ρ (halfSpace u b) - noiseStability ρ A) ∧
  let γ := stdGaussian (EuclideanSpace ℝ (Fin 1))
  let H := halfSpace (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0
  let A : ℝ → Set (EuclideanSpace ℝ (Fin 1)) := fun t ↦ {x | x 0 ∈ Icc 0 t ∪ Iic (-t)}
  let ε : ℝ → ℝ := fun t ↦ ‖∫ x in H, x ∂γ‖ ^ 2 - ‖∫ x in A t, x ∂γ‖ ^ 2
  (∀ t : ℝ, 2 ≤ t →
    MeasurableSet (A t) ∧ γ.real (A t) = 1 / 2 ∧ 0 < ε t ∧ ∀ ρ : ℝ, 0 ≤ ρ → ρ < 1 →
      noiseStability ρ H - noiseStability ρ (A t) ≤ 4 * ε t * (√(log (exp 1 / ε t)))⁻¹) ∧
  Tendsto ε atTop (𝓝 0)

end Statements

end B0130
