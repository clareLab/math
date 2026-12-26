module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate

@[expose] public section

namespace B0070

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace symmDiff

noncomputable def ornsteinUhlenbeck {n : ℕ} (ρ : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ y, f (ρ • x + √(1 - ρ ^ 2) • y) ∂stdGaussian (EuclideanSpace ℝ (Fin n))

noncomputable def noiseStability {n : ℕ} (ρ : ℝ) (A : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  ∫ x, A.indicator 1 x * ornsteinUhlenbeck ρ (A.indicator 1) x
    ∂stdGaussian (EuclideanSpace ℝ (Fin n))

def halfSpace {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | b ≤ ⟪u, x⟫}

namespace Statements

/-- R0149 Comparison of Borell deficits at two correlations: for every n, every measurable A ⊆ ℝⁿ,
  every H = {x : ⟨u, x⟩ ≥ b} with |u| = 1 of the same standard Gaussian measure as A and all r, ρ
  with 0 ≤ r ≤ ρ < 1, the deficits Δ_σ = S_σ(H) − S_σ(A) of Gaussian noise stability S_σ satisfy
  √(1 − ρ)·Δ_r ≤ √2·√(1 − r)·Δ_ρ -/
def BorellDeficitComparison : Prop :=
  ∀ (n : ℕ), let γ := stdGaussian (EuclideanSpace ℝ (Fin n))
  ∀ (A : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n)) (b r ρ : ℝ),
    MeasurableSet A → ‖u‖ = 1 → γ.real (halfSpace u b) = γ.real A → 0 ≤ r → r ≤ ρ → ρ < 1 →
    √(1 - ρ) * (noiseStability r (halfSpace u b) - noiseStability r A) ≤
      √2 * √(1 - r) * (noiseStability ρ (halfSpace u b) - noiseStability ρ A)

/-- R0150 Robust form of Borell's inequality: for every n, every measurable A ⊆ ℝⁿ of standard
  Gaussian measure γ(A) = a ∈ (0, 1), every unit vector u with ∫_A x dγ a nonnegative multiple of u,
  every b with γ(H) = a for H = {x : ⟨u, x⟩ ≥ b} and every ρ ∈ (0, 1), with Δ = S_ρ(H) − S_ρ(A) for
  Gaussian noise stability S_ρ and η = ∫(1_H − 1_A)·T_ρ1_H dγ for the Ornstein–Uhlenbeck operator
  T_ρ: 2⁻²⁰·min(a, 1 − a)·(1 + |b|)⁻¹·(1 − ρ)·η ≤ Δ ≤ 2η and
  2⁻²⁰·√(1 − ρ)·min(ρ, (1 + |b|)⁻²)·γ(A △ H)² ≤ Δ -/
def RobustNoiseStability : Prop :=
  ∀ (n : ℕ), let γ := stdGaussian (EuclideanSpace ℝ (Fin n))
  ∀ (A : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n)) (b ρ : ℝ),
    MeasurableSet A → 0 < γ.real A → γ.real A < 1 → ‖u‖ = 1 →
    (∃ t : ℝ, 0 ≤ t ∧ ∫ x in A, x ∂γ = t • u) → γ.real (halfSpace u b) = γ.real A →
    0 < ρ → ρ < 1 →
    let a := γ.real A
    let H := halfSpace u b
    let Δ := noiseStability ρ H - noiseStability ρ A
    let η := ∫ x, (H.indicator 1 x - A.indicator 1 x) * ornsteinUhlenbeck ρ (H.indicator 1) x ∂γ
    let c : ℝ := (2 ^ 20)⁻¹
    c * min a (1 - a) * (1 + |b|)⁻¹ * (1 - ρ) * η ≤ Δ ∧ Δ ≤ 2 * η ∧
      c * √(1 - ρ) * min ρ ((1 + |b|) ^ 2)⁻¹ * γ.real (A ∆ H) ^ 2 ≤ Δ

end Statements

end B0070
