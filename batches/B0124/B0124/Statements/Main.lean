module

public import B0070.Statements.Main
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

@[expose] public section

namespace B0124

open MeasureTheory ProbabilityTheory B0070
open scoped RealInnerProductSpace

def IsPartition {d k : ℕ} (A : Fin k → Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  (∀ i, MeasurableSet (A i)) ∧ Pairwise (fun i j => Disjoint (A i) (A j)) ∧
    ⋃ i, A i = Set.univ

def normalBand {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (b L : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x | |b * (⟪u, x⟫ - b)| ≤ L}

def IsRegularSimplex {d k : ℕ} (v : Fin k → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ i j, ⟪v i, v j⟫ = (if i = j then 1 else 0) - 1 / (k : ℝ)

def simplexCell {d k : ℕ} (v : Fin k → EuclideanSpace ℝ (Fin d)) (i : Fin k) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ j, ⟪v j, x⟫ ≤ ⟪v i, x⟫ ∧ (j < i → ⟪v j, x⟫ < ⟪v i, x⟫)}

noncomputable def gaussianTail (z : ℝ) : ℝ :=
  (gaussianReal 0 1).real (Set.Ioi z)

noncomputable def simplexConstant (ρ : ℝ) (k : ℕ) : ℝ :=
  Real.Gamma (1 / (1 + ρ)) ^ 2 * (k : ℝ) ^ (-(1 - ρ) / (1 + ρ)) *
    (4 * Real.pi * Real.log k) ^ (-ρ / (1 + ρ)) / √(1 - ρ ^ 2)

namespace Statements

/-- R0298 Small sets whose Gaussian noise stability is within a constant factor of a half-space lie
  near one hyperplane at negative correlation: for all −1 < ρ < 0, real C and ε > 0 there are L
  and p₀ > 0 such that for all d, measurable A ⊆ ℝ^d with standard Gaussian measure
  γ(A) = p ∈ (0, p₀] and b with Φ̄(b) = p for the standard normal tail Φ̄, if the noise stability
  satisfies S_ρ(A) ≤ C·S_ρ({x : ⟨w, x⟩ ≥ b}) for all unit vectors w ∈ ℝ^d, then some unit vector
  u ∈ ℝ^d has γ(A ∖ {x : |b(⟨u, x⟩ − b)| ≤ L}) ≤ ε·p -/
def SmallSetBandConcentration : Prop :=
  ∀ ρ : ℝ, -1 < ρ → ρ < 0 → ∀ C ε : ℝ, 0 < ε → ∃ L p₀ : ℝ, 0 < p₀ ∧
    ∀ (d : ℕ) (A : Set (EuclideanSpace ℝ (Fin d))) (b : ℝ), MeasurableSet A →
      let p := (stdGaussian (EuclideanSpace ℝ (Fin d))).real A
      0 < p → p ≤ p₀ → gaussianTail b = p →
      (∀ w : EuclideanSpace ℝ (Fin d), ‖w‖ = 1 →
        noiseStability ρ A ≤ C * noiseStability ρ (halfSpace w b)) →
      ∃ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 ∧
        (stdGaussian (EuclideanSpace ℝ (Fin d))).real (A \ normalBand u b L) ≤ ε * p

/-- R0299 Standard simplex partitions are asymptotically optimal for Gaussian noise stability at
  fixed negative correlation: for every −1 < ρ < 0 and ε > 0 there is k₀ such that for all k ≥ k₀
  and d every measurable partition of ℝ^d into k cells has noise stability at least (1 − ε)·c_k,
  and for d ≥ k − 1 there are vectors v_1, …, v_k ∈ ℝ^d with ⟨v_i, v_j⟩ = δ_ij − 1/k, and for all
  such vectors the standard simplex partition {x : ⟨v_i, x⟩ = max_j ⟨v_j, x⟩}, ties to the least
  index, has noise stability within ε·c_k of
  c_k = Γ(1/(1 + ρ))²·k^(−(1 − ρ)/(1 + ρ))·(4π log k)^(−ρ/(1 + ρ))/√(1 − ρ²) -/
def SimplexAsymptoticOptimality : Prop :=
  ∀ ρ : ℝ, -1 < ρ → ρ < 0 → ∀ ε : ℝ, 0 < ε → ∃ k₀ : ℕ, ∀ k d : ℕ, k₀ ≤ k →
    (∀ A : Fin k → Set (EuclideanSpace ℝ (Fin d)), IsPartition A →
      (1 - ε) * simplexConstant ρ k ≤ ∑ i, noiseStability ρ (A i)) ∧
    (k ≤ d + 1 → (∃ v : Fin k → EuclideanSpace ℝ (Fin d), IsRegularSimplex v) ∧
      ∀ v : Fin k → EuclideanSpace ℝ (Fin d), IsRegularSimplex v →
        |∑ i, noiseStability ρ (simplexCell v i) - simplexConstant ρ k| ≤
          ε * simplexConstant ρ k)

end Statements

end B0124
