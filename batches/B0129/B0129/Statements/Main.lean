module

public import B0070.Statements.Main

@[expose] public section

namespace B0129

open MeasureTheory ProbabilityTheory Filter Topology Set Real
open scoped RealInnerProductSpace symmDiff
open B0070

namespace Statements

/-- R0313 Borell deficits of the sets (−∞, −t] ∪ [0, t) near correlation one, and no constant below
  1 + 2⁻¹² in place of √2 in R0149: in ℝ with standard Gaussian measure γ and H = [0, ∞), let Δ_ρ(A)
  = S_ρ(H) − S_ρ(A) for Gaussian noise stability S_ρ, let φ₂(p, q; σ) be the standard bivariate
  normal density with correlation σ and, for t > 0, A_t = (−∞, −t] ∪ [0, t) and L = √2·e^(−t²/2)/π;
  then γ(A_t) = 1/2, Δ_ρ(A_t) = ∫_ρ^1 (2φ₂(t, t; σ) − 4φ₂(t, 0; σ) + 2φ₂(t, −t; σ)) dσ for −1 < ρ <
  1, |Δ_{1−w}(A_t)/√w − L − L·(1 − t²)·w/12| ≤ (2/5)·((2t² + 1/2 + (t² + 1/2)²)/(2π) + 32/(πt⁴))·w²
  for 0 < w ≤ 1, and ρ ↦ Δ_ρ(A_t)/√(1 − ρ) is strictly decreasing on [1 − w₀, 1) with w₀ = min(1 −
  t², t²/(8·log(512/(t²(1 − t²))))) if t < 1 and strictly increasing on [1 − t²/(2t² + 24), 1) if t
  ≥ 1; and every C with √(1 − ρ)·Δ_r(A) ≤ C·√(1 − r)·Δ_ρ(A) for all measurable A ⊆ ℝ with γ(A) = 1/2
  and all 0 ≤ r ≤ ρ < 1 satisfies C ≥ 1 + 2⁻¹² -/
def BorellDeficitNearOne : Prop :=
  let γ := stdGaussian (EuclideanSpace ℝ (Fin 1))
  let H := halfSpace (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0
  let A : ℝ → Set (EuclideanSpace ℝ (Fin 1)) := fun t ↦ {x | x 0 ≤ -t ∨ (0 ≤ x 0 ∧ x 0 < t)}
  let Δ : ℝ → Set (EuclideanSpace ℝ (Fin 1)) → ℝ := fun ρ B ↦
    noiseStability ρ H - noiseStability ρ B
  let φ₂ : ℝ → ℝ → ℝ → ℝ := fun p q σ ↦
    exp (-(p ^ 2 - 2 * σ * p * q + q ^ 2) / (2 * (1 - σ ^ 2))) / (2 * π * √(1 - σ ^ 2))
  let F : ℝ → ℝ → ℝ := fun t σ ↦ 2 * φ₂ t t σ - 4 * φ₂ t 0 σ + 2 * φ₂ t (-t) σ
  let L : ℝ → ℝ := fun t ↦ √2 * exp (-t ^ 2 / 2) / π
  (∀ t : ℝ, 0 < t →
    MeasurableSet (A t) ∧ γ.real (A t) = 1 / 2 ∧
    (∀ ρ : ℝ, -1 < ρ → ρ < 1 →
      IntegrableOn (F t) (Ioo ρ 1) ∧ Δ ρ (A t) = ∫ σ in Ioo ρ 1, F t σ) ∧
    ∀ w : ℝ, 0 < w → w ≤ 1 →
      |Δ (1 - w) (A t) / √w - L t - L t * (1 - t ^ 2) * w / 12| ≤
        2 / 5 * ((2 * t ^ 2 + 1 / 2 + (t ^ 2 + 1 / 2) ^ 2) / (2 * π) + 32 / (π * t ^ 4)) * w ^ 2) ∧
  (∀ t : ℝ, 0 < t → t < 1 →
    StrictAntiOn (fun ρ ↦ Δ ρ (A t) / √(1 - ρ))
      (Ico (1 - min (1 - t ^ 2) (t ^ 2 / (8 * log (512 / (t ^ 2 * (1 - t ^ 2)))))) 1)) ∧
  (∀ t : ℝ, 1 ≤ t →
    StrictMonoOn (fun ρ ↦ Δ ρ (A t) / √(1 - ρ)) (Ico (1 - t ^ 2 / (2 * t ^ 2 + 24)) 1)) ∧
  ∀ C : ℝ,
    (∀ (B : Set (EuclideanSpace ℝ (Fin 1))) (r ρ : ℝ), MeasurableSet B → γ.real B = 1 / 2 →
      0 ≤ r → r ≤ ρ → ρ < 1 → √(1 - ρ) * Δ r B ≤ C * √(1 - r) * Δ ρ B) →
    1 + (2 ^ 12)⁻¹ ≤ C

/-- R0314 The orders 1 − ρ and ρ·√(1 − ρ) and the exponent 2 in the lower bounds of R0150 are
  optimal at every measure: in ℝ² with standard Gaussian measure γ and e₁ = (1, 0), for every b let
  H = {x : x₁ ≥ b} and, for 0 < ε ≤ e^(−b²/2)/(32(1 + |b|)²), A_ε = {x : x₁ ≥ b + ε·(x₂² − 1) +
  c(ε)} with c(ε) the only real for which γ(A_ε) = γ(H); then |c(ε)| < (1 + |b|)·ε², ∫_{A_ε} x dγ is
  a positive multiple of e₁ and, for every ρ ∈ (0, 1), with Δ(A) = S_ρ(H) − S_ρ(A) for Gaussian
  noise stability S_ρ and η(A) = ∫(1_H − 1_A)·T_ρ1_H dγ for the Ornstein–Uhlenbeck operator T_ρ, as
  ε ↓ 0: Δ(A_ε)/η(A_ε) → 2(1 − ρ), γ(A_ε △ H) → 0 and Δ(A_ε)/γ(A_ε △ H)² → Λ = (eπ/4)·ρ·√(1 −
  ρ)·e^(ρb²/(1+ρ))/√(1 + ρ); hence, among the measurable A ⊆ ℝ² with γ(A) = γ(H) and ∫_A x dγ a
  nonnegative multiple of e₁, for every κ > 2(1 − ρ) some A has η(A) > 0 and Δ(A) < κ·η(A), for
  every κ > Λ some A has γ(A △ H) > 0 and Δ(A) < κ·γ(A △ H)², and for all p < 2 and κ > 0 some A has
  γ(A △ H) > 0 and Δ(A) < κ·γ(A △ H)^p -/
def QuadraticPerturbationLimits : Prop :=
  let γ := stdGaussian (EuclideanSpace ℝ (Fin 2))
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let A : ℝ → ℝ → ℝ → Set (EuclideanSpace ℝ (Fin 2)) :=
    fun b ε c ↦ {x | b + ε * (x 1 ^ 2 - 1) + c ≤ x 0}
  let ε₀ : ℝ → ℝ := fun b ↦ exp (-b ^ 2 / 2) / (32 * (1 + |b|) ^ 2)
  let Δ : ℝ → ℝ → Set (EuclideanSpace ℝ (Fin 2)) → ℝ := fun b ρ B ↦
    noiseStability ρ (halfSpace e₁ b) - noiseStability ρ B
  let η : ℝ → ℝ → Set (EuclideanSpace ℝ (Fin 2)) → ℝ := fun b ρ B ↦
    ∫ x, ((halfSpace e₁ b).indicator 1 x - B.indicator 1 x) *
      ornsteinUhlenbeck ρ ((halfSpace e₁ b).indicator 1) x ∂γ
  let d : ℝ → Set (EuclideanSpace ℝ (Fin 2)) → ℝ := fun b B ↦ γ.real (B ∆ halfSpace e₁ b)
  let Λ : ℝ → ℝ → ℝ := fun b ρ ↦
    exp 1 * π / 4 * ρ * √(1 - ρ) * exp (ρ * b ^ 2 / (1 + ρ)) / √(1 + ρ)
  let adm : ℝ → Set (EuclideanSpace ℝ (Fin 2)) → Prop := fun b B ↦
    MeasurableSet B ∧ γ.real B = γ.real (halfSpace e₁ b) ∧ ∃ τ : ℝ, 0 ≤ τ ∧ ∫ x in B, x ∂γ = τ • e₁
  (∀ b ε : ℝ, 0 < ε → ε ≤ ε₀ b → ∃! c : ℝ, γ.real (A b ε c) = γ.real (halfSpace e₁ b)) ∧
  (∀ (b : ℝ) (c : ℝ → ℝ),
    (∀ ε : ℝ, 0 < ε → ε ≤ ε₀ b → γ.real (A b ε (c ε)) = γ.real (halfSpace e₁ b)) →
    (∀ ε : ℝ, 0 < ε → ε ≤ ε₀ b →
      |c ε| < (1 + |b|) * ε ^ 2 ∧ ∃ τ : ℝ, 0 < τ ∧ ∫ x in A b ε (c ε), x ∂γ = τ • e₁) ∧
    ∀ ρ : ℝ, 0 < ρ → ρ < 1 →
      Tendsto (fun ε ↦ Δ b ρ (A b ε (c ε)) / η b ρ (A b ε (c ε))) (𝓝[>] 0) (𝓝 (2 * (1 - ρ))) ∧
      Tendsto (fun ε ↦ d b (A b ε (c ε))) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun ε ↦ Δ b ρ (A b ε (c ε)) / d b (A b ε (c ε)) ^ 2) (𝓝[>] 0) (𝓝 (Λ b ρ))) ∧
  ∀ b ρ : ℝ, 0 < ρ → ρ < 1 →
    (∀ κ : ℝ, 2 * (1 - ρ) < κ →
      ∃ B, adm b B ∧ 0 < η b ρ B ∧ Δ b ρ B < κ * η b ρ B) ∧
    (∀ κ : ℝ, Λ b ρ < κ →
      ∃ B, adm b B ∧ 0 < d b B ∧ Δ b ρ B < κ * d b B ^ 2) ∧
    ∀ p κ : ℝ, p < 2 → 0 < κ →
      ∃ B, adm b B ∧ 0 < d b B ∧ Δ b ρ B < κ * d b B ^ p

/-- R0315 The constant 2 in the upper bound of R0150 is optimal at every measure and correlation:
  for every b, every ρ ∈ (0, 1) and every κ < 2 there is a measurable A ⊆ ℝ with γ(A) = γ(H) for the
  standard Gaussian measure γ and H = [b, ∞), ∫_A x dγ ≥ 0, η > 0 and S_ρ(H) − S_ρ(A) > κ·η, where
  S_ρ is Gaussian noise stability and η = ∫(1_H − 1_A)·T_ρ1_H dγ for the Ornstein–Uhlenbeck operator
  T_ρ -/
def DeficitUpperConstantSharp : Prop :=
  let γ := stdGaussian (EuclideanSpace ℝ (Fin 1))
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  ∀ b ρ κ : ℝ, 0 < ρ → ρ < 1 → κ < 2 →
    ∃ A : Set (EuclideanSpace ℝ (Fin 1)), MeasurableSet A ∧
      γ.real A = γ.real (halfSpace e b) ∧ (∃ τ : ℝ, 0 ≤ τ ∧ ∫ x in A, x ∂γ = τ • e) ∧
      let H := halfSpace e b
      let η := ∫ x, (H.indicator 1 x - A.indicator 1 x) * ornsteinUhlenbeck ρ (H.indicator 1) x ∂γ
      0 < η ∧ κ * η < noiseStability ρ H - noiseStability ρ A

/-- R0316 Every factor c in a lower bound Δ ≥ c·η as in R0150 is at most 2¹²/(ρ·(1 + |b|)) for large
  |b|: for every ρ ∈ (0, 1) and every b with |b| ≥ max(8, 2/√(1 − ρ²)) there are a measurable A ⊆ ℝ²
  and a unit vector u with ∫_A x dγ a nonnegative multiple of u and γ(A) = γ(H) for the standard
  Gaussian measure γ and H = {x : ⟨u, x⟩ ≥ b}, such that η = ∫(1_H − 1_A)·T_ρ1_H dγ > 0 and ρ·(1 +
  |b|)·(S_ρ(H) − S_ρ(A)) ≤ 2¹²·η, with Gaussian noise stability S_ρ and the Ornstein–Uhlenbeck
  operator T_ρ -/
def DeficitLowerFactorBound : Prop :=
  ∀ ρ b : ℝ, 0 < ρ → ρ < 1 → 8 ≤ |b| → 2 / √(1 - ρ ^ 2) ≤ |b| →
    let γ := stdGaussian (EuclideanSpace ℝ (Fin 2))
    ∃ (A : Set (EuclideanSpace ℝ (Fin 2))) (u : EuclideanSpace ℝ (Fin 2)),
      MeasurableSet A ∧ ‖u‖ = 1 ∧ (∃ t : ℝ, 0 ≤ t ∧ ∫ x in A, x ∂γ = t • u) ∧
      γ.real (halfSpace u b) = γ.real A ∧
      let H := halfSpace u b
      let η := ∫ x, (H.indicator 1 x - A.indicator 1 x) * ornsteinUhlenbeck ρ (H.indicator 1) x ∂γ
      0 < η ∧ ρ * (1 + |b|) * (noiseStability ρ H - noiseStability ρ A) ≤ 2 ^ 12 * η

/-- R0317 Borell deficits at an angle and at its multiples, and failure of the comparison for larger
  angles: for sets A ⊆ ℝⁿ of standard Gaussian measure γ(A) = 1/2 let Δ_σ(A) = S_σ(H) − S_σ(A) for
  Gaussian noise stability S_σ and any half-space H = {x : ⟨u, x⟩ ≥ b}, |u| = 1, with γ(H) = 1/2;
  then Δ_{cos kg}(A) ≤ k·Δ_{cos g}(A) for all n, all such measurable A, all k ∈ ℕ and all real g
  with 0 ≤ g and kg ≤ π or with cos kg ≤ 0 ≤ cos g, but not for all g ∈ (0, π/2): for every positive
  k divisible by 4 and every C some n, such A and g ∈ (0, π/2) have Δ_{cos g}(A) > 0 and Δ_{cos
  kg}(A) > C·k·Δ_{cos g}(A); for every m ≥ 1 the set A_m = {x ∈ ℝᵐ : x₁⋯x_m ≥ 0} has γ(A_m) = 1/2
  and Δ_σ(A_m) = (h − hᵐ)/4 with h = (2/π)·arcsin σ for all σ ∈ [−1, 1], so that Δ_{cos 4g}(A_3) =
  21/256 > 4·Δ_{cos g}(A_3) = 255/4096 for g = 15π/32 -/
def AngleMultipleDeficitComparison : Prop :=
  (∀ (n : ℕ) (A : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n)) (b g : ℝ) (k : ℕ),
    MeasurableSet A → ‖u‖ = 1 →
    (stdGaussian (EuclideanSpace ℝ (Fin n))).real A = 1 / 2 →
    (stdGaussian (EuclideanSpace ℝ (Fin n))).real (halfSpace u b) = 1 / 2 →
    (0 ≤ g ∧ k * g ≤ π) ∨ (0 ≤ cos g ∧ cos (k * g) ≤ 0) →
    noiseStability (cos (k * g)) (halfSpace u b) - noiseStability (cos (k * g)) A ≤
      k * (noiseStability (cos g) (halfSpace u b) - noiseStability (cos g) A)) ∧
  (∀ m : ℕ, 1 ≤ m →
    let A : Set (EuclideanSpace ℝ (Fin m)) := {x | 0 ≤ ∏ i, x i}
    MeasurableSet A ∧ (stdGaussian (EuclideanSpace ℝ (Fin m))).real A = 1 / 2 ∧
    ∀ (u : EuclideanSpace ℝ (Fin m)) (b : ℝ), ‖u‖ = 1 →
      (stdGaussian (EuclideanSpace ℝ (Fin m))).real (halfSpace u b) = 1 / 2 →
      ∀ σ : ℝ, -1 ≤ σ → σ ≤ 1 →
        noiseStability σ (halfSpace u b) - noiseStability σ A =
          (2 / π * arcsin σ - (2 / π * arcsin σ) ^ m) / 4) ∧
  (let A : Set (EuclideanSpace ℝ (Fin 3)) := {x | 0 ≤ ∏ i, x i}
   ∀ (u : EuclideanSpace ℝ (Fin 3)) (b : ℝ), ‖u‖ = 1 →
     (stdGaussian (EuclideanSpace ℝ (Fin 3))).real (halfSpace u b) = 1 / 2 →
     noiseStability (cos (15 * π / 32)) (halfSpace u b) - noiseStability (cos (15 * π / 32)) A =
       255 / 16384 ∧
     noiseStability (cos (4 * (15 * π / 32))) (halfSpace u b) -
       noiseStability (cos (4 * (15 * π / 32))) A = 21 / 256) ∧
  ∀ (C : ℝ) (k : ℕ), 0 < k → 4 ∣ k → ∃ (n : ℕ) (A : Set (EuclideanSpace ℝ (Fin n))) (g : ℝ),
    MeasurableSet A ∧ (stdGaussian (EuclideanSpace ℝ (Fin n))).real A = 1 / 2 ∧ 0 < g ∧ g < π / 2 ∧
    ∀ (u : EuclideanSpace ℝ (Fin n)) (b : ℝ), ‖u‖ = 1 →
      (stdGaussian (EuclideanSpace ℝ (Fin n))).real (halfSpace u b) = 1 / 2 →
      0 < noiseStability (cos g) (halfSpace u b) - noiseStability (cos g) A ∧
      C * (k * (noiseStability (cos g) (halfSpace u b) - noiseStability (cos g) A)) <
        noiseStability (cos (k * g)) (halfSpace u b) - noiseStability (cos (k * g)) A

end Statements

end B0129
