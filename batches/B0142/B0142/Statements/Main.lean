module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.CDF
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory InformationTheory Real Filter Set
open scoped RealInnerProductSpace ENNReal NNReal Topology

noncomputable def totalVariation {α : Type*} [MeasurableSpace α] (μ ν : Measure α) : ℝ :=
  tvDist μ ν / 2

noncomputable def varianceCondExp {Ω E H : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] (P : Measure Ω)
    (V : Ω → H) (Y : Ω → E) : ℝ :=
  ∫ ω, ‖P[V | MeasurableSpace.comap Y inferInstance] ω - ∫ x, V x ∂P‖ ^ 2 ∂P

noncomputable def covarianceHSNorm {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (P : Measure Ω) (V : Ω → H) : ℝ :=
  √(∫ ω, ∫ ω', ⟪V ω - ∫ x, V x ∂P, V ω' - ∫ x, V x ∂P⟫ ^ 2 ∂P ∂P)

noncomputable def mutualInformation {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] (P : Measure Ω) (B : Ω → α) (Y : Ω → β) : ℝ≥0∞ :=
  klDiv (P.map fun ω ↦ (B ω, Y ω)) ((P.map B).prod (P.map Y))

noncomputable def mixtureDistance (a h : ℝ) : ℝ :=
  totalVariation ((2⁻¹ : ℝ≥0∞) • gaussianReal (h + a) 1 + (2⁻¹ : ℝ≥0∞) • gaussianReal (h - a) 1)
    (gaussianReal 0 1)

noncomputable def minimalMixtureDistance (a : ℝ) : ℝ :=
  sInf (mixtureDistance a '' Icc 0 a)

noncomputable def radialRetraction {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x : H) : H :=
  if ‖x‖ ≤ 1 then x else ‖x‖⁻¹ • x

namespace Statements

/-- R0346 Weak recovery forces detection under Gaussian noise, linearly in total variation: for
  every natural number d, every real Hilbert space H, every random vector X in ℝ^d and every
  random vector V in H with |V| ≤ 1 on a common probability space, and Y = X + G with G a standard
  Gaussian vector in ℝ^d independent of (X, V), E|E[V | Y] − EV|² ≤ 2⁴²·π·TV(P_Y, γ_d), where P_Y
  is the law of Y, γ_d the standard Gaussian measure on ℝ^d and TV the total variation distance -/
def RecoveryTotalVariation : Prop :=
  ∀ (d : ℕ) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X G : Ω → EuclideanSpace ℝ (Fin d)) (V : Ω → H),
    Measurable X → Measurable G → StronglyMeasurable V → (∀ ω, ‖V ω‖ ≤ 1) →
    P.map G = stdGaussian (EuclideanSpace ℝ (Fin d)) → IndepFun G (fun ω ↦ (X ω, V ω)) P →
    varianceCondExp P V (X + G) ≤
      2 ^ 42 * π * totalVariation (P.map (X + G)) (stdGaussian (EuclideanSpace ℝ (Fin d)))

/-- R0347 Weak recovery forces detection under Gaussian noise, with the sharp constant 2 in
  relative entropy: for every η > 0 there is δ > 0 such that for every natural number d, every
  real Hilbert space H, every random vector X in ℝ^d and every random vector V in H with |V| ≤ 1
  on a common probability space, Y = X + G with G a standard Gaussian vector in ℝ^d independent
  of (X, V), and every J ∈ [0, δ] equal to D(γ_d‖P_Y) or to D(P_Y‖γ_d), where P_Y is the law of
  Y, γ_d the standard Gaussian measure on ℝ^d and D the relative entropy,
  E|E[V | Y] − EV|² ≤ (2‖Cov V‖_HS + η)·√J, with ‖·‖_HS the Hilbert–Schmidt norm; and for every
  natural number d and every random vector V in ℝ^d with |V| ≤ 1 and Cov V ≠ 0, with
  Y_t = t(V − EV) + G and G a standard Gaussian vector in ℝ^d independent of V, the ratio of
  E|E[V | Y_t] − EV|² to 2‖Cov V‖_HS·√J_t tends to 1 as t → 0⁺, both for J_t = D(γ_d‖P_{Y_t})
  and for J_t = D(P_{Y_t}‖γ_d) -/
def SharpRecoveryBound : Prop :=
  (∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
    ∀ (d : ℕ) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      [MeasurableSpace H] [BorelSpace H] (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (X G : Ω → EuclideanSpace ℝ (Fin d)) (V : Ω → H),
      Measurable X → Measurable G → StronglyMeasurable V → (∀ ω, ‖V ω‖ ≤ 1) →
      P.map G = stdGaussian (EuclideanSpace ℝ (Fin d)) → IndepFun G (fun ω ↦ (X ω, V ω)) P →
      ∀ J : ℝ, 0 ≤ J → J ≤ δ →
      (klDiv (stdGaussian (EuclideanSpace ℝ (Fin d))) (P.map (X + G)) = ENNReal.ofReal J ∨
        klDiv (P.map (X + G)) (stdGaussian (EuclideanSpace ℝ (Fin d))) = ENNReal.ofReal J) →
      varianceCondExp P V (X + G) ≤ 2 * √J * covarianceHSNorm P V + η * √J) ∧
  ∀ (d : ℕ) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (V G : Ω → EuclideanSpace ℝ (Fin d)), Measurable V → Measurable G → (∀ ω, ‖V ω‖ ≤ 1) →
    P.map G = stdGaussian (EuclideanSpace ℝ (Fin d)) → IndepFun G V P →
    0 < covarianceHSNorm P V →
    let Y : ℝ → Ω → EuclideanSpace ℝ (Fin d) := fun t ω ↦ t • (V ω - ∫ x, V x ∂P) + G ω
    Tendsto (fun t ↦ varianceCondExp P V (Y t) / (2 * covarianceHSNorm P V *
        √(klDiv (stdGaussian (EuclideanSpace ℝ (Fin d))) (P.map (Y t))).toReal)) (𝓝[>] 0)
      (𝓝 1) ∧
    Tendsto (fun t ↦ varianceCondExp P V (Y t) / (2 * covarianceHSNorm P V *
        √(klDiv (P.map (Y t)) (stdGaussian (EuclideanSpace ℝ (Fin d)))).toReal)) (𝓝[>] 0)
      (𝓝 1)

/-- R0348 Information of a label at vanishing detectability under Gaussian noise: for every
  n ≥ 2, all m_1, …, m_n > 0 with sum 1 and every η > 0 there is δ > 0 such that for every
  ε ∈ (0, δ], every natural number d, every random variable B with values in {1, …, n} and
  P(B = i) = m_i, every random vector X in ℝ^d on the same probability space and Y = X + G with
  G a standard Gaussian vector in ℝ^d independent of (B, X) and D(γ_d‖P_Y) ≤ ε or
  D(P_Y‖γ_d) ≤ ε, where P_Y is the law of Y, γ_d the standard Gaussian measure on ℝ^d and D the
  relative entropy, the mutual information I(B; Y) ≤ (1 + η)·√((n − 1)ε); and there are
  x_1, …, x_n ∈ ℝ^(n−1) for which such B and G exist in dimension n − 1, and for all of them
  Y = x_B + G has D(γ_{n−1}‖P_Y) ≤ ε, D(P_Y‖γ_{n−1}) ≤ ε and I(B; Y) ≥ (1 − η)·√((n − 1)ε) -/
def LabelInformation : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ m : Fin n → ℝ, (∀ i, 0 < m i) → ∑ i, m i = 1 →
    ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ →
      (∀ (d : ℕ) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (B : Ω → Fin n) (X G : Ω → EuclideanSpace ℝ (Fin d)), Measurable B → Measurable X →
        Measurable G → (∀ i, P (B ⁻¹' {i}) = ENNReal.ofReal (m i)) →
        P.map G = stdGaussian (EuclideanSpace ℝ (Fin d)) → IndepFun G (fun ω ↦ (B ω, X ω)) P →
        (klDiv (stdGaussian (EuclideanSpace ℝ (Fin d))) (P.map (X + G)) ≤ ENNReal.ofReal ε ∨
          klDiv (P.map (X + G)) (stdGaussian (EuclideanSpace ℝ (Fin d))) ≤ ENNReal.ofReal ε) →
        mutualInformation P B (X + G) ≤ ENNReal.ofReal ((1 + η) * √(((n : ℝ) - 1) * ε))) ∧
      ∃ x : Fin n → EuclideanSpace ℝ (Fin (n - 1)),
        (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
          (B : Ω → Fin n) (G : Ω → EuclideanSpace ℝ (Fin (n - 1))), Measurable B ∧
          Measurable G ∧ (∀ i, P (B ⁻¹' {i}) = ENNReal.ofReal (m i)) ∧
          P.map G = stdGaussian (EuclideanSpace ℝ (Fin (n - 1))) ∧ IndepFun G B P) ∧
        ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (B : Ω → Fin n) (G : Ω → EuclideanSpace ℝ (Fin (n - 1))), Measurable B →
          Measurable G → (∀ i, P (B ⁻¹' {i}) = ENNReal.ofReal (m i)) →
          P.map G = stdGaussian (EuclideanSpace ℝ (Fin (n - 1))) → IndepFun G B P →
          let Y : Ω → EuclideanSpace ℝ (Fin (n - 1)) := fun ω ↦ x (B ω) + G ω
          klDiv (stdGaussian (EuclideanSpace ℝ (Fin (n - 1)))) (P.map Y) ≤ ENNReal.ofReal ε ∧
          klDiv (P.map Y) (stdGaussian (EuclideanSpace ℝ (Fin (n - 1)))) ≤ ENNReal.ofReal ε ∧
          ENNReal.ofReal ((1 - η) * √(((n : ℝ) - 1) * ε)) ≤ mutualInformation P B Y

/-- R0349 Detection against classification for two equiprobable classes under Gaussian noise:
  for every natural number d, every random variable B with values in {0, 1} and P(B = 0) = 1/2,
  every random vector X in ℝ^d on the same probability space, Y = X + G with G a standard
  Gaussian vector in ℝ^d independent of (B, X), and every a > 0 with TV(P_0, P_1) = 2Φ(a) − 1,
  where P_i is the law of Y given B = i, TV the total variation distance and Φ the standard
  normal distribution function, TV(P_Y, γ_d) ≥ D(a), where P_Y is the law of Y, γ_d the standard
  Gaussian measure on ℝ^d and D(a) the infimum over h ∈ [0, a] of
  TV(½N(h + a, 1) + ½N(h − a, 1), N(0, 1)); such B and G exist for d = 1, and for all of them,
  every a > 0 and every real h, X = h + a on {B = 0} and X = h − a on {B = 1} give
  TV(P_0, P_1) = 2Φ(a) − 1 and TV(P_Y, γ_1) = TV(½N(h + a, 1) + ½N(h − a, 1), N(0, 1)); there is
  exactly one z* > 0 with 2 log cosh z* = z* coth z*, and a* = √(2 log cosh z*) satisfies
  1.271773 < a* < 1.271774 and 0.898273 < Φ(a*) < 0.898274; for 0 < a ≤ a* the infimum D(a) is
  attained in [0, a] only at h = 0, and for a > a* it is attained in [0, a] at exactly one h, which
  lies in (0, a) -/
def DetectionClassification : Prop :=
  (∀ (d : ℕ) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (B : Ω → Fin 2) (X G : Ω → EuclideanSpace ℝ (Fin d)) (a : ℝ), Measurable B →
      Measurable X → Measurable G → P (B ⁻¹' {0}) = 2⁻¹ →
      P.map G = stdGaussian (EuclideanSpace ℝ (Fin d)) → IndepFun G (fun ω ↦ (B ω, X ω)) P →
      0 < a →
      totalVariation ((cond P (B ⁻¹' {0})).map (X + G)) ((cond P (B ⁻¹' {1})).map (X + G)) =
        2 * cdf (gaussianReal 0 1) a - 1 →
      minimalMixtureDistance a ≤
        totalVariation (P.map (X + G)) (stdGaussian (EuclideanSpace ℝ (Fin d)))) ∧
  (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
    (B : Ω → Fin 2) (G : Ω → EuclideanSpace ℝ (Fin 1)), Measurable B ∧ Measurable G ∧
    P (B ⁻¹' {0}) = 2⁻¹ ∧ P.map G = stdGaussian (EuclideanSpace ℝ (Fin 1)) ∧ IndepFun G B P) ∧
  (∀ (a h : ℝ) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (B : Ω → Fin 2) (G : Ω → EuclideanSpace ℝ (Fin 1)), Measurable B → Measurable G →
      P (B ⁻¹' {0}) = 2⁻¹ → P.map G = stdGaussian (EuclideanSpace ℝ (Fin 1)) → IndepFun G B P →
      0 < a →
      let Y : Ω → EuclideanSpace ℝ (Fin 1) := fun ω ↦
        EuclideanSpace.single 0 (if B ω = 0 then h + a else h - a) + G ω
      totalVariation ((cond P (B ⁻¹' {0})).map Y) ((cond P (B ⁻¹' {1})).map Y) =
        2 * cdf (gaussianReal 0 1) a - 1 ∧
      totalVariation (P.map Y) (stdGaussian (EuclideanSpace ℝ (Fin 1))) = mixtureDistance a h) ∧
  (∃! z : ℝ, 0 < z ∧ 2 * log (cosh z) = z / tanh z) ∧
  ∀ z : ℝ, 0 < z → 2 * log (cosh z) = z / tanh z →
    (1.271773 : ℝ) < √(2 * log (cosh z)) ∧ √(2 * log (cosh z)) < 1.271774 ∧
    (0.898273 : ℝ) < cdf (gaussianReal 0 1) √(2 * log (cosh z)) ∧
    cdf (gaussianReal 0 1) √(2 * log (cosh z)) < 0.898274 ∧
    (∀ a : ℝ, 0 < a → a ≤ √(2 * log (cosh z)) → ∀ h ∈ Icc 0 a,
      (mixtureDistance a h = minimalMixtureDistance a ↔ h = 0)) ∧
    ∀ a : ℝ, √(2 * log (cosh z)) < a → ∃ h ∈ Ioo 0 a,
      mixtureDistance a h = minimalMixtureDistance a ∧
        ∀ h' ∈ Icc 0 a, mixtureDistance a h' = minimalMixtureDistance a → h' = h

/-- R0350 Posterior means under Gaussian noise are close to clipped affine maps: for every
  natural number d, every real Hilbert space H, every random vector X in ℝ^d and every random
  vector V in H with |V| ≤ 1 on a common probability space, and Y = X + G with G a standard
  Gaussian vector in ℝ^d independent of (X, V), there is an affine map L from ℝ^d to H with
  E|ρ(L(Y)) − E[V | Y]|² ≤ 11292·min(D(γ_d‖P_Y), D(P_Y‖γ_d)), where P_Y is the law of Y, γ_d the
  standard Gaussian measure on ℝ^d, D the relative entropy and ρ the radial retraction of H onto
  its closed unit ball -/
def NearAffinePosteriorMean : Prop :=
  ∀ (d : ℕ) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X G : Ω → EuclideanSpace ℝ (Fin d)) (V : Ω → H),
    Measurable X → Measurable G → StronglyMeasurable V → (∀ ω, ‖V ω‖ ≤ 1) →
    P.map G = stdGaussian (EuclideanSpace ℝ (Fin d)) → IndepFun G (fun ω ↦ (X ω, V ω)) P →
    ∃ L : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] H, ∀ J : ℝ, 0 ≤ J →
    (klDiv (stdGaussian (EuclideanSpace ℝ (Fin d))) (P.map (X + G)) = ENNReal.ofReal J ∨
      klDiv (P.map (X + G)) (stdGaussian (EuclideanSpace ℝ (Fin d))) = ENNReal.ofReal J) →
      ∫ ω, ‖radialRetraction (L ((X + G) ω)) -
        P[V | MeasurableSpace.comap (X + G) inferInstance] ω‖ ^ 2 ∂P ≤ 11292 * J

end Statements

end B0142
