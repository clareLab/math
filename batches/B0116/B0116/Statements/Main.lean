module

public import B0039.Statements.Main
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Logic.Encodable.Pi
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
public import Mathlib.Probability.UniformOn

@[expose] public section

namespace B0116

open MeasureTheory Filter Topology

variable {Ω : Type*} [MeasurableSpace Ω]

noncomputable def entropy (μ : Measure Ω) (p : Ω → ℕ) : ℝ :=
  ∑' k, Real.negMulLog (μ.real (p ⁻¹' {k})) / Real.log 2

def FiniteEntropy (μ : Measure Ω) (p : Ω → ℕ) : Prop :=
  Summable fun k => Real.negMulLog (μ.real (p ⁻¹' {k}))

noncomputable def jointEntropy (μ : Measure Ω) (p q : Ω → ℕ) : ℝ :=
  ∑' k : ℕ × ℕ, Real.negMulLog (μ.real {ω | p ω = k.1 ∧ q ω = k.2}) / Real.log 2

noncomputable def maxCondEntropy (μ : Measure Ω) (p q : Ω → ℕ) : ℝ :=
  jointEntropy μ p q - min (entropy μ p) (entropy μ q)

noncomputable def rationalHeight (p : ℕ) (a : ZMod p) : ℕ :=
  sInf {L : ℕ | ∃ u v : ℤ, (v : ZMod p) ≠ 0 ∧ (u : ZMod p) = a * v ∧ u.natAbs ≤ L ∧ v.natAbs ≤ L}

noncomputable def matrixHeight (p d : ℕ) (g : Matrix.SpecialLinearGroup (Fin d) (ZMod p)) : ℕ :=
  Finset.univ.sup fun ij : Fin d × Fin d =>
    max (rationalHeight p ((g : Matrix (Fin d) (Fin d) (ZMod p)) ij.1 ij.2))
      (rationalHeight p (((g⁻¹ : Matrix.SpecialLinearGroup (Fin d) (ZMod p)) :
        Matrix (Fin d) (Fin d) (ZMod p)) ij.1 ij.2))

noncomputable def boxIndex (p d : ℕ) (g : Matrix.SpecialLinearGroup (Fin d) (ZMod p))
    (U : Fin d → ZMod p) : Fin d → ℕ :=
  fun i => (((g⁻¹ : Matrix.SpecialLinearGroup (Fin d) (ZMod p)) :
    Matrix (Fin d) (Fin d) (ZMod p)).mulVec U i).val / Nat.sqrt p

namespace Statements

/-- R0275 Finite-entropy partitions embed into one Hadamard space with squared distance comparable
  to the conditional entropy distance, unless Hadamard expanders exist: (H) is the hypothesis that
  no sequence of graphs is an expander with respect to every Hadamard space; under (H) there are a
  real number K ≥ 1 and a function δ on measures on ℕ × ℕ such that for every probability space
  (Ω, μ) there are a Hadamard space X and a point x_p for every map p : Ω → ℕ with
  K⁻¹·h(p, q) ≤ d(x_p, x_q)² ≤ h(p, q) and d(x_p, x_q)² = δ(law of (p, q)) for all measurable p, q
  of finite entropy, where h(p, q) is the larger of the two conditional entropies in bits, and
  such that for every action of a group Γ on Ω by measure-preserving maps there is a homomorphism ρ
  from Γ to the isometry group of X with ρ(γ)·x_p = x_{p(γ⁻¹·)} for every γ and every measurable p
  of finite entropy -/
def ConditionalEntropyHadamardEmbedding : Prop :=
  B0039.NoHadamardExpanders → ∃ K : ℝ, 1 ≤ K ∧ ∃ δ : Measure (ℕ × ℕ) → ℝ,
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ],
      ∃ (X : B0039.HadamardSpace) (x : (Ω → ℕ) → X),
        (∀ p q : Ω → ℕ, Measurable p → Measurable q → FiniteEntropy μ p → FiniteEntropy μ q →
          K⁻¹ * maxCondEntropy μ p q ≤ dist (x p) (x q) ^ 2 ∧
            dist (x p) (x q) ^ 2 ≤ maxCondEntropy μ p q) ∧
        (∀ p q : Ω → ℕ, Measurable p → Measurable q → FiniteEntropy μ p → FiniteEntropy μ q →
          dist (x p) (x q) ^ 2 = δ (μ.map fun ω => (p ω, q ω))) ∧
        ∀ (Γ : Type) [Group Γ] [MulAction Γ Ω],
          (∀ γ : Γ, MeasurePreserving (fun ω : Ω => γ • ω) μ μ) →
          ∃ ρ : Γ →* (X ≃ᵢ X), ∀ (γ : Γ) (p : Ω → ℕ), Measurable p → FiniteEntropy μ p →
            ρ γ (x p) = x fun ω => p (γ⁻¹ • ω)

/-- R0276 Box partitions and Hadamard actions measure the rational height on SL_d(F_p): for every
  d ≥ 1, every prime p and every g ∈ SL_d(F_p), with U uniform on F_p^d and X_g the vector of the
  indices ⌊v_i / ⌊√p⌋⌋ of the coordinates v_i ∈ {0, …, p − 1} of g⁻¹U, the larger conditional
  entropy h(X_1, X_g) in bits lies between log₂ B_p(g) − 6 and
  d·(d·log₂ 5 + log₂(4d + 3)) + d(d + 1)·log₂ B_p(g), where B_p(g) is the largest L_p of an entry
  of g or g⁻¹ and L_p(a) is the least max(|u|, |v|) over integers u, v with v ≢ 0 and
  u ≡ a·v mod p; and under (H), the hypothesis that no sequence of graphs is an expander with
  respect to every Hadamard space, for every d ≥ 1 there are real numbers c, C > 0 such that for
  every prime p there are an isometric action ρ of SL_d(F_p) on a Hadamard space and a point o
  with injective orbit map g ↦ ρ(g)·o and c·log B_p(g) − C ≤ dist(o, ρ(g)·o)² ≤ C·(1 + log B_p(g))
  for every g -/
def SpecialLinearHeight : Prop :=
  (∀ d : ℕ, 1 ≤ d → ∀ (p : ℕ) [Fact p.Prime] (g : Matrix.SpecialLinearGroup (Fin d) (ZMod p)),
    Real.logb 2 (matrixHeight p d g) - 6 ≤
        maxCondEntropy (ProbabilityTheory.uniformOn (Set.univ : Set (Fin d → ZMod p)))
          (fun U => Encodable.encode (boxIndex p d 1 U))
          (fun U => Encodable.encode (boxIndex p d g U)) ∧
      maxCondEntropy (ProbabilityTheory.uniformOn (Set.univ : Set (Fin d → ZMod p)))
          (fun U => Encodable.encode (boxIndex p d 1 U))
          (fun U => Encodable.encode (boxIndex p d g U)) ≤
        d * (d * Real.logb 2 5 + Real.logb 2 (4 * d + 3)) +
          d * (d + 1) * Real.logb 2 (matrixHeight p d g)) ∧
  (B0039.NoHadamardExpanders → ∀ d : ℕ, 1 ≤ d → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (p : ℕ) [Fact p.Prime], ∃ (X : B0039.HadamardSpace)
      (ρ : Matrix.SpecialLinearGroup (Fin d) (ZMod p) →* (X ≃ᵢ X)) (o : X),
      Function.Injective (fun g => ρ g o) ∧
      ∀ g, c * Real.log (matrixHeight p d g) - C ≤ dist o (ρ g o) ^ 2 ∧
        dist o (ρ g o) ^ 2 ≤ C * (1 + Real.log (matrixHeight p d g)))

/-- R0277 Finite partitions of the unit interval with the conditional entropy distance do not
  coarsely embed into an inner product space: there are no real inner product space E, map f from
  the maps P : [0, 1] → ℕ to E and non-decreasing functions ρ₋, ρ₊ : ℝ → ℝ with ρ₋(t) → ∞ as
  t → ∞ such that ρ₋(h(P, Q)) ≤ ‖f(P) − f(Q)‖ ≤ ρ₊(h(P, Q)) for all measurable P, Q with finite
  range, where h(P, Q) is the larger of the two conditional entropies in bits for Lebesgue
  measure -/
def PartitionsNoCoarseHilbertEmbedding : Prop :=
  ¬ ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
      (f : (unitInterval → ℕ) → E) (ρm ρp : ℝ → ℝ),
      Monotone ρm ∧ Monotone ρp ∧ Tendsto ρm atTop atTop ∧
      ∀ P Q : unitInterval → ℕ, Measurable P → Measurable Q →
        (Set.range P).Finite → (Set.range Q).Finite →
        ρm (maxCondEntropy volume P Q) ≤ ‖f P - f Q‖ ∧
          ‖f P - f Q‖ ≤ ρp (maxCondEntropy volume P Q)

end Statements

end B0116
