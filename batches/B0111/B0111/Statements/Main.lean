module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.RingTheory.PowerSeries.Inverse
public import B0072.Basic
public import B0072.Statements.Main

@[expose] public section

noncomputable section

namespace B0111

open Polynomial Filter Topology

def localFactor {r : ℕ} (M : Matrix (Fin r) (Fin r) ℂ) (N : ℕ) (s : ℂ) : ℂ :=
  (Matrix.det (1 - ((N : ℂ) ^ (-s)) • M))⁻¹

def partialEulerProduct {ι : Type*} {r : ℕ} (q : ℕ) (deg : ι → ℕ)
    (M : ι → Matrix (Fin r) (Fin r) ℂ) (s : ℂ) (x : ℝ) : ℂ :=
  ∏ᶠ v ∈ {v | (q : ℝ) ^ deg v ≤ x}, localFactor (M v) (q ^ deg v) s

def matrixEulerCoeff {d : ℕ} (M : ℕ → Matrix (Fin d) (Fin d) ℂ) : ArithmeticFunction ℂ :=
  ⟨fun n => if n = 0 then 0 else
      n.factorization.prod fun p k =>
        PowerSeries.coeff k (((M p).charpolyRev : PowerSeries ℂ)⁻¹), by simp⟩

def primeCentralPartialProduct {d : ℕ} (M : ℕ → Matrix (Fin d) (Fin d) ℂ) (x : ℝ) : ℂ :=
  ∏ p ∈ (Finset.Iic ⌊x⌋₊).filter Nat.Prime,
    (Matrix.det (1 - ((p : ℂ) ^ (-(1 / 2 : ℂ))) • M p))⁻¹

namespace Statements

/-- R0258 Unitary Euler products of degree 4 over every rational function field with a functional
  equation and zeros on Re s = 3/4 whose central partial products tend to 0: for every finite field
  K with q elements there are unitary 4 × 4 matrices M(v), one for each place v of K(T), that is,
  for each monic irreducible P ∈ K[T] and for the place at infinity (of degree 1), such that, with
  q_v = q^(deg v) and L(s) = (1 - q^(3/4 - s))(1 - q^(1/4 - s)), the product of
  det(1 - M(v) q_v^(-s))^(-1) over all v converges unconditionally to L(s) for Re s > 1,
  q^s L(s) = q^(1 - s) L(1 - s) for all s, the product of det(1 - M(v)² q_v^(-s))^(-1) over all v
  converges unconditionally for Re s > 1/2 to a function holomorphic and without zeros there, the
  product E(x) of det(1 - M(v) q_v^(-1/2))^(-1) over the v with q_v ≤ x satisfies
  |E(x)| ≤ exp(61 - q^(N/4)/N), N = ⌊log x/log q⌋, for x ≥ q, and (log x)^r E(x) tends to 0 as
  x → ∞ for every complex r; the same holds with the monic irreducible P alone in place of all
  places -/
def DeepRiemannHypothesisFailsOverRationalFunctionFields : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (q : ℕ), Fintype.card K = q →
    (∃ (M : Option {P : K[X] // P.Monic ∧ Irreducible P} → Matrix (Fin 4) (Fin 4) ℂ)
      (L : ℂ → ℂ),
      (∀ v, M v ∈ Matrix.unitaryGroup (Fin 4) ℂ) ∧
      (∀ s, L s = (1 - (q : ℂ) ^ (3 / 4 - s)) * (1 - (q : ℂ) ^ (1 / 4 - s))) ∧
      (∀ s : ℂ, 1 < s.re →
        HasProd (fun v => localFactor (M v) (q ^ v.elim 1 fun P => P.1.natDegree) s) (L s)) ∧
      (∀ s, (q : ℂ) ^ s * L s = (q : ℂ) ^ (1 - s) * L (1 - s)) ∧
      (∃ L₂ : ℂ → ℂ, DifferentiableOn ℂ L₂ {s | 1 / 2 < s.re} ∧ ∀ s : ℂ, 1 / 2 < s.re →
        HasProd (fun v => localFactor (M v ^ 2) (q ^ v.elim 1 fun P => P.1.natDegree) s)
          (L₂ s) ∧ L₂ s ≠ 0) ∧
      (∀ x : ℝ, (q : ℝ) ≤ x →
        ‖partialEulerProduct q (fun v => v.elim 1 fun P => P.1.natDegree) M (1 / 2) x‖ ≤
          Real.exp (61 - (q : ℝ) ^ ((⌊Real.log x / Real.log q⌋₊ : ℝ) / 4) /
            ⌊Real.log x / Real.log q⌋₊)) ∧
      ∀ r : ℂ, Tendsto (fun x : ℝ => (Real.log x : ℂ) ^ r *
          partialEulerProduct q (fun v => v.elim 1 fun P => P.1.natDegree) M (1 / 2) x)
          atTop (𝓝 0)) ∧
    ∃ (M : {P : K[X] // P.Monic ∧ Irreducible P} → Matrix (Fin 4) (Fin 4) ℂ) (L : ℂ → ℂ),
      (∀ P, M P ∈ Matrix.unitaryGroup (Fin 4) ℂ) ∧
      (∀ s, L s = (1 - (q : ℂ) ^ (3 / 4 - s)) * (1 - (q : ℂ) ^ (1 / 4 - s))) ∧
      (∀ s : ℂ, 1 < s.re → HasProd (fun P => localFactor (M P) (q ^ P.1.natDegree) s) (L s)) ∧
      (∀ s, (q : ℂ) ^ s * L s = (q : ℂ) ^ (1 - s) * L (1 - s)) ∧
      (∃ L₂ : ℂ → ℂ, DifferentiableOn ℂ L₂ {s | 1 / 2 < s.re} ∧ ∀ s : ℂ, 1 / 2 < s.re →
        HasProd (fun P => localFactor (M P ^ 2) (q ^ P.1.natDegree) s) (L₂ s) ∧ L₂ s ≠ 0) ∧
      (∀ x : ℝ, (q : ℝ) ≤ x →
        ‖partialEulerProduct q (fun P => P.1.natDegree) M (1 / 2) x‖ ≤
          Real.exp (61 - (q : ℝ) ^ ((⌊Real.log x / Real.log q⌋₊ : ℝ) / 4) /
            ⌊Real.log x / Real.log q⌋₊)) ∧
      ∀ r : ℂ, Tendsto (fun x : ℝ => (Real.log x : ℂ) ^ r *
          partialEulerProduct q (fun P => P.1.natDegree) M (1 / 2) x) atTop (𝓝 0)

/-- R0259 A primitive function of degree 5 in the Selberg class with unitary local factors whose
  central partial Euler products have no nonzero limit after any power of log x: there are
  diagonal unitary 5 × 5 matrices M(p), p prime, each with five distinct eigenvalues, such that
  the Dirichlet coefficients a of Π_p det(1 - M(p) p^(-s))^(-1) form a primitive function in the
  Selberg class, Σ a(n) n^(-s) continues to an entire function g of finite order satisfying the
  functional equation of the Selberg class with a gamma factor of degree 5,
  Σ_p |a(p)|²/p < ∞, and for no complex r and no nonzero C does
  (log x)^r Π_{p ≤ x} det(1 - M(p) p^(-1/2))^(-1) tend to C as x → ∞ -/
def DeepRiemannHypothesisFailsOverRationals : Prop :=
  ∃ M : ℕ → Matrix (Fin 5) (Fin 5) ℂ,
    (∀ p : ℕ, p.Prime → M p ∈ Matrix.unitaryGroup (Fin 5) ℂ ∧
      ∃ α : Fin 5 → ℂ, Function.Injective α ∧ M p = Matrix.diagonal α) ∧
    B0072.IsPrimitive (matrixEulerCoeff M) ∧
    ∃ (G : B0072.GammaFactor) (g : ℂ → ℂ), G.degree = 5 ∧
      B0072.HasFunctionalEquation (matrixEulerCoeff M) G 0 g ∧
      Summable (fun p : Nat.Primes => ‖matrixEulerCoeff M p‖ ^ 2 / (p : ℝ)) ∧
      ∀ r C : ℂ, C ≠ 0 → ¬ Tendsto
        (fun x : ℝ => (Real.log x : ℂ) ^ r * primeCentralPartialProduct M x) atTop (𝓝 C)

end Statements

end B0111
