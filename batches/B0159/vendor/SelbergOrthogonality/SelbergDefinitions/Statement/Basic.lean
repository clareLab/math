module

public import Mathlib.NumberTheory.LSeries.Convolution
public import Mathlib.NumberTheory.LSeries.Convergence
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.Order.Filter.Finite

@[expose] public section

noncomputable section

open Filter Finset
open scoped ComplexConjugate

namespace Selberg

abbrev Coeff := ArithmeticFunction ℂ

def FiniteOrder (g : ℂ → ℂ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ d : ℕ, ∀ s : ℂ, ‖g s‖ ≤ Real.exp (C * (1 + ‖s‖) ^ d)

structure Archimedean where
  Q : ℝ
  hQ : 0 < Q
  r : ℕ
  weight : Fin r → ℝ
  shift : Fin r → ℂ
  hw : ∀ j, 0 < weight j
  hs : ∀ j, 0 ≤ (shift j).re
  root : ℂ
  hr : ‖root‖ = 1

def Archimedean.degree (A : Archimedean) : ℝ := 2 * ∑ j, A.weight j

def Archimedean.factor (A : Archimedean) (s : ℂ) : ℂ :=
  (A.Q : ℂ) ^ s * ∏ j, Complex.Gamma (A.weight j * s + A.shift j)

structure Continuation (a : Coeff) (A : Archimedean) (m : ℕ) (g : ℂ → ℂ) : Prop where
  entire : Differentiable ℂ g
  order : FiniteOrder g
  series : ∀ s : ℂ, 1 < s.re → LSeriesHasSum a s (g s / (s - 1) ^ m)
  equation : ∀ s : ℂ, 0 < s.re → s.re < 1 →
    A.factor s * (g s / (s - 1) ^ m) =
      A.root * conj (A.factor (1 - conj s) *
        (g (1 - conj s) / ((1 - conj s) - 1) ^ m))

def Ramanujan (a : Coeff) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ, ‖a n‖ ≤ C * (n : ℝ) ^ ε

def logTerm (b : ℕ → ℕ → ℂ) (s : ℂ) (i : Nat.Primes × ℕ) : ℂ :=
  b i.1.val (i.2 + 1) * ((i.1.val : ℂ) ^ (-s)) ^ (i.2 + 1)

def GlobalEuler (a : Coeff) : Prop :=
  ∃ (θ C : ℝ) (b : ℕ → ℕ → ℂ), θ < 1 / 2 ∧ 0 < C ∧
    (∀ p : ℕ, p.Prime → ∀ j : ℕ, 0 < j → ‖b p j‖ ≤ C * (p : ℝ) ^ ((j : ℝ) * θ)) ∧
    ∀ s : ℂ, 1 < s.re → Summable (logTerm b s) ∧
      LSeries a s = Complex.exp (∑' i, logTerm b s i)

def SelbergClass (a : Coeff) : Prop :=
  a 1 = 1 ∧ Ramanujan a ∧ GlobalEuler a ∧
    ∃ (A : Archimedean) (m : ℕ) (g : ℂ → ℂ), Continuation a A m g

def PrimitiveFunction (a : Coeff) : Prop :=
  SelbergClass a ∧ a ≠ 1 ∧ ∀ b c, SelbergClass b → SelbergClass c →
    a = b * c → b = 1 ∨ c = 1

def HasDegree (a : Coeff) (d : ℝ) : Prop :=
  ∃ (A : Archimedean) (m : ℕ) (g : ℂ → ℂ), Continuation a A m g ∧ A.degree = d

def IsEntire (a : Coeff) : Prop :=
  ∃ (A : Archimedean) (g : ℂ → ℂ), Continuation a A 0 g

def SameEntireFE {ι : Type*} (d : ℝ) (F : ι → Coeff) : Prop :=
  ∃ A : Archimedean, A.degree = d ∧ ∀ i, ∃ g : ℂ → ℂ, Continuation (F i) A 0 g

def RealCoeff (a : Coeff) : Prop := ∀ n : ℕ, (a n).im = 0

def RiemannHypothesis (a : Coeff) : Prop :=
  ∃ (A : Archimedean) (m : ℕ) (g : ℂ → ℂ), Continuation a A m g ∧
    ∀ s : ℂ, 0 < s.re → s.re < 1 → g s = 0 → s.re = 1 / 2

def Lindelof (a : Coeff) : Prop :=
  ∃ (A : Archimedean) (m : ℕ) (g : ℂ → ℂ), Continuation a A m g ∧
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ t : ℝ,
      ‖g (1 / 2 + t * Complex.I) / (1 / 2 + t * Complex.I - 1) ^ m‖ ≤ C * (2 + |t|) ^ ε

def primesTo (x : ℝ) : Finset ℕ := (Icc 1 ⌊x⌋₊).filter Nat.Prime

def corr (a b : Coeff) (x : ℝ) : ℂ :=
  ∑ p ∈ primesTo x, a p * conj (b p) / (p : ℂ)

def loglog (x : ℝ) : ℝ := Real.log (Real.log x)

def SumAsymp (a b : Coeff) (c : ℂ) (f : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ x : ℝ in atTop, ‖corr a b x - c * f x‖ ≤ C

def eulerCoeff (P : ℕ → PowerSeries ℂ) : Coeff :=
  ⟨fun n => if n = 0 then 0 else n.factorization.prod fun p k => PowerSeries.coeff k (P p),
    by simp⟩

def unitFactor {d : ℕ} (α : Fin d → ℂ) : PowerSeries ℂ :=
  (∏ j, (1 - PowerSeries.C (α j) * PowerSeries.X))⁻¹

def UnitEuler (d : ℕ) (a : Coeff) (α : ℕ → Fin d → ℂ) : Prop :=
  (∀ p : ℕ, p.Prime → (∀ j, ‖α p j‖ = 1) ∧ Function.Injective (α p)) ∧
    a = eulerCoeff fun p => unitFactor (α p)

def PolynomialEuler (a : Coeff) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ (n : ℕ) (α : Fin n → ℂ), ∀ k : ℕ, a (p ^ k) = PowerSeries.coeff k (unitFactor α)

def LinearEuler (a : Coeff) : Prop :=
  a = eulerCoeff fun p => 1 + PowerSeries.C (a p) * PowerSeries.X

structure PrimChar where
  q : ℕ
  pos : 0 < q
  χ : DirichletCharacter ℂ q
  prim : χ.IsPrimitive

def PrimChar.one : PrimChar := ⟨1, Nat.one_pos, 1, DirichletCharacter.isPrimitive_one_level_one⟩

def twist (a : Coeff) (χ : PrimChar) : Coeff :=
  ⟨fun n => a n * χ.χ n, by simp⟩

def charGaussSum (χ : PrimChar) : ℂ :=
  ∑ a ∈ range χ.q, χ.χ a * Complex.exp (2 * Real.pi * Complex.I * a / χ.q)

def parity (χ : PrimChar) : ℕ := if χ.χ (-1) = 1 then 0 else 1

def weightK (d L j : ℕ) : ℕ := 2 * L + 2 * j + d % 2

def twistE (d : ℕ) (χ : PrimChar) : ℕ := (d / 2 + parity χ) % 2

def twistGammaFactor (d L : ℕ) (χ : PrimChar) (s : ℂ) : ℂ :=
  Complex.Gammaℝ (s + twistE d χ) ^ (d % 2) *
    ∏ j ∈ Icc 1 (d / 2), Complex.Gammaℂ (s + ((weightK d L j : ℂ) - 1) / 2)

def twistRoot (d L : ℕ) (χ : PrimChar) : ℂ :=
  Complex.I ^ (-((∑ j ∈ Icc 1 (d / 2), weightK d L j) + d % 2 * twistE d χ : ℕ) : ℤ) *
    (charGaussSum χ / (Real.sqrt χ.q : ℂ)) ^ d

def TwistCompletion (d L : ℕ) (χ : PrimChar) (a : Coeff) (Λ : ℂ → ℂ) : Prop :=
  Differentiable ℂ Λ ∧
    (∀ s : ℂ, 1 < s.re →
      Λ s = (χ.q : ℂ) ^ ((d : ℂ) * s / 2) * twistGammaFactor d L χ s * LSeries (twist a χ) s) ∧
    ∀ s : ℂ, Λ s = twistRoot d L χ * conj (Λ (1 - conj s))

def BoundedStrips (Λ : ℂ → ℂ) : Prop :=
  ∀ σ₁ σ₂ : ℝ, ∃ C : ℝ, ∀ s : ℂ, σ₁ ≤ s.re → s.re ≤ σ₂ → ‖Λ s‖ ≤ C

def zeroCount (g : ℂ → ℂ) (σ T : ℝ) : ℝ :=
  ∑ᶠ (ρ : ℂ) (_ : g ρ = 0 ∧ σ ≤ ρ.re ∧ T ≤ ρ.im ∧ ρ.im ≤ 2 * T), (analyticOrderNatAt g ρ : ℝ)

def simpleZeroCount (g : ℂ → ℂ) (σ T : ℝ) : ℝ :=
  ({ρ : ℂ | g ρ = 0 ∧ σ ≤ ρ.re ∧ T ≤ ρ.im ∧ ρ.im ≤ 2 * T ∧ analyticOrderAt g ρ = 1}.ncard : ℝ)

end Selberg
