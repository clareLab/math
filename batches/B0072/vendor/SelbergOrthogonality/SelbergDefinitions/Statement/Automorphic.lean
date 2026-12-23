module

public import SelbergDefinitions.Statement.Basic
public import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Data.Matrix.Basis
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

@[expose] public section

noncomputable section

open Filter Finset IsDedekindDomain
open scoped ContDiff

namespace Selberg

abbrev FiniteAdeles := FiniteAdeleRing ℤ ℚ

abbrev AdelicGL (n : ℕ) := GL (Fin n) ℝ × GL (Fin n) FiniteAdeles

def rationalPoint {n : ℕ} (γ : GL (Fin n) ℚ) : AdelicGL n :=
  (Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) γ,
    Matrix.GeneralLinearGroup.map (algebraMap ℚ FiniteAdeles) γ)

def rightFinite {n : ℕ} (h : GL (Fin n) FiniteAdeles) (φ : AdelicGL n → ℂ) : AdelicGL n → ℂ :=
  fun g => φ (g.1, g.2 * h)

def rightReal {n : ℕ} (k : GL (Fin n) ℝ) (φ : AdelicGL n → ℂ) : AdelicGL n → ℂ :=
  fun g => φ (g.1 * k, g.2)

def IsOrthogonal {n : ℕ} (k : GL (Fin n) ℝ) : Prop :=
  (k : Matrix (Fin n) (Fin n) ℝ).transpose * k = 1

def expGL {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) : GL (Fin n) ℝ :=
  (Matrix.isUnit_exp X).unit

def lieDeriv {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) (φ : AdelicGL n → ℂ) : AdelicGL n → ℂ :=
  fun g => deriv (fun t : ℝ => φ (g.1 * expGL (t • X), g.2)) 0

def casimir {n : ℕ} (k : ℕ) (φ : AdelicGL n → ℂ) : AdelicGL n → ℂ :=
  ∑ i : Fin k → Fin n,
    (List.ofFn fun r : Fin k => lieDeriv (Matrix.single (i r) (i (finRotate k r)) (1 : ℝ))).foldr
      (fun D acc => D ∘ acc) id φ

def realHeight {n : ℕ} (g : GL (Fin n) ℝ) : ℝ :=
  1 + ∑ i, ∑ j, (|(g : Matrix (Fin n) (Fin n) ℝ) i j| + |((g⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) i j|)

open Classical in
structure IsAutomorphicForm {n : ℕ} (φ : AdelicGL n → ℂ) : Prop where
  rational : ∀ (γ : GL (Fin n) ℚ) (g : AdelicGL n), φ (rationalPoint γ * g) = φ g
  smooth : ∀ h : GL (Fin n) FiniteAdeles,
    ContDiffOn ℝ ∞ (fun M : Fin n → Fin n → ℝ =>
      if hM : IsUnit (Matrix.of M) then φ (hM.unit, h) else 0) {M | IsUnit (Matrix.of M)}
  locallyConstant : ∃ U : Subgroup (GL (Fin n) FiniteAdeles),
    IsOpen (U : Set (GL (Fin n) FiniteAdeles)) ∧ ∀ h ∈ U, rightFinite h φ = φ
  kFinite : FiniteDimensional ℂ
    (Submodule.span ℂ {ψ | ∃ k : GL (Fin n) ℝ, IsOrthogonal k ∧ ψ = rightReal k φ})
  zFinite : ∃ W : Submodule ℂ (AdelicGL n → ℂ), FiniteDimensional ℂ W ∧ φ ∈ W ∧
    ∀ k : ℕ, 1 ≤ k → k ≤ n → ∀ ψ ∈ W, casimir k ψ ∈ W
  moderate : ∀ h : GL (Fin n) FiniteAdeles, ∃ (C : ℝ) (N : ℕ), ∀ g : GL (Fin n) ℝ,
    ‖φ (g, h)‖ ≤ C * realHeight g ^ N

def IsStable {n : ℕ} (V : Submodule ℂ (AdelicGL n → ℂ)) : Prop :=
  (∀ φ ∈ V, ∀ h, rightFinite h φ ∈ V) ∧ (∀ φ ∈ V, ∀ k, IsOrthogonal k → rightReal k φ ∈ V) ∧
    ∀ φ ∈ V, ∀ X, lieDeriv X φ ∈ V

def IsAutomorphicRep {n : ℕ} (V W : Submodule ℂ (AdelicGL n → ℂ)) : Prop :=
  (∀ φ ∈ V, IsAutomorphicForm φ) ∧ IsStable V ∧ IsStable W ∧ W < V ∧
    ∀ U : Submodule ℂ (AdelicGL n → ℂ), IsStable U → W ≤ U → U ≤ V → U = W ∨ U = V

def localComponent {n : ℕ} (v : HeightOneSpectrum ℤ) (h : GL (Fin n) FiniteAdeles) :
    Matrix (Fin n) (Fin n) (v.adicCompletion ℚ) :=
  (h : Matrix (Fin n) (Fin n) FiniteAdeles).map fun x => x v

def localMaximalCompact {n : ℕ} (v : HeightOneSpectrum ℤ) : Set (GL (Fin n) FiniteAdeles) :=
  {h | (∀ w, w ≠ v → localComponent w h = 1) ∧
    (∀ i j, localComponent v h i j ∈ v.adicCompletionIntegers ℚ) ∧
    ∀ i j, localComponent v h⁻¹ i j ∈ v.adicCompletionIntegers ℚ}

def heckePoint {n : ℕ} (v : HeightOneSpectrum ℤ) (p k : ℕ) : Set (GL (Fin n) FiniteAdeles) :=
  {h | (∀ w, w ≠ v → localComponent w h = 1) ∧
    localComponent v h = Matrix.diagonal fun i : Fin n =>
      if (i : ℕ) < k then ((p : ℚ) : v.adicCompletion ℚ) else 1}

def heckeDoubleCoset {n : ℕ} (v : HeightOneSpectrum ℤ) (p k : ℕ) : Set (GL (Fin n) FiniteAdeles) :=
  {h | ∃ κ₁ ∈ localMaximalCompact v, ∃ κ₂ ∈ localMaximalCompact v, ∃ t ∈ heckePoint v p k,
    h = κ₁ * t * κ₂}

def IsCosetReps {n : ℕ} (v : HeightOneSpectrum ℤ) (p k : ℕ) (R : Finset (GL (Fin n) FiniteAdeles)) :
    Prop :=
  (∀ r ∈ R, r ∈ heckeDoubleCoset v p k) ∧
    ∀ h ∈ heckeDoubleCoset v p k, ∃! r, r ∈ R ∧ r⁻¹ * h ∈ localMaximalCompact v

def InvariantModulo {n : ℕ} (W : Submodule ℂ (AdelicGL n → ℂ)) (S : Set (GL (Fin n) FiniteAdeles))
    (φ : AdelicGL n → ℂ) : Prop :=
  ∀ κ ∈ S, rightFinite κ φ - φ ∈ W

def UnramifiedAt {n : ℕ} (V W : Submodule ℂ (AdelicGL n → ℂ)) (p : ℕ) : Prop :=
  ∀ v : HeightOneSpectrum ℤ, v.asIdeal = Ideal.span {(p : ℤ)} →
    ∃ φ ∈ V, φ ∉ W ∧ InvariantModulo W (localMaximalCompact v) φ

def SatakeAt {n : ℕ} (V W : Submodule ℂ (AdelicGL n → ℂ)) (p : ℕ) (β : Fin n → ℂ) : Prop :=
  UnramifiedAt V W p ∧ ∀ v : HeightOneSpectrum ℤ, v.asIdeal = Ideal.span {(p : ℤ)} →
    ∀ φ ∈ V, InvariantModulo W (localMaximalCompact v) φ →
    ∀ k : ℕ, 1 ≤ k → k ≤ n → ∀ R : Finset (GL (Fin n) FiniteAdeles), IsCosetReps v p k R →
      (∑ r ∈ R, rightFinite r φ) -
          ((((p : ℝ) ^ ((k * (n - k) : ℕ) / 2 : ℝ) : ℝ) : ℂ) *
            (univ.val.map β).esymm k) • φ ∈ W

def NearlyAutomorphic (S : ℕ → Multiset ℂ) : Prop :=
  ∃ (n : ℕ) (V W : Submodule ℂ (AdelicGL n → ℂ)), IsAutomorphicRep V W ∧
    ∀ᶠ p in atTop, p.Prime → ∃ β : Fin n → ℂ, univ.val.map β = S p ∧ SatakeAt V W p β

end Selberg
