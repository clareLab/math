module

public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.VonNeumannAlgebra.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations

@[expose] public section

namespace B0189

namespace LinearPencil

open Filter Topology Matrix
open scoped ComplexOrder Kronecker

def copies {s : ℕ} {m n : Type*} (k : ℕ) (P : Fin s → Matrix m n ℂ) :
    Fin s → Matrix (m × Fin k) (n × Fin k) ℂ :=
  fun a => Matrix.blockDiagonal fun _ => P a

def directSum {s : ℕ} {m n m' n' : Type*} (P : Fin s → Matrix m n ℂ)
    (Q : Fin s → Matrix m' n' ℂ) : Fin s → Matrix (m ⊕ m') (n ⊕ n') ℂ :=
  fun a => Matrix.fromBlocks (P a) 0 0 (Q a)

def Degenerates {s : ℕ} {m n m' n' : Type*} [Fintype m] [Fintype n]
    (P : Fin s → Matrix m n ℂ) (Q : Fin s → Matrix m' n' ℂ) : Prop :=
  ∃ (h : ℕ) (U : Matrix m' m (Polynomial ℂ)) (V : Matrix n n' (Polynomial ℂ))
    (R : Fin s → Matrix m' n' (Polynomial ℂ)), ∀ a,
      U * (P a).map Polynomial.C * V =
        (Polynomial.X : Polynomial ℂ) ^ h •
          ((Q a).map Polynomial.C + (Polynomial.X : Polynomial ℂ) • R a)

def SpansLinearForms {s : ℕ} {m n : Type*} (P : Fin s → Matrix m n ℂ) : Prop :=
  Submodule.span ℂ (Set.range fun ij : m × n => fun a => P a ij.1 ij.2) = ⊤

abbrev SquareZeroAlgebra (s : ℕ) : Type :=
  MvPolynomial (Fin s) ℂ ⧸
    Ideal.span (Set.range (MvPolynomial.X : Fin s → MvPolynomial (Fin s) ℂ)) ^ 2

noncomputable def pencilMatrix {s : ℕ} {m n : Type*} (P : Fin s → Matrix m n ℂ) :
    Matrix m n (SquareZeroAlgebra s) :=
  fun i j => Ideal.Quotient.mk _ (∑ a, MvPolynomial.C (P a i j) * MvPolynomial.X a)

structure SylvesterRankFunction (R : Type*) [Ring R] where
  toFun : (m n : ℕ) → Matrix (Fin m) (Fin n) R → ℝ
  map_zero : ∀ m n, toFun m n 0 = 0
  map_one : toFun 1 1 1 = 1
  mul_le_left : ∀ {m n k : ℕ} (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin n) (Fin k) R),
    toFun m k (A * B) ≤ toFun m n A
  mul_le_right : ∀ {m n k : ℕ} (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin n) (Fin k) R),
    toFun m k (A * B) ≤ toFun n k B
  map_blockDiagonal : ∀ {m n m' n' : ℕ} (A : Matrix (Fin m) (Fin n) R)
    (B : Matrix (Fin m') (Fin n') R),
    toFun (m + m') (n + n') (Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks A 0 0 B)) = toFun m n A + toFun m' n' B
  le_blockTriangular : ∀ {m n m' n' : ℕ} (A : Matrix (Fin m) (Fin n) R)
    (B : Matrix (Fin m') (Fin n') R) (C : Matrix (Fin m) (Fin n') R),
    toFun m n A + toFun m' n' B ≤ toFun (m + m') (n + n') (Matrix.reindex finSumFinEquiv
      finSumFinEquiv (Matrix.fromBlocks A C 0 B))

def PencilDualityDegeneration : Prop :=
  ∀ (s p q p' q' : ℕ) (P : Fin s → Matrix (Fin p) (Fin q) ℂ)
    (Q : Fin s → Matrix (Fin p') (Fin q') ℂ), 1 ≤ s → SpansLinearForms P → ∃ c : ℝ,
    IsGLB {r : ℝ | ∃ m b : ℕ, 1 ≤ m ∧ 1 ≤ b ∧ Degenerates (copies m P) (copies b Q) ∧
      r = m / b} c ∧
    IsGLB {r : ℝ | ∃ (m b k l : ℕ) (Z : Fin s → Matrix (Fin k) (Fin l) ℂ), 1 ≤ m ∧ 1 ≤ b ∧
      Degenerates (directSum (copies m P) Z) (directSum (copies b Q) Z) ∧ r = m / b} c ∧
    IsGreatest {r : ℝ | ∃ ρ : SylvesterRankFunction (SquareZeroAlgebra s),
      0 < ρ.toFun p q (pencilMatrix P) ∧
      r = ρ.toFun p' q' (pencilMatrix Q) / ρ.toFun p q (pencilMatrix P)} c

end LinearPencil

end B0189
