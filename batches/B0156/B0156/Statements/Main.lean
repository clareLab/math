module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Order.Interval.Finset.Fin

@[expose] public section

namespace B0156

open Matrix
open scoped MatrixOrder ComplexOrder Kronecker

abbrev Config (n : ℕ) : Type := Finset (Fin n)

abbrev Operator (n : ℕ) : Type := Matrix (Config n) (Config n) ℂ

abbrev TwoQubitMatrix : Type := Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ

def bit {n : ℕ} (U : Config n) (i : Fin n) : Fin 2 := if i ∈ U then 1 else 0

def localTerm {n : ℕ} (M : TwoQubitMatrix) (i j : Fin n) : Operator n := fun U V =>
  if U \ {i, j} = V \ {i, j} then M (bit U i, bit U j) (bit V i, bit V j) else 0

def hamiltonian {n : ℕ} (M : TwoQubitMatrix) (H : Finset (Fin n × Fin n))
    (w : Fin n × Fin n → ℝ) : Operator n :=
  ∑ T ∈ H, (w T : ℂ) • localTerm M T.1 T.2

def DistinctPairs {n : ℕ} (H : Finset (Fin n × Fin n)) : Prop := ∀ T ∈ H, T.1 ≠ T.2

def IsSparsifier {n : ℕ} (M : TwoQubitMatrix) (H : Finset (Fin n × Fin n))
    (w₀ w : Fin n × Fin n → ℝ) (ε : ℝ) : Prop :=
  (∀ T, 0 ≤ w T) ∧ (∀ T, T ∉ H → w T = 0) ∧
    ((1 - ε : ℝ) : ℂ) • hamiltonian M H w₀ ≤ hamiltonian M H w ∧
    hamiltonian M H w ≤ ((1 + ε : ℝ) : ℂ) • hamiltonian M H w₀

noncomputable def supportCard {n : ℕ} (H : Finset (Fin n × Fin n)) (w : Fin n × Fin n → ℝ) : ℕ :=
  (H.filter fun T => w T ≠ 0).card

def NonRedundant {n : ℕ} (M : TwoQubitMatrix) (H : Finset (Fin n × Fin n)) : Prop :=
  ∀ T ∈ H, ∃ ψ : Config n → ℂ, (∀ T' ∈ H, T' ≠ T → localTerm M T'.1 T'.2 *ᵥ ψ = 0) ∧
    localTerm M T.1 T.2 *ᵥ ψ ≠ 0

def IsLeftProduct (M : TwoQubitMatrix) : Prop :=
  ∃ (p : Fin 2 → ℂ) (B : Matrix (Fin 2) (Fin 2) ℂ), p ≠ 0 ∧ B.PosSemidef ∧ B ≠ 0 ∧
    M = vecMulVec p (star p) ⊗ₖ B

def IsRightProduct (M : TwoQubitMatrix) : Prop :=
  ∃ (p : Fin 2 → ℂ) (B : Matrix (Fin 2) (Fin 2) ℂ), p ≠ 0 ∧ B.PosSemidef ∧ B ≠ 0 ∧
    M = B ⊗ₖ vecMulVec p (star p)

def HasEntangledRange (M : TwoQubitMatrix) : Prop :=
  ∃ x : Fin 2 × Fin 2 → ℂ, (Matrix.of fun a b => (M *ᵥ x) (a, b)).det ≠ 0

def ExtremeEigenvalues {ι : Type} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) (a b : ℝ) :
    Prop :=
  (a : ℂ) • (1 : Matrix ι ι ℂ) ≤ X ∧ X ≤ (b : ℂ) • (1 : Matrix ι ι ℂ) ∧
    (∃ v ≠ 0, X *ᵥ v = (a : ℂ) • v) ∧ ∃ v ≠ 0, X *ᵥ v = (b : ℂ) • v

def BelowThreshold (M : TwoQubitMatrix) (ε : ℝ) : Prop :=
  (M.PosDef ∧ ∃ a b : ℝ, ExtremeEigenvalues M a b ∧ (1 + ε) * a ^ 2 < (1 - ε) * b ^ 2) ∨
    ∃ (p : Fin 2 → ℂ) (B : Matrix (Fin 2) (Fin 2) ℂ) (a b : ℝ), p ≠ 0 ∧ B.PosDef ∧
      ExtremeEigenvalues B a b ∧ (1 + ε) * a ^ 2 < (1 - ε) * b ^ 2 ∧
      (M = vecMulVec p (star p) ⊗ₖ B ∨ M = B ⊗ₖ vecMulVec p (star p))

def IsWeight {n : ℕ} (u : Fin n → Fin n → ℝ) : Prop :=
  (∀ i j, u i j = u j i) ∧ (∀ i j, 0 ≤ u i j) ∧ ∀ i, u i i = 0

def laplacian {n : ℕ} (u : Fin n → Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ := fun i j =>
  if i = j then ∑ k, u i k else -u i j

def exchangeVector {n : ℕ} (s : Fin n → ℝ) (i j : Fin n) : Fin 2 × Fin 2 → ℂ := fun x =>
  if x = (1, 0) then (s i : ℂ) else if x = (0, 1) then -(s j : ℂ) else 0

def exchangeOperator {n : ℕ} (s : Fin n → ℝ) (u : Fin n → Fin n → ℝ) : Operator n :=
  ∑ i, ∑ j ∈ Finset.Ioi i,
    (u i j : ℂ) • localTerm (vecMulVec (exchangeVector s i j) (star (exchangeVector s i j))) i j

namespace Statements

/-- R0380 Classification of sparsifier sizes for Hamiltonians with one fixed two-qubit term: for a
  positive semidefinite 4 × 4 complex matrix M, a set H of ordered pairs of distinct qubits among n
  qubits and weights w₀ ≥ 0, write H_{w₀} = Σ_{T ∈ H} w₀(T) M_T, where M_T is M on the qubits of T
  tensored with the identity; an ε-sparsifier of H_{w₀} is a weight w ≥ 0 vanishing off H with
  (1 − ε)H_{w₀} ≤ H_w ≤ (1 + ε)H_{w₀} in the Loewner order, and its size is |supp w|; every nonzero
  M is positive definite, is of the form (pp*) ⊗ B or B ⊗ (pp*) for a nonzero p ∈ ℂ² and a nonzero
  positive semidefinite 2 × 2 matrix B, or is singular with a vector of Schmidt rank two in its
  range, and neither product form has such a vector in its range; for 0 < ε < 1 let a and b be the
  least and greatest eigenvalues of M in the positive definite case and of B in the product cases,
  and put f = (1 − ε)b² − (1 + ε)a² and, for f > 0, x₀ = f/(f + 2εab); for positive definite M,
  every H_{w₀} has an ε-sparsifier of size at most ⌈3(b/a)(n + 3)/ε²⌉, and of size at most one if
  f ≤ 0, while if f > 0, for every n ≥ 2 some H with unit weights has no ε-sparsifier of size below
  x₀⌊n/2⌋; for M = (pp*) ⊗ B or M = B ⊗ (pp*) with p and B as above and n ≥ 2: if B is positive
  definite and f ≤ 0, every H_{w₀} has an ε-sparsifier of size at most n and some H with unit
  weights has none of size below ⌊n/2⌋; if f > 0, some H with unit weights has none of size below
  x₀⌊n/2⌋⌈n/2⌉; for singular M with a vector of Schmidt rank two in its range there is C such that
  for all n ≥ 2 and 0 < ε < 1 every H with unit weights has an ε-sparsifier of size at most
  Cn log⁷(2n)/ε², every H_{w₀} has one of size at most Cn log⁸(2n)/ε², and some H with unit weights
  has none of size below ⌊n/2⌋ -/
def SparsifierSizeClassification : Prop :=
  (∀ M : TwoQubitMatrix, M.PosSemidef → M ≠ 0 →
    (M.PosDef ∨ IsLeftProduct M ∨ IsRightProduct M ∨ (M.det = 0 ∧ HasEntangledRange M)) ∧
    (HasEntangledRange M → ¬ IsLeftProduct M ∧ ¬ IsRightProduct M)) ∧
  (∀ (M : TwoQubitMatrix) (a b ε : ℝ), M.PosDef → ExtremeEigenvalues M a b → 0 < ε → ε < 1 →
    ∀ (n : ℕ) (H : Finset (Fin n × Fin n)), DistinctPairs H →
    ∀ w₀ : Fin n × Fin n → ℝ, (∀ T, 0 ≤ w₀ T) →
    ∃ w, IsSparsifier M H w₀ w ε ∧ (supportCard H w : ℝ) ≤ ⌈3 * (b / a) * (n + 3) / ε ^ 2⌉) ∧
  (∀ (M : TwoQubitMatrix) (a b ε : ℝ), M.PosDef → ExtremeEigenvalues M a b → 0 < ε → ε < 1 →
    (1 - ε) * b ^ 2 ≤ (1 + ε) * a ^ 2 → ∀ (n : ℕ) (H : Finset (Fin n × Fin n)),
    DistinctPairs H → ∀ w₀ : Fin n × Fin n → ℝ, (∀ T, 0 ≤ w₀ T) →
    ∃ w, IsSparsifier M H w₀ w ε ∧ supportCard H w ≤ 1) ∧
  (∀ (M : TwoQubitMatrix) (a b ε : ℝ), M.PosDef → ExtremeEigenvalues M a b → 0 < ε → ε < 1 →
    (1 + ε) * a ^ 2 < (1 - ε) * b ^ 2 → ∀ n : ℕ, 2 ≤ n →
    ∃ H : Finset (Fin n × Fin n), DistinctPairs H ∧ ∀ w, IsSparsifier M H 1 w ε →
      ((1 - ε) * b ^ 2 - (1 + ε) * a ^ 2) /
          ((1 - ε) * b ^ 2 - (1 + ε) * a ^ 2 + 2 * ε * a * b) * ((n / 2 : ℕ) : ℝ) ≤
        (supportCard H w : ℝ)) ∧
  (∀ (p : Fin 2 → ℂ) (B : Matrix (Fin 2) (Fin 2) ℂ) (a b ε : ℝ), p ≠ 0 → B.PosDef →
    ExtremeEigenvalues B a b → 0 < ε → ε < 1 → (1 - ε) * b ^ 2 ≤ (1 + ε) * a ^ 2 →
    ∀ n : ℕ, 2 ≤ n → ∀ M ∈ ({vecMulVec p (star p) ⊗ₖ B, B ⊗ₖ vecMulVec p (star p)} :
      Set TwoQubitMatrix),
    (∀ H : Finset (Fin n × Fin n), DistinctPairs H → ∀ w₀ : Fin n × Fin n → ℝ,
      (∀ T, 0 ≤ w₀ T) → ∃ w, IsSparsifier M H w₀ w ε ∧ supportCard H w ≤ n) ∧
    ∃ H : Finset (Fin n × Fin n), DistinctPairs H ∧
      ∀ w, IsSparsifier M H 1 w ε → n / 2 ≤ supportCard H w) ∧
  (∀ (p : Fin 2 → ℂ) (B : Matrix (Fin 2) (Fin 2) ℂ) (a b ε : ℝ), p ≠ 0 → B.PosSemidef →
    B ≠ 0 → ExtremeEigenvalues B a b → 0 < ε → ε < 1 → (1 + ε) * a ^ 2 < (1 - ε) * b ^ 2 →
    ∀ n : ℕ, 2 ≤ n → ∀ M ∈ ({vecMulVec p (star p) ⊗ₖ B, B ⊗ₖ vecMulVec p (star p)} :
      Set TwoQubitMatrix),
    ∃ H : Finset (Fin n × Fin n), DistinctPairs H ∧ ∀ w, IsSparsifier M H 1 w ε →
      ((1 - ε) * b ^ 2 - (1 + ε) * a ^ 2) /
          ((1 - ε) * b ^ 2 - (1 + ε) * a ^ 2 + 2 * ε * a * b) *
          (((n / 2 : ℕ) : ℝ) * (((n + 1) / 2 : ℕ) : ℝ)) ≤ (supportCard H w : ℝ)) ∧
  (∀ M : TwoQubitMatrix, M.PosSemidef → M.det = 0 → HasEntangledRange M →
    ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n → ∀ ε : ℝ, 0 < ε → ε < 1 →
      (∀ H : Finset (Fin n × Fin n), DistinctPairs H → ∃ w, IsSparsifier M H 1 w ε ∧
        (supportCard H w : ℝ) ≤ C * n * Real.log (2 * n) ^ 7 / ε ^ 2) ∧
      (∀ H : Finset (Fin n × Fin n), DistinctPairs H → ∀ w₀ : Fin n × Fin n → ℝ,
        (∀ T, 0 ≤ w₀ T) → ∃ w, IsSparsifier M H w₀ w ε ∧
          (supportCard H w : ℝ) ≤ C * n * Real.log (2 * n) ^ 8 / ε ^ 2) ∧
      ∃ H : Finset (Fin n × Fin n), DistinctPairs H ∧
        ∀ w, IsSparsifier M H 1 w ε → n / 2 ≤ supportCard H w)

/-- R0381 Sparsification against non-redundancy for one fixed two-qubit term: with H_{w₀},
  ε-sparsifiers and their sizes as in R0380, let M be a nonzero positive semidefinite 4 × 4 complex
  matrix and 0 < ε < 1; call a set H' of ordered pairs of distinct qubits among n qubits
  non-redundant when for every T ∈ H' some vector is annihilated by M_{T'} for every T' ∈ H' other
  than T but not by M_T, and call (M, ε) below the threshold if either M is positive definite with
  f(M) > 0 or M ∈ {(pp*) ⊗ B, B ⊗ (pp*)} for some nonzero p ∈ ℂ² and positive definite 2 × 2 matrix
  B with f(B) > 0, where f(X) = (1 − ε)λ_max(X)² − (1 + ε)λ_min(X)²; if (M, ε) is not below the
  threshold, there is C such that for every n ≥ 2 every H with unit weights has an ε-sparsifier of
  size at most C log⁷(2n)|H'| for some non-redundant H' among n qubits; if (M, ε) is below the
  threshold, there is c > 0 such that for every n ≥ 2 some H with unit weights has no ε-sparsifier
  of size below cn|H'| for any non-redundant H' among n qubits -/
def SparsificationVersusNonRedundancy : Prop :=
  ∀ M : TwoQubitMatrix, M.PosSemidef → M ≠ 0 → ∀ ε : ℝ, 0 < ε → ε < 1 →
    (¬ BelowThreshold M ε → ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n → ∀ H : Finset (Fin n × Fin n),
      DistinctPairs H → ∃ w, IsSparsifier M H 1 w ε ∧ ∃ H' : Finset (Fin n × Fin n),
        DistinctPairs H' ∧ NonRedundant M H' ∧
        (supportCard H w : ℝ) ≤ C * Real.log (2 * n) ^ 7 * H'.card) ∧
    (BelowThreshold M ε → ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n → ∃ H : Finset (Fin n × Fin n),
      DistinctPairs H ∧ ∀ w, IsSparsifier M H 1 w ε → ∀ H' : Finset (Fin n × Fin n),
        DistinctPairs H' → NonRedundant M H' → c * n * H'.card ≤ (supportCard H w : ℝ))

/-- R0382 Comparison of biased exchange operators through random walks, extending R0281 on qubits:
  for all m, n ∈ ℕ, every s : {1, …, n} → [1, (8/7)^{m/2}] and all symmetric nonnegative weights
  u_ij, w_ij (1 ≤ i, j ≤ n) with zero diagonal whose Laplacians satisfy L_u ≤ L_w,
  Σ_{i<j} u_ij D_ij ≤ 146(128/49)^m Σ_{i<j} w_ij D_ij in the Loewner order on (ℂ²)^⊗n, where D_ij is
  yy* for y = s_i|10⟩ − s_j|01⟩ on qubits i and j tensored with the identity -/
def BiasedExchangeComparison : Prop :=
  ∀ (m n : ℕ) (s : Fin n → ℝ), (∀ i, 1 ≤ s i ∧ s i ≤ Real.sqrt (8 / 7) ^ m) →
    ∀ u w : Fin n → Fin n → ℝ, IsWeight u → IsWeight w → laplacian u ≤ laplacian w →
    exchangeOperator s u ≤ ((146 * (128 / 49) ^ m : ℝ) : ℂ) • exchangeOperator s w

end Statements

end B0156
