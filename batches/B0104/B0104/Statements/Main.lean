module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.LinearAlgebra.Matrix.Rank
public import B0001.Statements.PNP

@[expose] public section

namespace B0104.Statements

open Finset B0001.Statements.PNP
open scoped Classical

universe u v w

/-- R0242 The sum of the k largest squared singular values is at most the mass of the rows met by at
  most k columns: for finite sets I, J, every real I × J matrix W and every natural number k there
  is a set B of at most k columns with σ_1² + ⋯ + σ_k² ≤ Σ_i Σ_j W_ij², the outer sum over the rows
  i with W_ij ≠ 0 for some j ∈ B, where σ_1 ≥ σ_2 ≥ ⋯ are the singular values of W followed by zeros
  -/
def SingularValueCoverage : Prop :=
  ∀ (I : Type u) (J : Type v) [Fintype I] [Fintype J] (W : Matrix I J ℝ) (k : ℕ),
    ∃ B : Finset J, B.card ≤ k ∧
      ∑ l ∈ range k, (Matrix.toEuclideanLin W).singularValues l ^ 2 ≤
        ∑ i ∈ univ.filter (fun i => ∃ j ∈ B, W i j ≠ 0), ∑ j, W i j ^ 2

/-- R0243 Support-restricted approximation with two bounded unfolding ranks is weighted coverage
  by one rectangle: let I, J, K be finite sets, A a relation between I and J × K, a : I → ℝ with
  A i t for some t whenever a_i ≠ 0, r, s natural numbers and D a real number. There are real
  I × (J × K) matrices W and M with a_i² ≤ Σ_t W_it² and (W_it ≠ 0 → A i t) for all i and t,
  the matrix ((i, k), j) ↦ M_{i,(j,k)} of rank at most r, the matrix ((i, j), k) ↦ M_{i,(j,k)}
  of rank at most s and Σ_{i,t} (W_it − M_it)² ≤ D if and only if there are sets B ⊆ J and
  C ⊆ K with |B| ≤ r, |C| ≤ s and the sum of a_i² over the rows i with A i t false for all
  t ∈ B × C at most D -/
def RectangleCoverage : Prop :=
  ∀ (I : Type u) (J : Type v) (K : Type w) [Fintype I] [Fintype J] [Fintype K]
    (A : I → J × K → Prop) (a : I → ℝ), (∀ i, a i ≠ 0 → ∃ t, A i t) → ∀ (r s : ℕ) (D : ℝ),
      (∃ W M : Matrix I (J × K) ℝ, (∀ i, a i ^ 2 ≤ ∑ t, W i t ^ 2 ∧ ∀ t, W i t ≠ 0 → A i t) ∧
          (Matrix.of fun (p : I × K) (j : J) => M p.1 (j, p.2)).rank ≤ r ∧
          (Matrix.of fun (p : I × J) (k : K) => M p.1 (p.2, k)).rank ≤ s ∧
          ∑ i, ∑ t, (W i t - M i t) ^ 2 ≤ D) ↔
        ∃ (B : Finset J) (C : Finset K), B.card ≤ r ∧ C.card ≤ s ∧
          ∑ i ∈ univ.filter (fun i => ∀ t ∈ B ×ˢ C, ¬ A i t), a i ^ 2 ≤ D

def encInstance (m n r d : ℕ) (A : Fin m → Fin n → Bool) : Word :=
  List.replicate m true ++ [false] ++ List.replicate n true ++ [false] ++
    List.replicate r true ++ [false] ++ List.replicate d true ++ [false] ++
      (List.finRange m).flatMap fun i => (List.finRange n).map (A i)

def SupportRestrictedLang (S : Set ℕ) : Lang := fun x =>
  ∃ (m n r d : ℕ) (A : Fin m → Fin n → Bool), d ∈ S ∧ encInstance m n r d A = x ∧
    ∃ W M : Matrix (Fin m) (Fin n) ℝ, (∀ i, 1 ≤ ∑ j, W i j ^ 2 ∧ ∀ j, W i j ≠ 0 → A i j = true) ∧
      M.rank ≤ r ∧ ∑ i, ∑ j, (W i j - M i j) ^ 2 ≤ d

/-- R0244 Support-restricted low-rank approximation is NP-hard already with error zero: encode
  natural numbers m, n, r, d and an m × n 0/1 matrix A as m, n, r and d in unary, each followed by a
  0, then the entries of A row by row. For every set S of natural numbers with 0 ∈ S, the language
  of the encodings with d ∈ S for which some real m × n matrix W with every row of squared Euclidean
  norm at least 1 and W_ij = 0 whenever A_ij = 0 has squared Frobenius distance at most d from a
  real matrix of rank at most r is NP-hard under polynomial-time many-one reductions -/
def SupportRestrictedNPHard : Prop :=
  ∀ S : Set ℕ, 0 ∈ S → NPHard (SupportRestrictedLang S)

end B0104.Statements
