module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

namespace B0164.Statements

universe u

/-- R0405 Rank distance exactly rq(q + 1)/2 from the centralizer in R0231: for every field F and all
  q, r ≥ 1 there are n × n matrices A and B over F with n = rq(q + 1), minimal polynomial of A equal
  to t^(2q) and rank(AB − BA) = r such that the least value of rank(B − B′) over all n × n matrices
  B′ over F commuting with A is rq(q + 1)/2, and rank(A − A′) = rq for some n × n matrix A′ over F
  commuting with B -/
def NilpotentCentralizerDistanceExact : Prop :=
  ∀ (F : Type u) [Field F] (q r : ℕ), 1 ≤ q → 1 ≤ r →
    ∃ A B : Matrix (Fin (r * q * (q + 1))) (Fin (r * q * (q + 1))) F,
      minpoly F A = Polynomial.X ^ (2 * q) ∧ (A * B - B * A).rank = r ∧
      IsLeast {k : ℕ | ∃ B' : Matrix (Fin (r * q * (q + 1))) (Fin (r * q * (q + 1))) F,
        A * B' = B' * A ∧ (B - B').rank = k} (r * q * (q + 1) / 2) ∧
      ∃ A' : Matrix (Fin (r * q * (q + 1))) (Fin (r * q * (q + 1))) F, A' * B = B * A' ∧
        (A - A').rank = r * q

/-- R0406 Rank distance exactly rq(q + 1)/2 from the centralizer as in R0231 with B invertible,
  attained by an invertible matrix: for every field F and all q, r ≥ 1 such that r ≥ 2 or F has an
  element other than 0 and 1 there are n × n matrices A and B over F with n = rq(q + 1), minimal
  polynomial of A equal to t^(2q), B invertible and rank(AB − BA) = r such that the least value of
  rank(B − B′) over all n × n matrices B′ over F commuting with A is rq(q + 1)/2, and this minimum
  is attained by an invertible B′ -/
def InvertibleNilpotentCentralizerDistanceExact : Prop :=
  ∀ (F : Type u) [Field F] (q r : ℕ), 1 ≤ q → 1 ≤ r → (2 ≤ r ∨ ∃ a : F, a ≠ 0 ∧ a ≠ 1) →
    ∃ A B : Matrix (Fin (r * q * (q + 1))) (Fin (r * q * (q + 1))) F,
      minpoly F A = Polynomial.X ^ (2 * q) ∧ IsUnit B ∧ (A * B - B * A).rank = r ∧
      IsLeast {k : ℕ | ∃ B' : Matrix (Fin (r * q * (q + 1))) (Fin (r * q * (q + 1))) F,
        A * B' = B' * A ∧ (B - B').rank = k} (r * q * (q + 1) / 2) ∧
      ∃ B' : Matrix (Fin (r * q * (q + 1))) (Fin (r * q * (q + 1))) F,
        IsUnit B' ∧ A * B' = B' * A ∧ (B - B').rank = r * q * (q + 1) / 2

/-- R0407 Factor at least ⌊d/2⌋(⌊d/2⌋ + 1)/2 in R0109 and R0110 already for minimal polynomial t^d
  and invertible B, so none linear in d: for every field F and every d ≥ 2, all real numbers c and h
  such that for every n and all n × n matrices A and B over F with minimal polynomial of A equal to
  t^d and B invertible some n × n matrix B′ over F commutes with A and has rank(B − B′) ≤
  c·rank(AB − BA) + h satisfy c ≥ ⌊d/2⌋(⌊d/2⌋ + 1)/2; and for every field F there are no C ∈ ℝ and
  h : ℕ → ℝ such that for all d ≥ 1, every n and all n × n matrices A and B over F with minimal
  polynomial of A equal to t^d and B invertible some n × n matrix B′ over F commutes with A and has
  rank(B − B′) ≤ C·d·rank(AB − BA) + h(d) -/
def CentralizerDistanceDegreeLowerBound : Prop :=
  (∀ (F : Type u) [Field F] (d : ℕ), 2 ≤ d →
    ∀ c h : ℝ, (∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) F), minpoly F A = Polynomial.X ^ d →
        IsUnit B → ∃ B' : Matrix (Fin n) (Fin n) F, A * B' = B' * A ∧
          ((B - B').rank : ℝ) ≤ c * (A * B - B * A).rank + h) →
      ((d / 2 * (d / 2 + 1) : ℕ) : ℝ) / 2 ≤ c) ∧
  ∀ (F : Type u) [Field F], ¬∃ (C : ℝ) (h : ℕ → ℝ), ∀ (d n : ℕ)
    (A B : Matrix (Fin n) (Fin n) F), 1 ≤ d → minpoly F A = Polynomial.X ^ d → IsUnit B →
      ∃ B' : Matrix (Fin n) (Fin n) F, A * B' = B' * A ∧
        ((B - B').rank : ℝ) ≤ C * d * (A * B - B * A).rank + h d

/-- R0408 Exact rank distance to commuting pairs for the block diagonal matrices of R0230: for all
  K, L ≥ 1, every field F and every r, with A and B the matrices over F with rows and columns
  indexed by {0, …, 2K − 1} × {0, …, L − 1} and A e_(i, j) = e_(i, j + 1 mod L), except A e_(i, L −
  1) = 0 for i ≥ K, and B e_(i, j) = e_(i + 1, j), except B e_(2K − 1, j) = 0, for the standard
  basis vectors e_p, and A_r and B_r the block diagonal matrices with r diagonal blocks A and B
  respectively, for t = 0, …, r some commuting matrices A′ and B′ over F of the same size have
  rank(A_r − A′) = tK and rank(B_r − B′) = (r − t)L, and if K + L divides rL the least value of
  max(rank(A_r − A′), rank(B_r − B′)) over all commuting matrices A′ and B′ over F of the same size
  is rKL/(K + L) -/
def BlockDiagonalCommutingDistance : Prop :=
  ∀ K L : ℕ, 1 ≤ K → 1 ≤ L → ∀ (F : Type u) [Field F],
    let A : Matrix (Fin (2 * K) × Fin L) (Fin (2 * K) × Fin L) F :=
      Matrix.of fun p q => if p.1 = q.1 ∧
        (p.2.val = q.2.val + 1 ∨ q.2.val + 1 = L ∧ q.1.val < K ∧ p.2.val = 0) then 1 else 0
    let B : Matrix (Fin (2 * K) × Fin L) (Fin (2 * K) × Fin L) F :=
      Matrix.of fun p q => if p.1.val = q.1.val + 1 ∧ p.2 = q.2 then 1 else 0
    ∀ r : ℕ,
      let Ar := Matrix.blockDiagonal fun _ : Fin r => A
      let Br := Matrix.blockDiagonal fun _ : Fin r => B
      (∀ t : ℕ, t ≤ r → ∃ A' B' :
        Matrix ((Fin (2 * K) × Fin L) × Fin r) ((Fin (2 * K) × Fin L) × Fin r) F,
          A' * B' = B' * A' ∧ (Ar - A').rank = t * K ∧ (Br - B').rank = (r - t) * L) ∧
      ((K + L) ∣ r * L → IsLeast {k : ℕ | ∃ A' B' :
        Matrix ((Fin (2 * K) × Fin L) × Fin r) ((Fin (2 * K) × Fin L) × Fin r) F,
          A' * B' = B' * A' ∧ max (Ar - A').rank (Br - B').rank = k} (r * K * L / (K + L)))

end B0164.Statements
