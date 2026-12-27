module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Logic.Equiv.Fin.Rotate

@[expose] public section

namespace B0050.Statements

universe u

/-- R0109 A square matrix B is at rank distance at most C(q + 1, 2)·rank(AB − BA) from the
  centralizer of A, q the degree of the minimal polynomial of A: for every field F, every n and all
  n × n matrices A and B over F, some n × n matrix B′ over F commutes with A and has rank(B − B′) ≤
  C(q + 1, 2)·rank(AB − BA), where q is the degree of the minimal polynomial of A -/
def CommutingApproximation : Prop :=
  ∀ (F : Type u) [Field F] (n : ℕ) (A B : Matrix (Fin n) (Fin n) F),
    ∃ B' : Matrix (Fin n) (Fin n) F, A * B' = B' * A ∧
      (B - B').rank ≤ ((minpoly F A).natDegree + 1).choose 2 * (A * B - B * A).rank

/-- R0110 An invertible square matrix B is at rank distance at most C(q + 2, 3)·rank(AB − BA) from
  the invertible matrices commuting with A, q the degree of the minimal polynomial of A: for every
  field F, every n and all n × n matrices A and B over F with B invertible, some invertible n × n
  matrix B′ over F commutes with A and has rank(B − B′) ≤ C(q + 2, 3)·rank(AB − BA), where q is the
  degree of the minimal polynomial of A -/
def InvertibleCommutingApproximation : Prop :=
  ∀ (F : Type u) [Field F] (n : ℕ) (A B : Matrix (Fin n) (Fin n) F), IsUnit B →
    ∃ B' : Matrix (Fin n) (Fin n) F, IsUnit B' ∧ A * B' = B' * A ∧
      (B - B').rank ≤ ((minpoly F A).natDegree + 2).choose 3 * (A * B - B * A).rank

/-- R0111 Matrix pairs of size 4m with commutator of rank 4 and each matrix at rank distance at
  least m from the centralizer of the other, and no rank stability of almost commuting matrices with
  one matrix fixed: for every m ≥ 1 and every field F, the block diagonal matrices A = S ⊕ U and B =
  U ⊕ S over F, where S and U are the 2m × 2m matrices over F with rows and columns indexed by {0,
  …, 2m − 1}, S e_i = e_(i + 1 mod 2m), U e_i = e_i + e_(i + m) for i < m and U e_i = e_i for i ≥ m,
  for the standard basis vectors e_i, have rank(AB − BA) = 4, rank(B − B′) ≥ m for every matrix B′
  of the same size commuting with A and rank(A − A′) ≥ m for every matrix A′ of the same size
  commuting with B; and for every field F and every real number ε ≤ 1/4, no δ > 0 is such that for
  every n all n × n matrices A and B over F with rank(AB − BA) < δn have an n × n matrix B′ over F
  that commutes with A and has rank(B − B′) < εn, and none is such that for every n all n × n
  matrices A and B over F with rank(AB − BA) < δn have an n × n matrix A′ over F that commutes with
  B and has rank(A − A′) < εn -/
def OneSidedRankInstability : Prop :=
  (∀ m : ℕ, 1 ≤ m → ∀ (F : Type u) [Field F],
    let S : Matrix (Fin (2 * m)) (Fin (2 * m)) F :=
      Matrix.of fun i j => if i = finRotate (2 * m) j then 1 else 0
    let U : Matrix (Fin (2 * m)) (Fin (2 * m)) F :=
      Matrix.of fun i j => (if i = j then 1 else 0) + if j.val < m ∧ i.val = j.val + m then 1 else 0
    let A := Matrix.fromBlocks S 0 0 U
    let B := Matrix.fromBlocks U 0 0 S
    (A * B - B * A).rank = 4 ∧
      (∀ B' : Matrix (Fin (2 * m) ⊕ Fin (2 * m)) (Fin (2 * m) ⊕ Fin (2 * m)) F,
        A * B' = B' * A → m ≤ (B - B').rank) ∧
      ∀ A' : Matrix (Fin (2 * m) ⊕ Fin (2 * m)) (Fin (2 * m) ⊕ Fin (2 * m)) F,
        A' * B = B * A' → m ≤ (A - A').rank) ∧
  ∀ (F : Type u) [Field F] (ε : ℝ), ε ≤ 1 / 4 → ∀ δ : ℝ, 0 < δ →
    (¬∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) F), ((A * B - B * A).rank : ℝ) < δ * n →
        ∃ B' : Matrix (Fin n) (Fin n) F, A * B' = B' * A ∧ ((B - B').rank : ℝ) < ε * n) ∧
      ¬∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) F), ((A * B - B * A).rank : ℝ) < δ * n →
        ∃ A' : Matrix (Fin n) (Fin n) F, A' * B = B * A' ∧ ((A - A').rank : ℝ) < ε * n

end B0050.Statements
