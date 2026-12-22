module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Logic.Equiv.Fin.Rotate

@[expose] public section

namespace B0044.Statements

universe u

/-- R0100 Matrix pairs of size 2m² with commutator of rank 2 and of rank 1 at rank distance at least
  m and m/2 from all commuting pairs, and δ < 19ε² in the rank stability of almost commuting
  matrices: for every m ≥ 1 and every field F, the matrices A and B over F with rows and columns
  indexed by {0, …, 2m − 1} × {0, …, m − 1} and A e_(i, j) = e_(i + 1 mod 2m, j), B e_(i, j) = e_(i,
  j + 1 mod m), plus e_(i + m, 0) if j = m − 1 and i < m, for the standard basis vectors e_p, have
  rank(AB − BA) = 2 and rank(A − A′) + rank(B − B′) ≥ m for all commuting matrices A′ and B′ over F
  of the same size; for every m ≥ 1 and every field F, the matrices A and B over F with the same
  indices and A e_(i, j) = e_(i, j + 1 mod m), except A e_(i, m − 1) = 0 for i ≥ m, and B e_(i, j) =
  e_(i + 1, j), except B e_(2m − 1, j) = 0, have rank(AB − BA) = 1 and rank(A − A′) + rank(B − B′) ≥
  m/2 for all commuting matrices A′ and B′ over F of the same size; and for every field F and all
  real numbers ε > 0 and δ such that for every n all n × n matrices A and B over F with rank(AB −
  BA) < δn have commuting n × n matrices A′ and B′ over F with rank(A − A′) < εn and rank(B − B′) <
  εn, δ ≤ 1/⌊1/(4ε)⌋² if ε ≤ 1/4 and δ < 19ε² if ε ≤ 1/64 -/
def AlmostCommutingRankDistance : Prop :=
  (∀ m : ℕ, 1 ≤ m → ∀ (F : Type u) [Field F],
    let A : Matrix (Fin (2 * m) × Fin m) (Fin (2 * m) × Fin m) F :=
      Matrix.of fun p q => if p = (finRotate (2 * m) q.1, q.2) then 1 else 0
    let B : Matrix (Fin (2 * m) × Fin m) (Fin (2 * m) × Fin m) F :=
      Matrix.of fun p q => (if p = (q.1, finRotate m q.2) then 1 else 0) +
        if q.2.val + 1 = m ∧ q.1.val < m ∧ p.1.val = q.1.val + m ∧ p.2.val = 0 then 1 else 0
    (A * B - B * A).rank = 2 ∧
      ∀ A' B' : Matrix (Fin (2 * m) × Fin m) (Fin (2 * m) × Fin m) F, A' * B' = B' * A' →
        m ≤ (A - A').rank + (B - B').rank) ∧
  (∀ m : ℕ, 1 ≤ m → ∀ (F : Type u) [Field F],
    let A : Matrix (Fin (2 * m) × Fin m) (Fin (2 * m) × Fin m) F :=
      Matrix.of fun p q => if p.1 = q.1 ∧
        (p.2.val = q.2.val + 1 ∨ q.2.val + 1 = m ∧ q.1.val < m ∧ p.2.val = 0) then 1 else 0
    let B : Matrix (Fin (2 * m) × Fin m) (Fin (2 * m) × Fin m) F :=
      Matrix.of fun p q => if p.1.val = q.1.val + 1 ∧ p.2 = q.2 then 1 else 0
    (A * B - B * A).rank = 1 ∧
      ∀ A' B' : Matrix (Fin (2 * m) × Fin m) (Fin (2 * m) × Fin m) F, A' * B' = B' * A' →
        (m : ℝ) / 2 ≤ ((A - A').rank : ℝ) + ((B - B').rank : ℝ)) ∧
  ∀ (F : Type u) [Field F] (ε δ : ℝ), 0 < ε →
    (∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) F), ((A * B - B * A).rank : ℝ) < δ * n →
      ∃ A' B' : Matrix (Fin n) (Fin n) F, A' * B' = B' * A' ∧
        ((A - A').rank : ℝ) < ε * n ∧ ((B - B').rank : ℝ) < ε * n) →
    (ε ≤ 1 / 4 → δ ≤ 1 / (⌊1 / (4 * ε)⌋₊ : ℝ) ^ 2) ∧ (ε ≤ 1 / 64 → δ < 19 * ε ^ 2)

end B0044.Statements
