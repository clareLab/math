module

public import Mathlib.Data.Matrix.Block
public import Mathlib.Basic.Real.Basic
public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

namespace B0099.Statements

universe u

/-- R0230 Matrix pairs of size 2KL with commutator of rank 1 and L·rank(A − A′) + K·rank(B − B′) ≥
  KL for all commuting pairs, with equality attained, and δ < 8ε²/(1 − 4ε) in the rank stability of
  almost commuting matrices: for all K, L ≥ 1 and every field F, the matrices A and B over F with
  rows and columns indexed by {0, …, 2K − 1} × {0, …, L − 1} and A e_(i, j) = e_(i, j + 1 mod L),
  except A e_(i, L − 1) = 0 for i ≥ K, and B e_(i, j) = e_(i + 1, j), except B e_(2K − 1, j) = 0,
  for the standard basis vectors e_p, have rank(AB − BA) = 1 and L·rank(A − A′) + K·rank(B − B′) ≥
  KL for all commuting matrices A′ and B′ over F of the same size, some matrix B′ over F of the same
  size commuting with A has rank(B − B′) = L, some matrix A′ over F of the same size commuting with
  B has rank(A − A′) = K, and for every r the block diagonal matrices A_r and B_r with r diagonal
  blocks A and B respectively have rank(A_r B_r − B_r A_r) = r and L·rank(A_r − A′) +
  K·rank(B_r − B′) ≥ rKL for all commuting matrices A′ and B′ over F of the same size; and for every
  field F and all real numbers ε > 0 and δ such that for every n all n × n matrices A and B over F
  with rank(AB − BA) < δn have commuting n × n matrices A′ and B′ over F with rank(A − A′) < εn and
  rank(B − B′) < εn, δ ≤ 1/(2KL) for all K, L ≥ 1 with K + L ≤ 1/(2ε), and δ < 8ε²/(1 − 4ε) if ε <
  1/4 -/
def CommutingPairRankDistance : Prop :=
  (∀ K L : ℕ, 1 ≤ K → 1 ≤ L → ∀ (F : Type u) [Field F],
    let A : Matrix (Fin (2 * K) × Fin L) (Fin (2 * K) × Fin L) F :=
      Matrix.of fun p q => if p.1 = q.1 ∧
        (p.2.val = q.2.val + 1 ∨ q.2.val + 1 = L ∧ q.1.val < K ∧ p.2.val = 0) then 1 else 0
    let B : Matrix (Fin (2 * K) × Fin L) (Fin (2 * K) × Fin L) F :=
      Matrix.of fun p q => if p.1.val = q.1.val + 1 ∧ p.2 = q.2 then 1 else 0
    (A * B - B * A).rank = 1 ∧
      (∀ A' B' : Matrix (Fin (2 * K) × Fin L) (Fin (2 * K) × Fin L) F, A' * B' = B' * A' →
        K * L ≤ L * (A - A').rank + K * (B - B').rank) ∧
      (∃ B' : Matrix (Fin (2 * K) × Fin L) (Fin (2 * K) × Fin L) F,
        A * B' = B' * A ∧ (B - B').rank = L) ∧
      (∃ A' : Matrix (Fin (2 * K) × Fin L) (Fin (2 * K) × Fin L) F,
        A' * B = B * A' ∧ (A - A').rank = K) ∧
      ∀ r : ℕ,
        let Ar := Matrix.blockDiagonal fun _ : Fin r => A
        let Br := Matrix.blockDiagonal fun _ : Fin r => B
        (Ar * Br - Br * Ar).rank = r ∧
          ∀ A' B' : Matrix ((Fin (2 * K) × Fin L) × Fin r) ((Fin (2 * K) × Fin L) × Fin r) F,
            A' * B' = B' * A' → r * (K * L) ≤ L * (Ar - A').rank + K * (Br - B').rank) ∧
  ∀ (F : Type u) [Field F] (ε δ : ℝ), 0 < ε →
    (∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) F), ((A * B - B * A).rank : ℝ) < δ * n →
      ∃ A' B' : Matrix (Fin n) (Fin n) F, A' * B' = B' * A' ∧
        ((A - A').rank : ℝ) < ε * n ∧ ((B - B').rank : ℝ) < ε * n) →
    (∀ K L : ℕ, 1 ≤ K → 1 ≤ L → (K + L : ℝ) ≤ 1 / (2 * ε) → δ ≤ 1 / (2 * K * L)) ∧
      (ε < 1 / 4 → δ < 8 * ε ^ 2 / (1 - 4 * ε))

/-- R0231 Matrix pairs with commutator of rank r, the first with minimal polynomial t^(2q) and the
  second at rank distance at least 2r⌊q²/4⌋ from the centralizer of the first, exactly q(q + 1)/2
  for r = 1: for every field F and all q, r ≥ 1 there are n × n matrices A and B over F with n =
  rq(q + 1), minimal polynomial of A equal to t^(2q) and rank(AB − BA) = r such that rank(B − B′) ≥
  2r⌊q²/4⌋ for every n × n matrix B′ over F commuting with A, rank(B − B′) ≥ q(q + 1)/2 for every
  such B′ if r = 1, rank(B − B′) = rq(q + 1)/2 for some such B′, and rank(A − A′) = rq for some n ×
  n matrix A′ over F commuting with B -/
def NilpotentCentralizerDistance : Prop :=
  ∀ (F : Type u) [Field F] (q r : ℕ), 1 ≤ q → 1 ≤ r →
    ∃ A B : Matrix (Fin (r * q * (q + 1))) (Fin (r * q * (q + 1))) F,
      minpoly F A = Polynomial.X ^ (2 * q) ∧ (A * B - B * A).rank = r ∧
      (∀ B' : Matrix (Fin (r * q * (q + 1))) (Fin (r * q * (q + 1))) F, A * B' = B' * A →
        2 * r * (q ^ 2 / 4) ≤ (B - B').rank) ∧
      (r = 1 → ∀ B' : Matrix (Fin (r * q * (q + 1))) (Fin (r * q * (q + 1))) F,
        A * B' = B' * A → ((q * (q + 1) : ℕ) : ℝ) / 2 ≤ (B - B').rank) ∧
      (∃ B' : Matrix (Fin (r * q * (q + 1))) (Fin (r * q * (q + 1))) F, A * B' = B' * A ∧
        ((B - B').rank : ℝ) = ((r * q * (q + 1) : ℕ) : ℝ) / 2) ∧
      ∃ A' : Matrix (Fin (r * q * (q + 1))) (Fin (r * q * (q + 1))) F, A' * B = B * A' ∧
        (A - A').rank = r * q

/-- R0232 Commuting pairs compatible with the filtration by the first index are at rank distance at
  least K from A or at least L from B: for all K, L ≥ 1 and every field F, the matrices A and B over
  F with rows and columns indexed by {0, …, 2K − 1} × {0, …, L − 1} and A e_(i, j) =
  e_(i, j + 1 mod L), except A e_(i, L − 1) = 0 for i ≥ K, and B e_(i, j) = e_(i + 1, j), except B
  e_(2K − 1, j) = 0, for the standard basis vectors e_p, have rank(A − A′) ≥ K or rank(B − B′) ≥ L
  for all commuting matrices A′ and B′ over F of the same size such that either A′ e_(i, j) lies in
  the span of the e_(i′, j′) with i′ ≥ i and B′ e_(i, j) in the span of the e_(i′, j′) with i′ ≥ i +
  1 for all (i, j), or A′ e_(i, j) lies in the span of the e_(i′, j′) with i′ ≤ i and B′ e_(i, j) in
  the span of the e_(i′, j′) with i′ ≤ i + 1 for all (i, j); some matrix B′ over F of the same size
  commuting with A with B′ e_(i, j) in the span of the e_(i + 1, j′) for all (i, j) has rank(B − B′)
  = L, and some matrix A′ over F of the same size commuting with B with A′ e_(i, j) in the span of
  the e_(i, j′) for all (i, j) has rank(A − A′) = K -/
def FiltrationCompatibleCommutingPairs : Prop :=
  ∀ K L : ℕ, 1 ≤ K → 1 ≤ L → ∀ (F : Type u) [Field F],
    let A : Matrix (Fin (2 * K) × Fin L) (Fin (2 * K) × Fin L) F :=
      Matrix.of fun p q => if p.1 = q.1 ∧
        (p.2.val = q.2.val + 1 ∨ q.2.val + 1 = L ∧ q.1.val < K ∧ p.2.val = 0) then 1 else 0
    let B : Matrix (Fin (2 * K) × Fin L) (Fin (2 * K) × Fin L) F :=
      Matrix.of fun p q => if p.1.val = q.1.val + 1 ∧ p.2 = q.2 then 1 else 0
    (∀ A' B' : Matrix (Fin (2 * K) × Fin L) (Fin (2 * K) × Fin L) F, A' * B' = B' * A' →
      ((∀ p q, A' p q ≠ 0 → q.1 ≤ p.1) ∧ (∀ p q, B' p q ≠ 0 → q.1.val + 1 ≤ p.1.val) ∨
        (∀ p q, A' p q ≠ 0 → p.1 ≤ q.1) ∧ (∀ p q, B' p q ≠ 0 → p.1.val ≤ q.1.val + 1)) →
      K ≤ (A - A').rank ∨ L ≤ (B - B').rank) ∧
    (∃ B' : Matrix (Fin (2 * K) × Fin L) (Fin (2 * K) × Fin L) F, A * B' = B' * A ∧
      (∀ p q, B' p q ≠ 0 → p.1.val = q.1.val + 1) ∧ (B - B').rank = L) ∧
    ∃ A' : Matrix (Fin (2 * K) × Fin L) (Fin (2 * K) × Fin L) F, A' * B = B * A' ∧
      (∀ p q, A' p q ≠ 0 → p.1 = q.1) ∧ (A - A').rank = K

end B0099.Statements
