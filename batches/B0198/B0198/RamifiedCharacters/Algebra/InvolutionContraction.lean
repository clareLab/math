module

public import B0198.RamifiedCharacters.Algebra.TransportedReplacement
import Mathlib.Tactic.Ring

public section

namespace B0198.RamifiedCharacters

variable {V : Type} [AddCommGroup V] (q : Refinement V)

theorem contraction_diagonal (σ : V →+ V) (hs : ∀ x y, q.B (σ x) (σ y) = q.B x y)
    (x y : Coefficients V) :
    contraction q (diagonalAction σ x) (diagonalAction σ y) = contraction q x y := by
  rw [contraction, contraction, pair_diagonal q σ hs]
  change _ + 2 * q.B (σ x.2.2.2) (σ y.2.1 + σ y.2.2.1) = _
  rw [← map_add, hs]

theorem contraction_multiple (a : ℕ) (x y : Coefficients V) :
    contraction q (a • x) y = a * contraction q x y ∧
    contraction q x (a • y) = a * contraction q x y := by
  induction a with
  | zero => simp [contraction, pair, q.zero_left, q.zero_right]
  | succ a ih =>
    rw [succ_nsmul, succ_nsmul, contraction_add_left, contraction_add_right, ih.1, ih.2]
    simp [add_mul]

theorem involution_contraction : Statements.InvolutionContraction := by
  intro V _ q σ inv hs u v U A B a b c d
  let S := diagonalAction σ
  have sq (x : Coefficients V) : S (S x) = x :=
    Prod.ext (inv _) (Prod.ext (inv _) (Prod.ext (inv _) (inv _)))
  have adj (x y : Coefficients V) : contraction q (S x) y = contraction q x (S y) := by
    have e := contraction_diagonal q σ hs x (S y)
    change contraction q (S x) (S (S y)) = _ at e
    rwa [sq] at e
  have fix : S A = A := by
    change S (U + S U) = U + S U
    rw [map_add, sq, add_comm]
  have neg : S B = -B := by
    change S (v - S v) = -(v - S v)
    rw [map_sub, sq, neg_sub]
  have hz (y : Coefficients V) : contraction q A y = 0 := by
    have h : A = (u + σ u, 0, 0, 0) := by
      change (u + σ u, (0 : V) + σ 0, (0 : V) + σ 0, (0 : V) + σ 0) = _
      simp
    simp [h, contraction, pair, q.zero_left]
  have hba : contraction q B A = 0 := by
    change contraction q (v - S v) A = 0
    rw [contraction_sub_left, adj, fix, sub_self]
  have hbb : contraction q B B = 2 * contraction q v B := by
    change contraction q (v - S v) B = _
    have hzero : contraction q v 0 = 0 := by simp [contraction, pair, q.zero_right]
    have hneg : contraction q v (-B) = -contraction q v B := by
      simpa only [zero_sub, hzero] using contraction_sub_right q v 0 B
    rw [contraction_sub_left, adj, neg, hneg, sub_neg_eq_add, two_mul]
  rw [contraction_add_left, (contraction_multiple q a _ _).1, hz, mul_zero, zero_add,
    (contraction_multiple q b _ _).1, contraction_add_right,
    (contraction_multiple q c _ _).2, (contraction_multiple q d _ _).2, hba, hbb]
  ring

end B0198.RamifiedCharacters
