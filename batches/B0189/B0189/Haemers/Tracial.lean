module

public import B0189.TracialRank.Values

@[expose] public section

noncomputable section

namespace B0189

open Statements Matrix Filter Topology
open scoped ComplexOrder

open scoped ComplexOrder

attribute [local instance] matrixAlgebra

variable {A : Type} [CStarAlgebra A]

theorem Statements.TracialState.re_le_one_of_idempotent (τ : TracialState A) {e : A}
    (he : IsIdempotentElem e) : (τ.toLinearMap e).re ≤ 1 := by
  obtain ⟨p, hp, hpe, hep⟩ := exists_isStarProjection_of_isIdempotentElem he
  rw [← hpe, τ.map_mul_comm, hep]
  exact τ.re_le_one hp

theorem trace_idempotent_le (τ : TracialState A) {d : ℕ} {E : Matrix (Fin d) (Fin d) A}
    (he : IsIdempotentElem E) : (∑ i, τ.toLinearMap (E i i)).re ≤ d := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst d
    simp
  let φ := CStarMatrix.ofMatrixStarAlgEquiv (n := Fin d) (A := A)
  have h := (matrixTracialState τ d hd).re_le_one_of_idempotent (he.map φ)
  rw [matrixTracialState_apply, Complex.re_ofReal_mul, inv_mul_le_iff₀
    (by positivity : (0 : ℝ) < d), mul_one] at h
  exact h

theorem card_le_of_matrix_rightInverse (τ : TracialState A) {d : ℕ} {ι : Type}
    [Fintype ι] [DecidableEq ι] {X : Matrix ι (Fin d) A} {Y : Matrix (Fin d) ι A}
    (h : X * Y = 1) : Fintype.card ι ≤ d := by
  have he : IsIdempotentElem (Y * X) := by
    change Y * X * (Y * X) = Y * X
    rw [← Matrix.mul_assoc, Matrix.mul_assoc Y X Y, h, Matrix.mul_one]
  have hle := trace_idempotent_le τ he
  have ht : ∑ i, τ.toLinearMap ((Y * X) i i) = ∑ j, τ.toLinearMap ((X * Y) j j) := by
    simp only [Matrix.mul_apply, map_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => τ.map_mul_comm _ _
  rw [ht, h] at hle
  simpa [τ.map_one] using hle

end B0189

end
