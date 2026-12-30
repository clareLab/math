module

public import B0192.Sylvester.Elimination
public import B0192.Sylvester.RestrictionRank

@[expose] public section

namespace B0192

open Matrix

variable {R : Type*} [Ring R] {ι κ μ σ : Type*}
  [Fintype ι] [Fintype κ] [Fintype μ] [Fintype σ]

theorem exists_column_complement {D : Type*} [DivisionRing D] [DecidableEq ι]
    (b : Matrix ι Unit D) (hb : b ≠ 0) :
    ∃ (n : ℕ) (W : Matrix ι (Fin n) D) (T : Matrix (Fin n) ι D) (c : Matrix Unit ι D),
      n + 1 = Fintype.card ι ∧ W * T + b * c = 1 ∧ T * W = 1 ∧ T * b = 0 ∧ c * b = 1 := by
  classical
  have he : ∃ i, b i () ≠ 0 := by
    by_contra! h
    exact hb (by ext i j; exact h i)
  obtain ⟨i, hi⟩ := he
  let c : Matrix Unit ι D := Matrix.of fun _ j => if i = j then (b i ())⁻¹ else 0
  have hc : c * b = 1 := by
    ext a d
    cases a
    cases d
    simp [c, Matrix.mul_apply, ite_mul, hi]
  let P := 1 - b * c
  have hp : P * b = 0 := by
    unfold P
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hc, Matrix.mul_one, sub_self]
  obtain ⟨W, X, L, Y, hw, hy, hl⟩ := exists_factorization P
  have hn : columnRank P + 1 = Fintype.card ι := by
    have hu := columnRank_add_le_of_mul_eq_zero hp
    have hb' : columnRank b ≠ 0 := fun h => hb (eq_zero_of_columnRank_eq_zero h)
    have h₁ : (1 : Matrix ι ι D) = fromCols W b * fromRows X c := by
      rw [fromCols_mul_fromRows, ← hw, show P = 1 - b * c from rfl, sub_add_cancel]
    have h₂ := innerRank_le_of_eq_mul _ _ h₁
    rw [← columnRank_eq_innerRank, columnRank_one, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_unit] at h₂
    omega
  have hx : X = L * P := by
    conv_rhs => rhs; rw [hw]
    rw [← Matrix.mul_assoc, hl, Matrix.one_mul]
  have hid : P * P = P := by
    conv_lhs => rhs; unfold P
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hp, Matrix.zero_mul, sub_zero]
  have hpw : P * W = W := by rw [hy, ← Matrix.mul_assoc, hid]
  exact ⟨_, W, X, c, hn, by rw [← hw]; exact sub_add_cancel _ _,
    by rw [hx, Matrix.mul_assoc, hpw, hl], by rw [hx, Matrix.mul_assoc, hp, Matrix.mul_zero], hc⟩

theorem satisfiesNullity_of_column_complement [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ι κ R) (W : Matrix κ μ R) (T : Matrix μ κ R) (b : Matrix κ Unit R)
    (c : Matrix Unit κ R) (h : W * T + b * c = 1)
    (hn : Fintype.card μ + 1 = Fintype.card κ)
    (ha : SatisfiesNullity (fromCols (A * W) (A * b))) : SatisfiesNullity A := by
  refine ha.of_equivalent 1 (fromRows T c) 1 (fromCols W b) (Matrix.one_mul _)
    (by rw [fromCols_mul_fromRows, h]) ?_ rfl (by simp [← hn])
  rw [Matrix.one_mul, ← mul_fromCols, Matrix.mul_assoc, fromCols_mul_fromRows, h, Matrix.mul_one]

theorem satisfiesNullity_of_pivot [DecidableEq ι] [DecidableEq σ]
    (M : Matrix ι μ R) (v : Matrix ι Unit R) (Y : Matrix σ ι R) (Z : Matrix ι σ R)
    (d : Matrix Unit ι R) (he : Z * Y + v * d = 1) (hy : Y * Z = 1)
    (hv : Y * v = 0) (hd : d * v = 1) (hn : Fintype.card σ + 1 = Fintype.card ι)
    (hm : SatisfiesNullity (Y * M)) : SatisfiesNullity (fromCols M v) := by
  classical
  have hz : d * Z = 0 := by
    have hh := congrArg (fun A => d * A * Z) he
    rw [Matrix.mul_add, ← Matrix.mul_assoc d v, hd, Matrix.one_mul,
      Matrix.add_mul, Matrix.mul_assoc d, Matrix.mul_assoc Z, hy, Matrix.mul_one,
      Matrix.mul_one] at hh
    exact add_left_cancel (hh.trans (add_zero _).symm)
  refine (hm.fromBlocks_one (d * M)).of_equivalent (fromCols Z v) 1 (fromRows Y d) 1
    ?_ (Matrix.one_mul _) ?_ (by simp [← hn]) rfl
  · rw [show fromRows Y d * fromCols Z v = fromBlocks (Y * Z) (Y * v) (d * Z) (d * v) by
      rw [mul_fromCols, fromRows_mul, fromRows_mul, fromCols_fromRows_eq_fromBlocks]]
    rw [hy, hv, hz, hd, fromBlocks_one]
  · rw [Matrix.mul_one, fromCols_mul_fromBlocks, Matrix.mul_zero, Matrix.mul_one, zero_add,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.add_mul, he, Matrix.one_mul]

end B0192
