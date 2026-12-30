module

public import B0192.Sylvester.Stabilization

@[expose] public section

namespace B0192

open Matrix

variable {R : Type*} [Ring R] {ι κ μ σ : Type*}
  [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype μ]

theorem SatisfiesNullity.fromCols_zero {A : Matrix ι κ R} (ha : SatisfiesNullity A) :
    SatisfiesNullity (fromCols A (0 : Matrix ι μ R)) := by
  intro p X hx
  let Y := X.submatrix Sum.inl id
  let Z := X.submatrix Sum.inr id
  have he : X = fromRows Y Z := by ext (a | b) j <;> rfl
  rw [he, fromCols_mul_fromRows, Matrix.zero_mul, add_zero] at hx
  obtain ⟨hl, hs⟩ := ha p Y hx
  have hb := innerRank_fromRows_le Y Z
  have hz := innerRank_le_height Z
  rw [he, Fintype.card_sum, innerRank_fromCols_zero]
  refine ⟨by omega, fun C hc => ?_⟩
  have hc' : C = fromRows (C.submatrix Sum.inl id) (C.submatrix Sum.inr id) := by
    ext (a | b) j <;> rfl
  rw [hc', fromCols_mul_fromRows, Matrix.zero_mul, add_zero] at hc
  have := hs _ hc
  omega

theorem SatisfiesNullity.fromBlocks_one [DecidableEq μ] {A : Matrix ι κ R}
    (ha : SatisfiesNullity A) (C : Matrix μ κ R) :
    SatisfiesNullity (fromBlocks A 0 C (1 : Matrix μ μ R)) := by
  classical
  intro p X hx
  let Y := X.submatrix Sum.inl id
  let Z := X.submatrix Sum.inr id
  have he : X = fromRows Y Z := by ext (a | b) j <;> rfl
  rw [he, fromBlocks_mul_fromRows, Matrix.zero_mul, add_zero, Matrix.one_mul] at hx
  have hy : A * Y = 0 := by
    ext i j
    exact congrArg (fun M => M (.inl i) j) hx
  have hz : C * Y + Z = 0 := by
    ext i j
    exact congrArg (fun M => M (.inr i) j) hx
  have hk : X = fromRows 1 (-C) * Y := by
    have hz' : Z = -(C * Y) := by
      rw [eq_neg_iff_add_eq_zero, add_comm, hz]
    rw [he, fromRows_mul, Matrix.one_mul, Matrix.neg_mul, hz']
  have hb : innerRank X ≤ innerRank Y := by rw [hk]; exact innerRank_mul_le_right _ _
  have hr : innerRank (fromBlocks A 0 C (1 : Matrix μ μ R)) ≤ innerRank A + Fintype.card μ := by
    rw [← fromRows_fromCols_eq_fromBlocks]
    exact (innerRank_fromRows_le _ _).trans
      (add_le_add (innerRank_fromCols_zero _).le (innerRank_le_height _))
  obtain ⟨hl, hs⟩ := ha p Y hy
  rw [Fintype.card_sum, Fintype.card_sum]
  refine ⟨by omega, fun D hd => ?_⟩
  have hd' : D = fromBlocks (D.submatrix Sum.inl Sum.inl) (D.submatrix Sum.inl Sum.inr)
      (D.submatrix Sum.inr Sum.inl) (D.submatrix Sum.inr Sum.inr) := by
    ext (a | b) (i | j) <;> rfl
  rw [hd', fromBlocks_multiply, Matrix.zero_mul, add_zero] at hd
  have h₁ : A * D.submatrix Sum.inl Sum.inl = 1 := by
    ext i j
    have hh := congrArg (fun M => M (.inl i) (.inl j)) hd
    simpa [Matrix.one_apply] using hh
  have := hs _ h₁
  omega

end B0192
