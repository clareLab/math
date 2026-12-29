module

public import B0176.Rank.InnerRank
public import Mathlib.Data.Matrix.ColumnRowPartitioned

@[expose] public section

open B0176

namespace B0188

open Matrix

universe u

variable {S : Type u} [Ring S] {a b c r : ℕ}

theorem exists_innerRank_factorization (A : Mat S a b) :
    ∃ (P : Mat S a (innerRank A)) (Q : Mat S (innerRank A) b), A = P * Q :=
  Nat.sInf_mem (s := {n : ℕ | ∃ (P : Mat S a n) (Q : Mat S n b), A = P * Q})
    ⟨b, A, 1, (Matrix.mul_one A).symm⟩

theorem innerRank_le_of_leftFactor (A : Mat S a b) (P : Mat S a r) (Q : Mat S r b)
    (h : A = P * Q) : innerRank A ≤ innerRank P := by
  obtain ⟨L, R, he⟩ := exists_innerRank_factorization P
  exact innerRank_le_of_eq_mul L (R * Q) (by rw [← Matrix.mul_assoc, ← he, h])

variable (hS : IsSylvesterDomain S)

include hS in
theorem injective_of_full_column_rank (P : Mat S a r) (hp : r ≤ innerRank P) :
    Function.Injective (fun X : Mat S r c => P * X) := by
  intro X Y h
  have he : P * (X - Y) = 0 := by rw [Matrix.mul_sub, sub_eq_zero]; exact h
  have hn := hS.2 P (X - Y) he
  by_contra hne
  have hx : ∃ i j, (X - Y) i j ≠ 0 := by
    by_contra! hzero
    exact hne (sub_eq_zero.mp (Matrix.ext hzero))
  obtain ⟨i, j, hij⟩ := hx
  have := one_le_innerRank hij
  omega

include hS in
theorem exists_common_leftFactor (A : Mat S a b) (hr : innerRank A = r)
    (P T : Mat S a r) (Q U : Mat S r b) (hp : A = P * Q) (ht : A = T * U) :
    ∃ (L : Mat S a r) (E F : Mat S r r), P = L * E ∧ T = L * F := by
  let e : Fin (r + r) ≃ Fin r ⊕ Fin r := finSumFinEquiv.symm
  let M := (fromCols P T).submatrix id e
  let N := (fromRows Q (-U)).submatrix e id
  have hz : M * N = 0 := by
    unfold M N
    rw [submatrix_mul_equiv, submatrix_id_id, fromCols_mul_fromRows,
      Matrix.mul_neg, ← hp, ← ht, add_neg_cancel]
  have hn : r ≤ innerRank N := by
    obtain ⟨L, R, he⟩ := exists_innerRank_factorization N
    have hq : Q = L.submatrix (fun i => e.symm (Sum.inl i)) id * R := by
      have hh : Q = N.submatrix (fun i => e.symm (Sum.inl i)) id := by
        ext
        simp [N]
      exact hh.trans (congrArg (fun Z => Z.submatrix (fun i => e.symm (Sum.inl i)) id) he)
    exact hr.ge.trans (innerRank_le_of_eq_mul (P * L.submatrix
      (fun i => e.symm (Sum.inl i)) id) R (by rw [hp, hq, Matrix.mul_assoc]))
  obtain ⟨L, R, he⟩ := exists_innerRank_factorization M
  have hex : ∃ (l : ℕ) (D : Mat S a l) (E F : Mat S l r),
      l = innerRank M ∧ P = D * E ∧ T = D * F := by
    refine ⟨_, L, R.submatrix id (fun i => e.symm (Sum.inl i)),
      R.submatrix id (fun i => e.symm (Sum.inr i)), rfl, ?_, ?_⟩
    · change P = (L * R).submatrix id (fun i => e.symm (Sum.inl i))
      rw [← he]
      ext
      simp [M]
    · change T = (L * R).submatrix id (fun i => e.symm (Sum.inr i))
      rw [← he]
      ext
      simp [M]
  obtain ⟨l, D, E, F, hl, hE, hF⟩ := hex
  have hle := innerRank_le_of_eq_mul D (E * Q) (show A = _ by rw [hp, hE, Matrix.mul_assoc])
  have := hS.2 M N hz
  have hrl : l = r := by omega
  subst hrl
  exact ⟨D, E, F, hE, hF⟩

end B0188
