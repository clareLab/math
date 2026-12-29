module

public import B0176.Series.CommonFactor
public import B0176.Series.Equivalences
public import B0176.Series.PrincipalRank

@[expose] public section

open B0176 B0176.Series

noncomputable section

namespace B0183.Series

universe u v

variable {K : Type u} [Field K] {X : Type v} {a b : ℕ}

theorem exists_column_submatrix (A : Mat (Series K X) a b) {r : ℕ} (hr : r ≤ innerRank A) :
    ∃ j : Fin r → Fin b, innerRank (A.submatrix id j) = r := by
  induction r with
  | zero =>
    exact ⟨Fin.elim0, Nat.eq_zero_of_le_zero (innerRank_le_width _)⟩
  | succ r ih =>
    obtain ⟨j, hj⟩ := ih (by omega)
    by_contra hn
    have hc : ∀ t, InFactor (A.submatrix id j) r (fun i => A i t) := by
      intro t
      let k : Fin (r + 1) → Fin b := Fin.cons t j
      have he : innerRank (A.submatrix id k) ≠ r + 1 := fun h => hn ⟨k, h⟩
      obtain ⟨P, Q, hPQ, -⟩ := exists_eq_mul_injective (A.submatrix id k)
      have hle : innerRank (A.submatrix id j) ≤ innerRank (A.submatrix id k) := by
        refine innerRank_le_of_eq_mul P (Q.submatrix id Fin.succ) (Matrix.ext fun i l => ?_)
        have h := congrFun (congrFun hPQ i) l.succ
        simpa [k, Matrix.mul_apply] using h
      have hw := innerRank_le_width (A.submatrix id k)
      have heq : innerRank (A.submatrix id k) = r := by omega
      obtain ⟨B, C, hBC⟩ := exists_leftFactor heq
      refine ⟨B, ⟨C.submatrix id Fin.succ, Matrix.ext fun i l => ?_⟩,
        fun s => C s 0, funext fun i => ?_⟩
      · have h := congrFun (congrFun hBC i) l.succ
        simpa [k, Matrix.mul_apply] using h
      · have h := congrFun (congrFun hBC i) 0
        simpa [k, Matrix.mul_apply, Matrix.mulVec, dotProduct] using h
    obtain ⟨P, -, hp⟩ := exists_leftFactor_family hj _ hc
    choose f hf using hp
    have hr' := innerRank_le_of_eq_mul (A := A) P (Matrix.of fun s t => f t s)
      (Matrix.ext fun i t => congrFun (hf t) i)
    omega

def reverseTranspose {R : Type u} (A : Mat (Series R X) a b) : Mat (Series R X) b a :=
  Matrix.of fun j i => reverseCoeff (A i j)

theorem innerRank_reverseTranspose_le (A : Mat (Series K X) a b) :
    innerRank (reverseTranspose A) ≤ innerRank A := by
  obtain ⟨P, Q, h, -⟩ := exists_eq_mul_injective A
  refine innerRank_le_of_eq_mul (reverseTranspose Q) (reverseTranspose P) ?_
  refine (congrArg reverseTranspose h).trans ?_
  refine Matrix.ext fun i j => Series.ext fun w => ?_
  simp only [reverseTranspose, Matrix.of_apply, Matrix.mul_apply, coeff_sum]
  change (∑ l, P j l * Q l i).coeff w.reverse = _
  rw [coeff_sum]
  exact Finset.sum_congr rfl fun l _ =>
    congrArg (fun z => z.coeff w) (reverseCoeff_mul (P j l) (Q l i))

theorem innerRank_reverseTranspose (A : Mat (Series K X) a b) :
    innerRank (reverseTranspose A) = innerRank A := by
  have he : reverseTranspose (reverseTranspose A) = A :=
    Matrix.ext fun _ _ => reverseCoeff_reverseCoeff _
  exact le_antisymm (innerRank_reverseTranspose_le A)
    ((congrArg innerRank he).symm.le.trans (innerRank_reverseTranspose_le (reverseTranspose A)))

theorem exists_full_submatrix_field (A : Mat (Series K X) a b) {r : ℕ} (hr : innerRank A = r) :
    ∃ (i : Fin r → Fin a) (j : Fin r → Fin b), innerRank (A.submatrix i j) = r := by
  obtain ⟨j, hj⟩ := exists_column_submatrix A hr.ge
  obtain ⟨i, hi⟩ := exists_column_submatrix (reverseTranspose (A.submatrix id j))
    (r := r) (by rw [innerRank_reverseTranspose, hj])
  exact ⟨i, j, (innerRank_reverseTranspose (A.submatrix i j)).symm.trans hi⟩

theorem exists_full_submatrix {R : Type u} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (A : Mat (Series R X) a b) {r : ℕ} (hr : innerRank A = r) :
    ∃ (i : Fin r → Fin a) (j : Fin r → Fin b), innerRank (A.submatrix i j) = r := by
  obtain ⟨i, j, h⟩ := exists_full_submatrix_field _
    ((innerRank_map_eq (K := FractionRing R) A).trans hr)
  exact ⟨i, j, (innerRank_map_eq (K := FractionRing R) (A.submatrix i j)).symm.trans h⟩

end B0183.Series
