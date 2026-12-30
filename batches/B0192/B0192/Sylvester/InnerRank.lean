module

public import B0192.Propositions
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.ColumnRowPartitioned

@[expose] public section

namespace B0192

open Matrix

variable {R : Type*} [Ring R] {ι κ μ ι' κ' : Type*}

theorem innerRank_le_of_eq_mul [Fintype μ] {A : Matrix ι κ R} (P : Matrix ι μ R)
    (Q : Matrix μ κ R) (h : A = P * Q) : innerRank A ≤ Fintype.card μ := by
  let e := Fintype.equivFin μ
  refine Nat.sInf_le ⟨P.submatrix id e.symm, Q.submatrix e.symm id, ?_⟩
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id, h]

theorem innerRank_mul_le_card [Fintype μ] (P : Matrix ι μ R) (Q : Matrix μ κ R) :
    innerRank (P * Q) ≤ Fintype.card μ :=
  innerRank_le_of_eq_mul P Q rfl

theorem innerRank_le_width [Fintype κ] (A : Matrix ι κ R) : innerRank A ≤ Fintype.card κ := by
  classical
  exact innerRank_le_of_eq_mul A 1 (Matrix.mul_one A).symm

theorem innerRank_le_height [Fintype ι] (A : Matrix ι κ R) : innerRank A ≤ Fintype.card ι := by
  classical
  exact innerRank_le_of_eq_mul 1 A (Matrix.one_mul A).symm

theorem exists_eq_mul_innerRank [Fintype κ] (A : Matrix ι κ R) :
    ∃ (r : ℕ) (P : Matrix ι (Fin r) R) (Q : Matrix (Fin r) κ R), r = innerRank A ∧ A = P * Q := by
  classical
  have hne : {r | ∃ (P : Matrix ι (Fin r) R) (Q : Matrix (Fin r) κ R), A = P * Q}.Nonempty := by
    let e := Fintype.equivFin κ
    exact ⟨_, A.submatrix id e.symm, (1 : Matrix κ κ R).submatrix e.symm id, by
      rw [Matrix.submatrix_mul_equiv, Matrix.mul_one, Matrix.submatrix_id_id]⟩
  obtain ⟨P, Q, h⟩ := Nat.sInf_mem hne
  exact ⟨_, P, Q, rfl, h⟩

theorem le_innerRank [Fintype κ] {A : Matrix ι κ R} {r : ℕ}
    (h : ∀ (s : ℕ) (P : Matrix ι (Fin s) R) (Q : Matrix (Fin s) κ R), A = P * Q → r ≤ s) :
    r ≤ innerRank A := by
  obtain ⟨s, P, Q, hs, hPQ⟩ := exists_eq_mul_innerRank A
  exact hs ▸ h s P Q hPQ

theorem innerRank_mul_le_left [Fintype κ] (A : Matrix ι κ R) (B : Matrix κ μ R) :
    innerRank (A * B) ≤ innerRank A := by
  obtain ⟨r, P, Q, hr, h⟩ := exists_eq_mul_innerRank A
  calc innerRank (A * B) ≤ Fintype.card (Fin r) :=
        innerRank_le_of_eq_mul P (Q * B) (by rw [h, Matrix.mul_assoc])
    _ = innerRank A := by rw [Fintype.card_fin, hr]

theorem innerRank_mul_le_right [Fintype κ] [Fintype μ] (A : Matrix ι κ R) (B : Matrix κ μ R) :
    innerRank (A * B) ≤ innerRank B := by
  obtain ⟨r, P, Q, hr, h⟩ := exists_eq_mul_innerRank B
  calc innerRank (A * B) ≤ Fintype.card (Fin r) :=
        innerRank_le_of_eq_mul (A * P) Q (by rw [h, Matrix.mul_assoc])
    _ = innerRank B := by rw [Fintype.card_fin, hr]

theorem innerRank_submatrix_le [Fintype κ] (A : Matrix ι κ R) (f : ι' → ι) (g : κ' → κ) :
    innerRank (A.submatrix f g) ≤ innerRank A := by
  obtain ⟨r, P, Q, hr, h⟩ := exists_eq_mul_innerRank A
  calc innerRank (A.submatrix f g) ≤ Fintype.card (Fin r) := by
        refine innerRank_le_of_eq_mul (P.submatrix f id) (Q.submatrix id g) ?_
        rw [h]
        ext i j
        simp [Matrix.mul_apply]
    _ = innerRank A := by rw [Fintype.card_fin, hr]

theorem innerRank_submatrix_equiv [Fintype κ] [Fintype κ'] (A : Matrix ι κ R) (e : ι' ≃ ι)
    (f : κ' ≃ κ) : innerRank (A.submatrix e f) = innerRank A := by
  refine le_antisymm (innerRank_submatrix_le A e f) ?_
  calc innerRank A = innerRank ((A.submatrix e f).submatrix e.symm f.symm) := by
        rw [Matrix.submatrix_submatrix]
        simp
    _ ≤ innerRank (A.submatrix e f) := innerRank_submatrix_le _ _ _

theorem innerRank_submatrix_equiv_left [Fintype κ] (A : Matrix ι κ R) (e : ι' ≃ ι) :
    innerRank (A.submatrix e id) = innerRank A := by
  simpa using innerRank_submatrix_equiv A e (Equiv.refl κ)

theorem innerRank_le_of_eq_submatrix [Fintype κ] {A : Matrix ι' κ' R} (B : Matrix ι κ R)
    (f : ι' → ι) (g : κ' → κ) (h : A = B.submatrix f g) : innerRank A ≤ innerRank B := by
  rw [h]
  exact innerRank_submatrix_le B f g

theorem innerRank_zero : innerRank (0 : Matrix ι κ R) = 0 :=
  Nat.le_zero.1 (Nat.sInf_le ⟨(0 : Matrix ι (Fin 0) R), (0 : Matrix (Fin 0) κ R),
    (Matrix.zero_mul _).symm⟩)

theorem innerRank_fromRows_le [Fintype κ] (A : Matrix ι κ R) (B : Matrix ι' κ R) :
    innerRank (fromRows A B) ≤ innerRank A + innerRank B := by
  obtain ⟨r, P, Q, hr, h⟩ := exists_eq_mul_innerRank A
  obtain ⟨s, P', Q', hs, h'⟩ := exists_eq_mul_innerRank B
  calc innerRank (fromRows A B) ≤ Fintype.card (Fin r ⊕ Fin s) := by
        refine innerRank_le_of_eq_mul (fromBlocks P 0 0 P') (fromRows Q Q') ?_
        rw [fromBlocks_mul_fromRows, h, h']
        simp
    _ = innerRank A + innerRank B := by simp [hr, hs]

theorem innerRank_fromCols_le [Fintype κ] [Fintype κ'] (A : Matrix ι κ R) (B : Matrix ι κ' R) :
    innerRank (fromCols A B) ≤ innerRank A + innerRank B := by
  obtain ⟨r, P, Q, hr, h⟩ := exists_eq_mul_innerRank A
  obtain ⟨s, P', Q', hs, h'⟩ := exists_eq_mul_innerRank B
  calc innerRank (fromCols A B) ≤ Fintype.card (Fin r ⊕ Fin s) := by
        refine innerRank_le_of_eq_mul (fromCols P P') (fromBlocks Q 0 0 Q') ?_
        rw [fromCols_mul_fromBlocks, h, h']
        simp
    _ = innerRank A + innerRank B := by simp [hr, hs]

theorem innerRank_le_fromRows_left [Fintype κ] (A : Matrix ι κ R) (B : Matrix ι' κ R) :
    innerRank A ≤ innerRank (fromRows A B) :=
  innerRank_le_of_eq_submatrix _ Sum.inl id (by ext; simp)

theorem innerRank_le_fromRows_right [Fintype κ] (A : Matrix ι κ R) (B : Matrix ι' κ R) :
    innerRank B ≤ innerRank (fromRows A B) :=
  innerRank_le_of_eq_submatrix _ Sum.inr id (by ext; simp)

theorem innerRank_le_fromCols_left [Fintype κ] [Fintype κ'] (A : Matrix ι κ R)
    (B : Matrix ι κ' R) : innerRank A ≤ innerRank (fromCols A B) :=
  innerRank_le_of_eq_submatrix _ id Sum.inl (by ext; simp)

theorem innerRank_le_fromCols_right [Fintype κ] [Fintype κ'] (A : Matrix ι κ R)
    (B : Matrix ι κ' R) : innerRank B ≤ innerRank (fromCols A B) :=
  innerRank_le_of_eq_submatrix _ id Sum.inr (by ext; simp)

theorem innerRank_fromRows_zero [Fintype κ] (A : Matrix ι κ R) :
    innerRank (fromRows A (0 : Matrix ι' κ R)) = innerRank A := by
  refine le_antisymm ?_ (innerRank_le_fromRows_left _ _)
  have := innerRank_fromRows_le A (0 : Matrix ι' κ R)
  rwa [innerRank_zero, add_zero] at this

theorem innerRank_fromCols_zero [Fintype κ] [Fintype κ'] (A : Matrix ι κ R) :
    innerRank (fromCols A (0 : Matrix ι κ' R)) = innerRank A := by
  refine le_antisymm ?_ (innerRank_le_fromCols_left _ _)
  have := innerRank_fromCols_le A (0 : Matrix ι κ' R)
  rwa [innerRank_zero, add_zero] at this

theorem innerRank_mul_eq_of_mul_eq_one [Fintype ι] [Fintype ι'] [DecidableEq ι] [Fintype κ]
    (U : Matrix ι' ι R) (V : Matrix ι ι' R) (h : V * U = 1) (A : Matrix ι κ R) :
    innerRank (U * A) = innerRank A := by
  refine le_antisymm (innerRank_mul_le_right U A) ?_
  calc innerRank A = innerRank (V * (U * A)) := by rw [← Matrix.mul_assoc, h, Matrix.one_mul]
    _ ≤ innerRank (U * A) := innerRank_mul_le_right _ _

theorem innerRank_mul_eq_of_mul_eq_one' [Fintype κ] [Fintype κ'] [DecidableEq κ]
    (U : Matrix κ κ' R) (V : Matrix κ' κ R) (h : U * V = 1) (A : Matrix ι κ R) :
    innerRank (A * U) = innerRank A := by
  refine le_antisymm (innerRank_mul_le_left A U) ?_
  calc innerRank A = innerRank (A * U * V) := by rw [Matrix.mul_assoc, h, Matrix.mul_one]
    _ ≤ innerRank (A * U) := innerRank_mul_le_left _ _

theorem innerRank_neg [Fintype κ] (A : Matrix ι κ R) : innerRank (-A) = innerRank A := by
  refine le_antisymm ?_ ?_
  · obtain ⟨r, P, Q, hr, h⟩ := exists_eq_mul_innerRank A
    calc innerRank (-A) ≤ Fintype.card (Fin r) :=
          innerRank_le_of_eq_mul (-P) Q (by rw [h, Matrix.neg_mul])
      _ = innerRank A := by rw [Fintype.card_fin, hr]
  · obtain ⟨r, P, Q, hr, h⟩ := exists_eq_mul_innerRank (-A)
    calc innerRank A ≤ Fintype.card (Fin r) :=
          innerRank_le_of_eq_mul (-P) Q (by rw [Matrix.neg_mul, ← h, neg_neg])
      _ = innerRank (-A) := by rw [Fintype.card_fin, hr]

theorem innerRank_map_le {S : Type*} [Ring S] [Fintype κ] (f : R →+* S) (A : Matrix ι κ R) :
    innerRank (A.map f) ≤ innerRank A := by
  obtain ⟨r, P, Q, hr, h⟩ := exists_eq_mul_innerRank A
  calc innerRank (A.map f) ≤ Fintype.card (Fin r) :=
        innerRank_le_of_eq_mul (P.map f) (Q.map f) (by rw [h, Matrix.map_mul])
    _ = innerRank A := by rw [Fintype.card_fin, hr]

theorem innerRank_fromBlocks_le_of_zero₂₁ [Fintype ι] [Fintype κ] [Fintype κ']
    (B : Matrix ι κ R) (X : Matrix ι κ' R) (N : Matrix ι' κ' R) :
    innerRank (fromBlocks B X 0 N) ≤ Fintype.card ι + innerRank N := by
  rw [← fromRows_fromCols_eq_fromBlocks]
  refine (innerRank_fromRows_le _ _).trans (add_le_add (innerRank_le_height _) ?_)
  refine (innerRank_fromCols_le _ _).trans ?_
  rw [innerRank_zero, zero_add]

theorem innerRank_fromBlocks_le_of_zero₁₂ [Fintype κ] [Fintype κ'] (B : Matrix ι κ R)
    (X : Matrix ι' κ R) (N : Matrix ι' κ' R) :
    innerRank (fromBlocks B 0 X N) ≤ Fintype.card κ + innerRank N := by
  rw [← fromCols_fromRows_eq_fromBlocks]
  refine (innerRank_fromCols_le _ _).trans (add_le_add (innerRank_le_width _) ?_)
  refine (innerRank_fromRows_le _ _).trans ?_
  rw [innerRank_zero, zero_add]

end B0192
