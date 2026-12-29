module

public import B0189.Pencil.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Block

@[expose] public section

namespace B0189.Pencil

open Matrix LinearPencil

variable {R : Type*} [Ring R] (ρ : SylvesterRankFunction R)

theorem toFun_mul_mul_le {a b c d : ℕ} (U : Matrix (Fin a) (Fin c) R) (A : Matrix (Fin c) (Fin d) R)
    (V : Matrix (Fin d) (Fin b) R) : ρ.toFun a b (U * A * V) ≤ ρ.toFun c d A :=
  (ρ.mul_le_left (U * A) V).trans (ρ.mul_le_right U A)

theorem toFun_submatrix_le {a b c d : ℕ} (A : Matrix (Fin c) (Fin d) R) (f : Fin a → Fin c)
    (g : Fin b → Fin d) : ρ.toFun a b (A.submatrix f g) ≤ ρ.toFun c d A := by
  have h : A.submatrix f g = (Matrix.of fun i k => if f i = k then (1 : R) else 0) * A *
      (Matrix.of fun k j => if k = g j then (1 : R) else 0) := by
    ext i j
    simp [Matrix.mul_apply, ite_mul, mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq']
  rw [h]
  exact toFun_mul_mul_le ρ _ _ _

theorem toFun_submatrix_equiv {a b c d : ℕ} (A : Matrix (Fin c) (Fin d) R) (e : Fin a ≃ Fin c)
    (e' : Fin b ≃ Fin d) : ρ.toFun a b (A.submatrix e e') = ρ.toFun c d A := by
  refine le_antisymm (toFun_submatrix_le ρ A e e') ?_
  have h := toFun_submatrix_le ρ (A.submatrix e e') e.symm e'.symm
  simpa [Matrix.submatrix_submatrix] using h

noncomputable def rankOf {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n R) : ℝ :=
  ρ.toFun _ _ (A.submatrix (Fintype.equivFin m).symm (Fintype.equivFin n).symm)

variable {m n m' n' k : Type*} [Fintype m] [Fintype n] [Fintype m'] [Fintype n'] [Fintype k]

theorem rankOf_submatrix_le (A : Matrix m n R) (f : m' → m) (g : n' → n) :
    rankOf ρ (A.submatrix f g) ≤ rankOf ρ A := by
  unfold rankOf
  have h := toFun_submatrix_le ρ
    (A.submatrix (Fintype.equivFin m).symm (Fintype.equivFin n).symm)
    (Fintype.equivFin m ∘ f ∘ (Fintype.equivFin m').symm)
    (Fintype.equivFin n ∘ g ∘ (Fintype.equivFin n').symm)
  convert h using 2
  ext i j
  simp

theorem rankOf_submatrix_equiv (A : Matrix m n R) (e : m' ≃ m) (e' : n' ≃ n) :
    rankOf ρ (A.submatrix e e') = rankOf ρ A := by
  refine le_antisymm (rankOf_submatrix_le ρ A e e') ?_
  have h := rankOf_submatrix_le ρ (A.submatrix e e') e.symm e'.symm
  simpa [Matrix.submatrix_submatrix] using h

theorem rankOf_fin {a b : ℕ} (A : Matrix (Fin a) (Fin b) R) : rankOf ρ A = ρ.toFun a b A :=
  toFun_submatrix_equiv ρ A _ _

theorem rankOf_mul_le_left (A : Matrix m n R) (B : Matrix n k R) :
    rankOf ρ (A * B) ≤ rankOf ρ A := by
  unfold rankOf
  rw [← Matrix.submatrix_mul_equiv A B _ (Fintype.equivFin n).symm _]
  exact ρ.mul_le_left _ _

theorem rankOf_mul_le_right (A : Matrix m n R) (B : Matrix n k R) :
    rankOf ρ (A * B) ≤ rankOf ρ B := by
  unfold rankOf
  rw [← Matrix.submatrix_mul_equiv A B _ (Fintype.equivFin n).symm _]
  exact ρ.mul_le_right _ _

theorem rankOf_mul_mul_le (U : Matrix m' m R) (A : Matrix m n R)
    (V : Matrix n n' R) : rankOf ρ (U * A * V) ≤ rankOf ρ A :=
  (rankOf_mul_le_left ρ _ _).trans (rankOf_mul_le_right ρ _ _)

theorem rankOf_zero : rankOf ρ (0 : Matrix m n R) = 0 := by
  unfold rankOf
  rw [Matrix.submatrix_zero]
  exact ρ.map_zero _ _

theorem rankOf_nonneg (A : Matrix m n R) : 0 ≤ rankOf ρ A := by
  have h := rankOf_mul_le_left ρ A (0 : Matrix n n R)
  rwa [Matrix.mul_zero, rankOf_zero] at h

theorem rankOf_fromBlocks_zero (A : Matrix m n R) (B : Matrix m' n' R) :
    rankOf ρ (Matrix.fromBlocks A 0 0 B) = rankOf ρ A + rankOf ρ B := by
  set em := Fintype.equivFin m
  set en := Fintype.equivFin n
  set em' := Fintype.equivFin m'
  set en' := Fintype.equivFin n'
  have key := ρ.map_blockDiagonal (A.submatrix em.symm en.symm) (B.submatrix em'.symm en'.symm)
  have h : Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (A.submatrix em.symm en.symm) 0 0 (B.submatrix em'.symm en'.symm)) =
      (Matrix.fromBlocks A 0 0 B).submatrix
        (finSumFinEquiv.symm.trans (Equiv.sumCongr em.symm em'.symm))
        (finSumFinEquiv.symm.trans (Equiv.sumCongr en.symm en'.symm)) := by
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.trans_apply]
    rcases finSumFinEquiv.symm i with i | i <;> rcases finSumFinEquiv.symm j with j | j <;> rfl
  rw [h] at key
  rw [← rankOf_submatrix_equiv ρ (Matrix.fromBlocks A 0 0 B)
    (finSumFinEquiv.symm.trans (Equiv.sumCongr em.symm em'.symm))
    (finSumFinEquiv.symm.trans (Equiv.sumCongr en.symm en'.symm)), rankOf_fin, key]
  rfl

theorem rankOf_le_fromBlocks (A : Matrix m n R) (B : Matrix m' n' R) (C : Matrix m n' R) :
    rankOf ρ A + rankOf ρ B ≤ rankOf ρ (Matrix.fromBlocks A C 0 B) := by
  set em := Fintype.equivFin m
  set en := Fintype.equivFin n
  set em' := Fintype.equivFin m'
  set en' := Fintype.equivFin n'
  have key := ρ.le_blockTriangular (A.submatrix em.symm en.symm) (B.submatrix em'.symm en'.symm)
    (C.submatrix em.symm en'.symm)
  have h : Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (A.submatrix em.symm en.symm) (C.submatrix em.symm en'.symm) 0
        (B.submatrix em'.symm en'.symm)) =
      (Matrix.fromBlocks A C 0 B).submatrix
        (finSumFinEquiv.symm.trans (Equiv.sumCongr em.symm em'.symm))
        (finSumFinEquiv.symm.trans (Equiv.sumCongr en.symm en'.symm)) := by
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.trans_apply]
    rcases finSumFinEquiv.symm i with i | i <;> rcases finSumFinEquiv.symm j with j | j <;> rfl
  rw [h] at key
  rw [← rankOf_submatrix_equiv ρ (Matrix.fromBlocks A C 0 B)
    (finSumFinEquiv.symm.trans (Equiv.sumCongr em.symm em'.symm))
    (finSumFinEquiv.symm.trans (Equiv.sumCongr en.symm en'.symm)), rankOf_fin]
  exact key

theorem rankOf_le_fromBlocks_lower (A : Matrix m n R) (B : Matrix m' n' R) (C : Matrix m' n R) :
    rankOf ρ A + rankOf ρ B ≤ rankOf ρ (Matrix.fromBlocks A 0 C B) := by
  have h : Matrix.fromBlocks A 0 C B =
      (Matrix.fromBlocks B C 0 A).submatrix (Equiv.sumComm m m') (Equiv.sumComm n n') := by
    ext (i | i) (j | j) <;> rfl
  rw [h, rankOf_submatrix_equiv, add_comm]
  exact rankOf_le_fromBlocks ρ B A C

def splitLast (m : Type*) (L : ℕ) : (m × Fin L) ⊕ m ≃ m × Fin (L + 1) where
  toFun := Sum.elim (fun p => (p.1, p.2.castSucc)) (fun i => (i, Fin.last L))
  invFun p := Fin.lastCases (Sum.inr p.1) (fun r => Sum.inl (p.1, r)) p.2
  left_inv := by
    rintro (⟨i, r⟩ | i) <;> simp
  right_inv := by
    rintro ⟨i, r⟩
    induction r using Fin.lastCases <;> simp

theorem le_rankOf_of_lower {L : ℕ} (S : Matrix (m × Fin L) (n × Fin L) R) (D : Matrix m n R)
    (hz : ∀ i j r r', r < r' → S (i, r) (j, r') = 0) (hd : ∀ i j r, S (i, r) (j, r) = D i j) :
    L * rankOf ρ D ≤ rankOf ρ S := by
  classical
  induction L with
  | zero => simpa using rankOf_nonneg ρ S
  | succ L ih =>
    set S' : Matrix (m × Fin L) (n × Fin L) R :=
      fun p q => S (p.1, p.2.castSucc) (q.1, q.2.castSucc)
    have h : S.submatrix (splitLast m L) (splitLast n L) =
        Matrix.fromBlocks S' 0 (fun i q => S (i, Fin.last L) (q.1, q.2.castSucc)) D := by
      ext (⟨i, r⟩ | i) (⟨j, r'⟩ | j)
      · rfl
      · show S (i, r.castSucc) (j, Fin.last L) = 0
        exact hz i j _ _ (Fin.castSucc_lt_last r)
      · rfl
      · show S (i, Fin.last L) (j, Fin.last L) = D i j
        exact hd i j _
    have h₁ := ih S' (fun i j r r' hr => hz i j _ _ (Fin.castSucc_lt_castSucc_iff.mpr hr))
      (fun i j r => hd i j _)
    have h₂ := rankOf_le_fromBlocks_lower ρ S' D (fun i q => S (i, Fin.last L) (q.1, q.2.castSucc))
    rw [← h, rankOf_submatrix_equiv] at h₂
    push_cast
    linarith

theorem rankOf_blockDiagonal (L : ℕ) (A : Matrix m n R) :
    rankOf ρ (Matrix.blockDiagonal fun _ : Fin L => A) = L * rankOf ρ A := by
  classical
  induction L with
  | zero =>
    rw [Nat.cast_zero, zero_mul]
    have h : (Matrix.blockDiagonal fun _ : Fin 0 => A) = 0 := by
      ext ⟨i, r⟩
      exact r.elim0
    rw [h, rankOf_zero]
  | succ L ih =>
    have h : (Matrix.blockDiagonal fun _ : Fin (L + 1) => A).submatrix (splitLast m L)
        (splitLast n L) = Matrix.fromBlocks (Matrix.blockDiagonal fun _ : Fin L => A) 0 0 A := by
      ext (⟨i, r⟩ | i) (⟨j, r'⟩ | j)
      · simp [splitLast, Matrix.blockDiagonal_apply]
      · simp [splitLast, Matrix.blockDiagonal_apply, (Fin.castSucc_lt_last r).ne]
      · simp [splitLast, Matrix.blockDiagonal_apply, (Fin.castSucc_lt_last r').ne']
      · simp [splitLast, Matrix.blockDiagonal_apply]
    rw [← rankOf_submatrix_equiv ρ _ (splitLast m L) (splitLast n L), h,
      rankOf_fromBlocks_zero, ih]
    push_cast
    ring

end B0189.Pencil
