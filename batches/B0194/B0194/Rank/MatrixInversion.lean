module

public import B0194.Rank.DivisionClosure

@[expose] public noncomputable section

namespace B0194

open Matrix

variable {R S : Type*} [Ring R] [Ring S] {ι κ : Type}
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem isUnit_schur (A : Matrix ι ι R) (B : Matrix ι κ R) (C : Matrix κ ι R)
    (U V : Matrix κ κ R) (hu : U * V = 1) (hv : V * U = 1) :
    IsUnit (fromBlocks A B C U) ↔ IsUnit (A - B * V * C) := by
  let L (X : Matrix ι κ R) := fromBlocks (1 : Matrix ι ι R) X 0 (1 : Matrix κ κ R)
  let P (X : Matrix κ ι R) := fromBlocks (1 : Matrix ι ι R) 0 X (1 : Matrix κ κ R)
  have hl (X) : IsUnit (L X) := by
    refine isUnit_iff_exists.mpr ⟨L (-X), ?_, ?_⟩ <;> simp [L, fromBlocks_multiply]
  have hp (X) : IsUnit (P X) := by
    refine isUnit_iff_exists.mpr ⟨P (-X), ?_, ?_⟩ <;> simp [P, fromBlocks_multiply]
  have hb : B * (V * U) = B := by rw [hv, Matrix.mul_one]
  have hc : U * (V * C) = C := by rw [← Matrix.mul_assoc, hu, Matrix.one_mul]
  let X := A - B * V * C
  have he : L (-(B * V)) * fromBlocks A B C U * P (-(V * C)) = fromBlocks X 0 0 U := by
    simp [L, P, X, fromBlocks_multiply, Matrix.mul_assoc, hb, hc, sub_eq_add_neg]
  constructor
  · intro hm
    have hh := ((hl (-(B * V))).mul hm).mul (hp (-(V * C)))
    rw [he] at hh
    obtain ⟨Y, hy, hy'⟩ := isUnit_iff_exists.mp hh
    refine isUnit_iff_exists.mpr ⟨Y.submatrix Sum.inl Sum.inl, ?_, ?_⟩
    · ext i j
      simpa [X, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply] using
        congrArg (fun M => M (Sum.inl i) (Sum.inl j)) hy
    · ext i j
      simpa [X, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply] using
        congrArg (fun M => M (Sum.inl i) (Sum.inl j)) hy'
  intro hx
  have hm : IsUnit (fromBlocks X 0 0 U) := by
    obtain ⟨Y, hy, hy'⟩ := isUnit_iff_exists.mp hx
    refine isUnit_iff_exists.mpr ⟨fromBlocks Y 0 0 V, ?_, ?_⟩ <;>
      simp [fromBlocks_multiply, X, hy, hy', hu, hv]
  have hh := ((hl (B * V)).mul hm).mul (hp (V * C))
  have hr : L (B * V) * fromBlocks X 0 0 U * P (V * C) = fromBlocks A B C U := by
    simp [L, P, X, fromBlocks_multiply, Matrix.mul_assoc, hb, hc]
  rwa [hr] at hh

theorem isUnit_submatrix (A : Matrix ι ι R) (e : κ ≃ ι) (h : IsUnit A) :
    IsUnit (A.submatrix e e) := by
  obtain ⟨B, hl, hr⟩ := isUnit_iff_exists.mp h
  refine isUnit_iff_exists.mpr ⟨B.submatrix e e, ?_, ?_⟩
  · rw [← Matrix.submatrix_mul _ _ _ _ _ e.bijective, hl, Matrix.submatrix_one_equiv]
  · rw [← Matrix.submatrix_mul _ _ _ _ _ e.bijective, hr, Matrix.submatrix_one_equiv]

def ReflectsMatrixUnits (φ : R →+* S) (T : Set R) : Prop :=
  ∀ (n : ℕ) (A : Mat R n n), (∀ i j, A i j ∈ T) → IsUnit (A.map φ) → IsUnit A

variable {φ : R →+* S} {T : Set R}

theorem ReflectsMatrixUnits.matrix (h : ReflectsMatrixUnits φ T) (A : Matrix ι ι R)
    (ha : ∀ i j, A i j ∈ T) (hu : IsUnit (A.map φ)) : IsUnit A := by
  let e := (Fintype.equivFin ι).symm
  have hv := h _ (A.submatrix e e) (fun _ _ => ha _ _) (isUnit_submatrix _ e hu)
  have he := isUnit_submatrix _ e.symm hv
  rwa [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id] at he

theorem ReflectsMatrixUnits.schur (h : ReflectsMatrixUnits φ T)
    (A : Matrix ι ι R) (B : Matrix ι κ R) (C : Matrix κ ι R) (U V : Matrix κ κ R)
    (hu : U * V = 1) (hv : V * U = 1)
    (ha : ∀ i j, fromBlocks A B C U i j ∈ T)
    (hs : IsUnit ((A - B * V * C).map φ)) : IsUnit (A - B * V * C) := by
  apply (isUnit_schur A B C U V hu hv).mp
  apply h.matrix _ ha
  have he : (A - B * V * C).map φ = A.map φ - B.map φ * V.map φ * C.map φ := by
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    exact Matrix.ext fun i j => map_sub φ _ _
  rw [he] at hs
  rw [Matrix.fromBlocks_map]
  apply (isUnit_schur _ _ _ _ (V.map φ) ?_ ?_).mpr hs
  · rw [← Matrix.map_mul, hu, Matrix.map_one _ (map_zero φ) (map_one φ)]
  · rw [← Matrix.map_mul, hv, Matrix.map_one _ (map_zero φ) (map_one φ)]

theorem ReflectsMatrixUnits.insert_schur (h : ReflectsMatrixUnits φ T) (hz : 0 ∈ T)
    {a b c d v : R} (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) (hd : d ∈ T)
    (hu : d * v = 1) (hv : v * d = 1) : ReflectsMatrixUnits φ (insert (a - b * v * c) T) := by
  classical
  intro n M hm hM
  let A : Mat R n n := fun i j => if M i j ∈ T then M i j else a
  let B : Mat R n n := fun i j => if M i j ∈ T then 0 else b
  let D := fun x : R => diagonal fun _ : Fin n => x
  have hd' (x : R) (hx : x ∈ T) (i j) : D x i j ∈ T := by
    by_cases hij : i = j <;> simp [D, hij, hx, hz]
  have h1 : D d * D v = 1 := by simp [D, diagonal_mul_diagonal, hu]
  have h2 : D v * D d = 1 := by simp [D, diagonal_mul_diagonal, hv]
  have he : A - B * D v * D c = M := by
    ext i j
    simp only [Matrix.sub_apply, D, Matrix.mul_diagonal]
    by_cases hij : M i j ∈ T
    · simp [A, B, hij]
    · have h' := (Set.mem_insert_iff.mp (hm i j)).resolve_right hij
      simp only [A, B, ite_eq_right hij]
      exact h'.symm
  rw [← he] at hM ⊢
  refine h.schur A B (D c) (D d) (D v) h1 h2 ?_ hM
  rintro (i | i) (j | j)
  · change A i j ∈ T
    unfold A
    split <;> assumption
  · change B i j ∈ T
    unfold B
    split <;> assumption
  · exact hd' c hc i j
  · exact hd' d hd i j

end B0194
