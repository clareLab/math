module

public import B0192.Sylvester.Representation

@[expose] public section

namespace B0192

open Matrix

variable {R : Type*} [Ring R] {α β κ : Type*}

theorem innerRank_le_of_row_operation [Fintype κ] [Fintype α] [Fintype β]
    (M : Matrix ((α ⊕ β) ⊕ Unit) κ R) (c : Matrix Unit β R) :
    innerRank M ≤ innerRank (fromRows (M.submatrix (Sum.inl ∘ Sum.inl) id)
      (M.submatrix Sum.inr id + c * M.submatrix (Sum.inl ∘ Sum.inr) id)) + Fintype.card β := by
  classical
  set X := M.submatrix (Sum.inl ∘ Sum.inl) id
  set W := M.submatrix (Sum.inl ∘ Sum.inr) id
  set y := M.submatrix Sum.inr id
  have h : M = fromBlocks (fromRows (fromCols (1 : Matrix α α R) 0) 0) (fromRows 0 1)
      (fromCols 0 (1 : Matrix Unit Unit R)) (-c) * fromRows (fromRows X (y + c * W)) W := by
    ext ((a | b) | u) j <;>
      simp [X, W, y, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  calc innerRank M ≤ innerRank (fromRows (fromRows X (y + c * W)) W) := by
        conv_lhs => rw [h]
        exact innerRank_mul_le_right _ _
    _ ≤ innerRank (fromRows X (y + c * W)) + innerRank W := innerRank_fromRows_le _ _
    _ ≤ _ := add_le_add le_rfl (innerRank_le_height _)

namespace LinearRepresentation

theorem isValueZero_mul_of_left {σ : LinearRepresentation R} (hσ : σ.IsValueZero)
    (τ : LinearRepresentation R) : (σ.mul τ).IsValueZero := by
  set M := (σ.mul τ).bordered.matrix
  set e := sumRightComm σ.ι τ.ι Unit
  let E : Matrix (σ.ι ⊕ Unit) ((σ.ι ⊕ τ.ι) ⊕ Unit) R :=
    fromBlocks (fromCols 1 0) 0 (fromCols 0 (of fun _ k => -τ.left k)) 0
  have h1 := innerRank_le_of_rows M e
  have h2 := innerRank_le_height (M.submatrix (e.symm ∘ Sum.inr) id)
  have h3 : M.submatrix (e.symm ∘ Sum.inl) id = σ.bordered.matrix * E := by
    ext (i | u) ((j | k) | v) <;>
      simp [M, e, E, sumRightComm, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  have h4 := innerRank_mul_le_left σ.bordered.matrix E
  have hc : Fintype.card (σ.mul τ).ι = Fintype.card σ.ι + Fintype.card τ.ι := by simp
  unfold IsValueZero at hσ
  show innerRank M ≤ _
  rw [h3] at h1
  rw [hc]
  omega

theorem isValueZero_mul_of_right (τ : LinearRepresentation R) {σ : LinearRepresentation R}
    (hσ : σ.IsValueZero) : (τ.mul σ).IsValueZero := by
  set M := (τ.mul σ).bordered.matrix
  set e := Equiv.sumAssoc τ.ι σ.ι Unit
  let E : Matrix ((τ.ι ⊕ σ.ι) ⊕ Unit) (σ.ι ⊕ Unit) R :=
    fromBlocks (fromRows 0 1) (fromRows (of fun j _ => -τ.right j) 0) 0 0
  have h1 := innerRank_le_of_cols M e
  have h2 := innerRank_le_width (M.submatrix id (e.symm ∘ Sum.inl))
  have h3 : M.submatrix id (e.symm ∘ Sum.inr) = E * σ.bordered.matrix := by
    ext ((j | i) | u) (k | v) <;>
      simp [M, e, E, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  have h4 := innerRank_mul_le_right E σ.bordered.matrix
  have hc : Fintype.card (τ.mul σ).ι = Fintype.card τ.ι + Fintype.card σ.ι := by simp
  unfold IsValueZero at hσ
  show innerRank M ≤ _
  rw [h3] at h1
  rw [hc]
  omega

theorem isValueZero_mul_bordered_sub_one (ρ : LinearRepresentation R) :
    ((ρ.mul ρ.bordered).add (ofElement 1).neg).IsValueZero := by
  set D := (ρ.mul ρ.bordered).add (ofElement 1).neg
  let g : ((ρ.ι ⊕ ρ.ι) ⊕ (Unit ⊕ Unit)) ⊕ Unit ≃ D.bordered.ι :=
    { toFun := Sum.elim (Sum.elim (Sum.elim (fun i => Sum.inl (Sum.inl (Sum.inl i)))
          (fun i => Sum.inl (Sum.inl (Sum.inr (Sum.inl i)))))
          (Sum.elim (fun u => Sum.inl (Sum.inl (Sum.inr (Sum.inr u))))
            (fun u => Sum.inl (Sum.inr u))))
        Sum.inr
      invFun := Sum.elim (Sum.elim (Sum.elim (fun i => Sum.inl (Sum.inl (Sum.inl i)))
          (Sum.elim (fun i => Sum.inl (Sum.inl (Sum.inr i)))
            (fun u => Sum.inl (Sum.inr (Sum.inl u)))))
          (fun u => Sum.inl (Sum.inr (Sum.inr u)))) Sum.inr
      left_inv := by rintro (((i | i) | (u | u)) | u) <;> rfl
      right_inv := by rintro (((i | i | u) | u) | u) <;> rfl }
  let sel : (ρ.ι ⊕ ρ.ι) ⊕ Unit → D.bordered.ι :=
    Sum.elim (Sum.elim (fun i => Sum.inl (Sum.inl (Sum.inl i)))
      (fun i => Sum.inl (Sum.inl (Sum.inr (Sum.inl i)))))
      (fun u => Sum.inl (Sum.inl (Sum.inr (Sum.inr u))))
  let S : Matrix ((ρ.ι ⊕ ρ.ι) ⊕ Unit) D.bordered.ι R := of fun x z => if sel x = z then 1 else 0
  let c : Matrix Unit (Unit ⊕ Unit) R := of fun _ b => Sum.elim (fun _ => -1) (fun _ => 1) b
  set M := D.bordered.matrix.submatrix g id
  have h1 := innerRank_le_of_row_operation M c
  have h2 : fromRows (M.submatrix (Sum.inl ∘ Sum.inl) id)
      (M.submatrix Sum.inr id + c * M.submatrix (Sum.inl ∘ Sum.inr) id) =
      (ρ.add ρ.neg).bordered.matrix * S := by
    ext ((i | i) | u) (((j | j | u') | u') | v) <;>
      simp [M, g, S, sel, c, D, Matrix.mul_apply, Fintype.sum_sum_type]
  have h3 := innerRank_mul_le_left (ρ.add ρ.neg).bordered.matrix S
  have h4 := equivalent_refl ρ
  unfold Equivalent IsValueZero at h4
  have h5 : innerRank M = innerRank D.bordered.matrix := innerRank_submatrix_equiv_left _ g
  have hc : Fintype.card D.ι = Fintype.card (ρ.add ρ.neg).ι + 2 := by
    simp [D]
    omega
  unfold IsValueZero
  rw [h2] at h1
  have h6 : Fintype.card (Unit ⊕ Unit) = 2 := rfl
  omega

theorem Equivalent.mul_congr_left (hR : IsSylvesterDomain R) {x x' y : LinearRepresentation R}
    (hx : x.IsFull) (hx' : x'.IsFull) (hy : y.IsFull) (h : x.Equivalent x') :
    (x.mul y).Equivalent (x'.mul y) := by
  have ht : ((x.add x'.neg).mul y).IsValueZero := isValueZero_mul_of_left h y
  let f : ((x.ι ⊕ y.ι) ⊕ (x'.ι ⊕ y.ι)) → ((x.ι ⊕ x'.ι) ⊕ y.ι) :=
    Sum.elim (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr) (Sum.elim (Sum.inl ∘ Sum.inr) Sum.inr)
  let P : Matrix ((x.ι ⊕ y.ι) ⊕ (x'.ι ⊕ y.ι)) ((x.ι ⊕ x'.ι) ⊕ y.ι) R :=
    of fun a b => if f a = b then 1 else 0
  have hst : ((x.mul y).add (x'.mul y).neg).Equivalent ((x.add x'.neg).mul y) := by
    refine equivalent_of_mul_eq P P ?_ ?_ ?_
    · ext ((a | a) | (a | a)) ((b | b) | b) <;>
        simp [P, f, Matrix.mul_apply, Fintype.sum_sum_type]
    · ext ((a | a) | (a | a)) <;> simp [P, f, mulVec, dotProduct, Fintype.sum_sum_type]
    · ext ((b | b) | b) <;> simp [P, f, vecMul, dotProduct, Fintype.sum_sum_type]
  exact IsValueZero.of_equivalent hR (isFull_mul hR (isFull_add hR hx (isFull_neg hx')) hy) hst ht

theorem Equivalent.mul_congr_right (hR : IsSylvesterDomain R) {x y y' : LinearRepresentation R}
    (hx : x.IsFull) (hy : y.IsFull) (hy' : y'.IsFull) (h : y.Equivalent y') :
    (x.mul y).Equivalent (x.mul y') := by
  have ht : (x.mul (y.add y'.neg)).IsValueZero := isValueZero_mul_of_right x h
  let P : Matrix (x.ι ⊕ (y.ι ⊕ y'.ι)) ((x.ι ⊕ y.ι) ⊕ (x.ι ⊕ y'.ι)) R :=
    of fun a b => Sum.elim
      (fun i => (if b = Sum.inl (Sum.inl i) then 1 else 0) -
        (if b = Sum.inr (Sum.inl i) then 1 else 0))
      (Sum.elim (fun k => if b = Sum.inl (Sum.inr k) then 1 else 0)
        (fun k => if b = Sum.inr (Sum.inr k) then 1 else 0)) a
  have hts : (x.mul (y.add y'.neg)).Equivalent ((x.mul y).add (x.mul y').neg) := by
    refine equivalent_of_mul_eq P P ?_ ?_ ?_
    · ext (a | a | a) ((b | b) | (b | b)) <;>
        simp [P, Matrix.mul_apply, Fintype.sum_sum_type]
    · ext (a | a | a) <;> simp [P, mulVec, dotProduct, Fintype.sum_sum_type]
    · ext ((b | b) | (b | b)) <;> simp [P, vecMul, dotProduct, Fintype.sum_sum_type]
  exact IsValueZero.of_equivalent hR (isFull_mul hR hx (isFull_add hR hy (isFull_neg hy')))
    hts.symm ht

end LinearRepresentation

end B0192
