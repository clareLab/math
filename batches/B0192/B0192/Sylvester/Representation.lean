module

public import B0192.Fraction.SingularKernel
public import B0192.Sylvester.Domain

@[expose] public section

namespace B0192

open Matrix

variable {R : Type*} [Ring R] {ι κ α β : Type*}

theorem innerRank_le_of_rows [Fintype κ] (M : Matrix ι κ R) (e : ι ≃ α ⊕ β) :
    innerRank M ≤ innerRank (M.submatrix (e.symm ∘ Sum.inl) id) +
      innerRank (M.submatrix (e.symm ∘ Sum.inr) id) := by
  have h : M = (fromRows (M.submatrix (e.symm ∘ Sum.inl) id)
      (M.submatrix (e.symm ∘ Sum.inr) id)).submatrix e id := by
    ext i j
    rcases h : e i with a | b
    · simp [h, ← (Equiv.eq_symm_apply e).2 h]
    · simp [h, ← (Equiv.eq_symm_apply e).2 h]
  calc innerRank M ≤ innerRank (fromRows (M.submatrix (e.symm ∘ Sum.inl) id)
        (M.submatrix (e.symm ∘ Sum.inr) id)) := innerRank_le_of_eq_submatrix _ e id h
    _ ≤ _ := innerRank_fromRows_le _ _

theorem innerRank_le_of_cols [Fintype κ] [Fintype α] [Fintype β] (M : Matrix ι κ R)
    (e : κ ≃ α ⊕ β) :
    innerRank M ≤ innerRank (M.submatrix id (e.symm ∘ Sum.inl)) +
      innerRank (M.submatrix id (e.symm ∘ Sum.inr)) := by
  have h : M = (fromCols (M.submatrix id (e.symm ∘ Sum.inl))
      (M.submatrix id (e.symm ∘ Sum.inr))).submatrix id e := by
    ext i j
    rcases h : e j with a | b
    · simp [h, ← (Equiv.eq_symm_apply e).2 h]
    · simp [h, ← (Equiv.eq_symm_apply e).2 h]
  calc innerRank M ≤ innerRank (fromCols (M.submatrix id (e.symm ∘ Sum.inl))
        (M.submatrix id (e.symm ∘ Sum.inr))) := by
        exact innerRank_le_of_eq_submatrix _ id e h
    _ ≤ _ := innerRank_fromCols_le _ _

namespace LinearRepresentation

theorem bordered_matrix_eq (ρ : LinearRepresentation R) :
    ρ.bordered.matrix = fromBlocks ρ.matrix (of fun a _ => ρ.right a) (of fun _ b => ρ.left b) 0 :=
  rfl

def IsFull (ρ : LinearRepresentation R) : Prop :=
  innerRank ρ.matrix = Fintype.card ρ.ι

def IsValueZero (ρ : LinearRepresentation R) : Prop :=
  innerRank ρ.bordered.matrix ≤ Fintype.card ρ.ι

def Equivalent (ρ σ : LinearRepresentation R) : Prop :=
  (ρ.add σ.neg).IsValueZero

abbrev empty : LinearRepresentation R where
  ι := Empty
  matrix := 0
  left := 0
  right := 0

theorem isValueZero_iff_of_equiv {ρ σ : LinearRepresentation R} (e : σ.ι ≃ ρ.ι)
    (hm : ∀ a b, σ.matrix a b = ρ.matrix (e a) (e b)) (hl : ∀ a, σ.left a = ρ.left (e a))
    (hr : ∀ a, σ.right a = ρ.right (e a)) : σ.IsValueZero ↔ ρ.IsValueZero := by
  have h : σ.bordered.matrix = ρ.bordered.matrix.submatrix (Equiv.sumCongr e (Equiv.refl Unit))
      (Equiv.sumCongr e (Equiv.refl Unit)) := by
    ext (a | u) (b | v) <;> simp [hm, hl, hr]
  unfold IsValueZero
  rw [h, innerRank_submatrix_equiv, Fintype.card_congr e]

theorem isFull_iff_of_equiv {ρ σ : LinearRepresentation R} (e : σ.ι ≃ ρ.ι)
    (hm : ∀ a b, σ.matrix a b = ρ.matrix (e a) (e b)) : σ.IsFull ↔ ρ.IsFull := by
  have h : σ.matrix = ρ.matrix.submatrix e e := by
    ext a b
    simp [hm]
  unfold IsFull
  rw [h, innerRank_submatrix_equiv, Fintype.card_congr e]

theorem isValueZero_neg_iff (ρ : LinearRepresentation R) :
    ρ.neg.IsValueZero ↔ ρ.IsValueZero := by
  let U : Matrix (ρ.ι ⊕ Unit) (ρ.ι ⊕ Unit) R := fromBlocks 1 0 0 (-1)
  have hU : U * U = 1 := by
    simp [U, fromBlocks_multiply, fromBlocks_one]
  have h : ρ.neg.bordered.matrix = U * ρ.bordered.matrix := by
    ext (a | u) (b | v) <;>
      simp [U, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  unfold IsValueZero
  rw [h, innerRank_mul_eq_of_mul_eq_one U U hU]

theorem isValueZero_of_left_eq {ρ : LinearRepresentation R} (c : ρ.ι → R)
    (hl : ρ.left = c ᵥ* ρ.matrix) (hr : c ⬝ᵥ ρ.right = 0) : ρ.IsValueZero := by
  have h : ρ.bordered.matrix = fromRows 1 (of fun _ b => c b) *
      fromCols ρ.matrix (of fun a _ => ρ.right a) := by
    ext (a | u) (b | v)
    · simp [Matrix.mul_apply, Matrix.one_apply]
    · simp [Matrix.mul_apply, Matrix.one_apply]
    · simp [Matrix.mul_apply, hl, vecMul, dotProduct]
    · simpa [bordered_matrix_eq, Matrix.mul_apply, dotProduct] using hr.symm
  unfold IsValueZero
  rw [h]
  exact (innerRank_mul_le_right _ _).trans (innerRank_le_height _)

theorem equivalent_of_mul_eq {ρ σ : LinearRepresentation R} (P Q : Matrix ρ.ι σ.ι R)
    (h₁ : ρ.matrix * P = Q * σ.matrix) (h₂ : Q *ᵥ σ.right = ρ.right)
    (h₃ : ρ.left ᵥ* P = σ.left) : ρ.Equivalent σ := by
  have e₁ : ∀ i j, ∑ k, ρ.matrix i k * P k j = ∑ l, Q i l * σ.matrix l j := fun i j => by
    simpa [Matrix.mul_apply] using congrFun (congrFun h₁ i) j
  have e₂ : ∀ i, ∑ l, Q i l * σ.right l = ρ.right i := fun i => by
    simpa [mulVec, dotProduct] using congrFun h₂ i
  have e₃ : ∀ j, ∑ k, ρ.left k * P k j = σ.left j := fun j => by
    simpa [vecMul, dotProduct] using congrFun h₃ j
  have key : (ρ.add σ.neg).bordered.matrix =
      fromBlocks (fromRows ρ.matrix 0) (fromRows Q 1) (of fun _ b => ρ.left b) 0 *
      fromBlocks (fromCols 1 (-P)) 0 (fromCols 0 σ.matrix) (of fun a _ => σ.right a) := by
    ext ((i | i) | u) ((j | j) | v) <;>
      simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, e₁, e₂,
        e₃]
  unfold Equivalent IsValueZero
  rw [key]
  exact innerRank_mul_le_card _ _

theorem equivalent_refl (ρ : LinearRepresentation R) : ρ.Equivalent ρ :=
  equivalent_of_mul_eq 1 1 (by simp) (by simp) (by simp)

theorem equivalent_of_equiv {ρ σ : LinearRepresentation R} (e : σ.ι ≃ ρ.ι)
    (hm : ∀ a b, σ.matrix a b = ρ.matrix (e a) (e b)) (hl : ∀ a, σ.left a = ρ.left (e a))
    (hr : ∀ a, σ.right a = ρ.right (e a)) : ρ.Equivalent σ := by
  unfold Equivalent
  refine (isValueZero_iff_of_equiv (ρ := ρ.add ρ.neg) (Equiv.sumCongr (Equiv.refl _) e)
    ?_ ?_ ?_).2 (equivalent_refl ρ)
  · rintro (a | a) (b | b) <;> simp [hm]
  · rintro (a | a) <;> simp [hl]
  · rintro (a | a) <;> simp [hr]

theorem isValueZero_iff_equivalent_empty (ρ : LinearRepresentation R) :
    ρ.IsValueZero ↔ ρ.Equivalent empty := by
  unfold Equivalent
  refine (isValueZero_iff_of_equiv (ρ := ρ) (Equiv.sumEmpty ρ.ι Empty) ?_ ?_ ?_).symm
  · rintro (a | a) (b | b) <;> first | exact a.elim | exact b.elim | simp
  · rintro (a | a) <;> first | exact a.elim | simp
  · rintro (a | a) <;> first | exact a.elim | simp

def sumRightComm (A B C : Type*) : (A ⊕ B) ⊕ C ≃ (A ⊕ C) ⊕ B where
  toFun := Sum.elim (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr) (Sum.inl ∘ Sum.inr)
  invFun := Sum.elim (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr) (Sum.inl ∘ Sum.inr)
  left_inv := by rintro ((a | b) | c) <;> rfl
  right_inv := by rintro ((a | c) | b) <;> rfl

def topRows (ρ σ : LinearRepresentation R) : Matrix (ρ.ι ⊕ σ.ι) ((ρ.ι ⊕ σ.ι) ⊕ Unit) R :=
  fromCols (fromBlocks ρ.matrix 0 0 σ.matrix) (of fun x _ => Sum.elim ρ.right σ.right x)

def leftRow {κ : Type*} (l : κ → R) : Matrix Unit (κ ⊕ Unit) R :=
  of fun _ c => Sum.elim l 0 c

theorem bordered_add (ρ σ : LinearRepresentation R) :
    (ρ.add σ).bordered.matrix = fromRows (topRows ρ σ) (leftRow (Sum.elim ρ.left σ.left)) := by
  ext ((i | i) | u) ((j | j) | v) <;> simp [topRows, leftRow]

theorem innerRank_fromRows_topRows_left_le {ρ : LinearRepresentation R}
    (σ : LinearRepresentation R) (hρ : ρ.IsValueZero) :
    innerRank (fromRows (topRows ρ σ) (leftRow (Sum.elim ρ.left 0))) ≤
      Fintype.card ρ.ι + Fintype.card σ.ι := by
  set M := fromRows (topRows ρ σ) (leftRow (Sum.elim ρ.left 0))
  set e := sumRightComm ρ.ι σ.ι Unit
  have h1 := innerRank_le_of_rows M e
  have h2 := innerRank_le_height (M.submatrix (e.symm ∘ Sum.inr) id)
  have h3 := innerRank_le_of_cols (M.submatrix (e.symm ∘ Sum.inl) id) e
  have h4 : (M.submatrix (e.symm ∘ Sum.inl) id).submatrix id (e.symm ∘ Sum.inl) =
      ρ.bordered.matrix := by
    ext (i | u) (j | v) <;> simp [M, e, sumRightComm, topRows, leftRow]
  have h5 : (M.submatrix (e.symm ∘ Sum.inl) id).submatrix id (e.symm ∘ Sum.inr) = 0 := by
    ext (i | u) j <;> simp [M, e, sumRightComm, topRows, leftRow]
  rw [h4] at h3
  rw [h5, innerRank_zero] at h3
  unfold IsValueZero at hρ
  omega

theorem innerRank_fromRows_topRows_right_le (ρ : LinearRepresentation R)
    {σ : LinearRepresentation R} (hσ : σ.IsValueZero) :
    innerRank (fromRows (topRows ρ σ) (leftRow (Sum.elim 0 σ.left))) ≤
      Fintype.card ρ.ι + Fintype.card σ.ι := by
  set M := fromRows (topRows ρ σ) (leftRow (Sum.elim 0 σ.left))
  set e := Equiv.sumAssoc ρ.ι σ.ι Unit
  have h1 := innerRank_le_of_rows M e
  have h2 := innerRank_le_height (M.submatrix (e.symm ∘ Sum.inl) id)
  have h3 := innerRank_le_of_cols (M.submatrix (e.symm ∘ Sum.inr) id) e
  have h4 : (M.submatrix (e.symm ∘ Sum.inr) id).submatrix id (e.symm ∘ Sum.inr) =
      σ.bordered.matrix := by
    ext (i | u) (j | v) <;> simp [M, e, topRows, leftRow]
  have h5 : (M.submatrix (e.symm ∘ Sum.inr) id).submatrix id (e.symm ∘ Sum.inl) = 0 := by
    ext (i | u) j <;> simp [M, e, topRows, leftRow]
  rw [h4] at h3
  rw [h5, innerRank_zero] at h3
  unfold IsValueZero at hσ
  omega

theorem le_innerRank_fromRows_topRows_left (hR : IsSylvesterDomain R)
    (ρ : LinearRepresentation R) {σ : LinearRepresentation R} (hσ : σ.IsFull) :
    innerRank ρ.bordered.matrix + Fintype.card σ.ι ≤
      innerRank (fromRows (topRows ρ σ) (leftRow (Sum.elim ρ.left 0))) := by
  set M := fromRows (topRows ρ σ) (leftRow (Sum.elim ρ.left 0))
  set e := sumRightComm ρ.ι σ.ι Unit
  have h : M.submatrix e.symm e.symm = fromBlocks ρ.bordered.matrix 0
      (of fun j x => Sum.elim 0 (fun _ => σ.right j) x) σ.matrix := by
    ext ((i | u) | j) ((i' | u') | j') <;> simp [M, e, sumRightComm, topRows, leftRow]
  have h1 := hR.add_le_innerRank_fromBlocks' ρ.bordered.matrix
    (of fun j x => Sum.elim 0 (fun _ => σ.right j) x) σ.matrix
  rw [← h, innerRank_submatrix_equiv] at h1
  unfold IsFull at hσ
  omega

theorem IsValueZero.add (hR : IsSylvesterDomain R) {ρ σ : LinearRepresentation R}
    (hρ : ρ.IsValueZero) (hσ : σ.IsValueZero) : (ρ.add σ).IsValueZero := by
  unfold IsValueZero
  have hsum : leftRow (Sum.elim ρ.left σ.left) =
      leftRow (Sum.elim ρ.left (0 : σ.ι → R)) + leftRow (Sum.elim (0 : ρ.ι → R) σ.left) := by
    ext u ((i | i) | v) <;> simp [leftRow]
  have hc : Fintype.card (ρ.add σ).ι = Fintype.card ρ.ι + Fintype.card σ.ι := by simp
  rw [bordered_add, hsum, hc]
  exact hR.innerRank_fromRows_add_le _ _ _ (innerRank_fromRows_topRows_left_le σ hρ)
    (innerRank_fromRows_topRows_right_le ρ hσ)

theorem IsValueZero.of_add (hR : IsSylvesterDomain R) {ρ σ : LinearRepresentation R}
    (hσf : σ.IsFull) (h : (ρ.add σ).IsValueZero) (hσ : σ.IsValueZero) : ρ.IsValueZero := by
  have h1 : innerRank (fromRows (topRows ρ σ) (leftRow (Sum.elim ρ.left σ.left))) ≤
      Fintype.card ρ.ι + Fintype.card σ.ι := by
    rw [← bordered_add]
    simpa [IsValueZero] using h
  have h2 : innerRank (fromRows (topRows ρ σ) (leftRow (Sum.elim (0 : ρ.ι → R) σ.neg.left))) ≤
      Fintype.card ρ.ι + Fintype.card σ.ι :=
    innerRank_fromRows_topRows_right_le ρ (σ := σ.neg) ((isValueZero_neg_iff σ).2 hσ)
  have h3 := hR.innerRank_fromRows_add_le _ _ _ h1 h2
  have hsum : leftRow (Sum.elim ρ.left σ.left) + leftRow (Sum.elim (0 : ρ.ι → R) σ.neg.left) =
      leftRow (Sum.elim ρ.left 0) := by
    ext u ((i | i) | v) <;> simp [leftRow]
  rw [hsum] at h3
  have h4 := le_innerRank_fromRows_topRows_left hR ρ hσf
  unfold IsValueZero
  omega

theorem isFull_add (hR : IsSylvesterDomain R) {ρ σ : LinearRepresentation R} (hρ : ρ.IsFull)
    (hσ : σ.IsFull) : (ρ.add σ).IsFull :=
  hR.innerRank_fromBlocks_diagonal hρ hσ

theorem isFull_mul (hR : IsSylvesterDomain R) {ρ σ : LinearRepresentation R} (hρ : ρ.IsFull)
    (hσ : σ.IsFull) : (ρ.mul σ).IsFull :=
  hR.innerRank_fromBlocks_triangular hρ hσ _

theorem isFull_neg {ρ : LinearRepresentation R} (hρ : ρ.IsFull) : ρ.neg.IsFull :=
  hρ

theorem isFull_ofElement (hR : IsSylvesterDomain R) (r : R) : (ofElement r).IsFull :=
  hR.innerRank_one

theorem isFull_empty : (empty : LinearRepresentation R).IsFull :=
  le_antisymm (innerRank_le_height _) (Nat.zero_le _)

theorem isFull_bordered {ρ : LinearRepresentation R} (hρ : ¬ρ.IsValueZero) :
    ρ.bordered.IsFull := by
  unfold IsValueZero at hρ
  unfold IsFull
  have := innerRank_le_height ρ.bordered.matrix
  have hc : Fintype.card ρ.bordered.ι = Fintype.card ρ.ι + 1 := by simp
  omega

theorem Equivalent.symm {ρ σ : LinearRepresentation R} (h : ρ.Equivalent σ) :
    σ.Equivalent ρ := by
  unfold Equivalent at h ⊢
  rw [← isValueZero_neg_iff] at h
  refine (isValueZero_iff_of_equiv (ρ := (ρ.add σ.neg).neg) (Equiv.sumComm _ _) ?_ ?_ ?_).2 h
  · rintro (a | a) (b | b) <;> simp
  · rintro (a | a) <;> simp
  · rintro (a | a) <;> simp

theorem Equivalent.trans (hR : IsSylvesterDomain R) {ρ σ τ : LinearRepresentation R}
    (hσ : σ.IsFull) (h₁ : ρ.Equivalent σ) (h₂ : σ.Equivalent τ) : ρ.Equivalent τ := by
  have hs := IsValueZero.add hR h₁ h₂
  let e : (ρ.ι ⊕ τ.ι) ⊕ (σ.ι ⊕ σ.ι) ≃ (ρ.ι ⊕ σ.ι) ⊕ (σ.ι ⊕ τ.ι) :=
    { toFun := Sum.elim (Sum.elim (Sum.inl ∘ Sum.inl) (Sum.inr ∘ Sum.inr))
        (Sum.elim (Sum.inl ∘ Sum.inr) (Sum.inr ∘ Sum.inl))
      invFun := Sum.elim (Sum.elim (Sum.inl ∘ Sum.inl) (Sum.inr ∘ Sum.inl))
        (Sum.elim (Sum.inr ∘ Sum.inr) (Sum.inl ∘ Sum.inr))
      left_inv := by rintro ((a | a) | (a | a)) <;> rfl
      right_inv := by rintro ((a | a) | (a | a)) <;> rfl }
  have hs' : ((ρ.add τ.neg).add (σ.neg.add σ)).IsValueZero := by
    refine (isValueZero_iff_of_equiv (ρ := (ρ.add σ.neg).add (σ.add τ.neg)) e ?_ ?_ ?_).2 hs
    · rintro ((a | a) | (a | a)) ((b | b) | (b | b)) <;> simp [e]
    · rintro ((a | a) | (a | a)) <;> simp [e]
    · rintro ((a | a) | (a | a)) <;> simp [e]
  have hz : (σ.neg.add σ).IsValueZero := by
    refine (isValueZero_iff_of_equiv (ρ := σ.add σ.neg) (Equiv.sumComm _ _) ?_ ?_ ?_).2
      (equivalent_refl σ)
    · rintro (a | a) (b | b) <;> simp
    · rintro (a | a) <;> simp
    · rintro (a | a) <;> simp
  exact IsValueZero.of_add hR (isFull_add hR (isFull_neg hσ) hσ) hs' hz

theorem IsValueZero.of_equivalent (hR : IsSylvesterDomain R) {ρ σ : LinearRepresentation R}
    (hσ : σ.IsFull) (h : ρ.Equivalent σ) (hz : σ.IsValueZero) : ρ.IsValueZero :=
  (isValueZero_iff_equivalent_empty ρ).2
    (h.trans hR hσ ((isValueZero_iff_equivalent_empty σ).1 hz))

end LinearRepresentation

end B0192
