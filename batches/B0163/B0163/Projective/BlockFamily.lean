module

public import B0163.Projective.BlockAction

@[expose] public section

namespace B0163

open Matrix

open scoped Kronecker

section General

variable {k : Type*} [Field k]

theorem rank_eq_of_left_inverse {ι κ ρ : Type*} [Fintype ι] [Fintype κ] [Fintype ρ] [DecidableEq ρ]
    (P : Matrix ι ρ k) (P' : Matrix ρ ι k) (h : P' * P = 1) (Y : Matrix ρ κ k) :
    (P * Y).rank = Y.rank := by
  refine le_antisymm (Matrix.rank_mul_le_right _ _) ?_
  have := Matrix.rank_mul_le_right P' (P * Y)
  rwa [← Matrix.mul_assoc, h, Matrix.one_mul] at this

theorem rank_eq_sum_col_fiber {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ] [DecidableEq τ]
    [DecidableEq ι] (M : Matrix ι κ k) (p : ι → τ) (q : κ → τ)
    (h : ∀ i j, M i j ≠ 0 → p i = q j) :
    M.rank = ∑ s, (M.submatrix id (Subtype.val : {j // q j = s} → κ)).rank := by
  rw [rank_eq_sum_fiber M p q h]
  refine Finset.sum_congr rfl fun s _ => ?_
  let P : Matrix ι {i // p i = s} k := Matrix.of fun i i' => if i = i'.val then 1 else 0
  let P' : Matrix {i // p i = s} ι k := Matrix.of fun i' i => if i = i'.val then 1 else 0
  have hP : P' * P = 1 := by
    ext a b
    rw [Matrix.mul_apply, Finset.sum_eq_single a.val]
    · simp only [P, P', Matrix.of_apply, ite_true, one_mul, Matrix.one_apply]
      by_cases hab : a = b
      · subst hab
        simp
      · rw [ite_eq_right (fun h => hab (Subtype.ext h)), ite_eq_right hab]
    · intro c _ hc
      simp [P', hc]
    · simp
  have e : M.submatrix id (Subtype.val : {j // q j = s} → κ) =
      P * M.submatrix (Subtype.val : {i // p i = s} → ι) (Subtype.val : {j // q j = s} → κ) := by
    ext i j
    rw [Matrix.mul_apply]
    by_cases hi : p i = s
    · rw [Finset.sum_eq_single ⟨i, hi⟩]
      · simp [P]
      · intro c _ hc
        simp only [P, Matrix.of_apply]
        rw [ite_eq_right (fun h => hc (Subtype.ext h.symm)), zero_mul]
      · simp
    · rw [Finset.sum_eq_zero]
      · simp only [submatrix_apply, id]
        by_contra hne
        exact hi ((h _ _ hne).trans j.2)
      · intro c _
        simp only [P, Matrix.of_apply]
        rw [ite_eq_right (fun h => hi (by rw [h]; exact c.2)), zero_mul]
  rw [e, rank_eq_of_left_inverse P P' hP]

theorem nullityAddCorank'_mul_le {ι κ ρ : Type*} [Fintype ι] [Fintype κ] [Fintype ρ]
    (A : Matrix ι κ k) (B : Matrix κ ρ k) :
    nullityAddCorank' (A * B) ≤ nullityAddCorank' A + nullityAddCorank' B := by
  have h1 := Matrix.rank_mul_ge A B
  have h2 := Matrix.rank_mul_le_left A B
  have h3 := Matrix.rank_mul_le_right A B
  have h4 := A.rank_le_card_width
  have h5 := A.rank_le_card_height
  have h6 := B.rank_le_card_width
  have h7 := B.rank_le_card_height
  unfold nullityAddCorank'
  omega

end General

variable {k : ℕ} {d m : Fin k → ℕ}

def blockEmbedding (m : Fin k → ℕ) (t : Fin k) (p : Fin (d t) × Fin (m t)) : BlockIndex d m :=
  ⟨t, p⟩

theorem rank_submatrix_subtype_eq {ρ : Type*} [Fintype ρ] (X : Matrix ρ (BlockIndex d m) ℂ)
    (t : Fin k) : (X.submatrix id (Subtype.val : {ω : BlockIndex d m // ω.1 = t} →
      BlockIndex d m)).rank = (X.submatrix id (blockEmbedding m t)).rank := by
  have h := rank_submatrix (X.submatrix id (Subtype.val : {ω : BlockIndex d m // ω.1 = t} →
    BlockIndex d m)) (Equiv.refl ρ) (Equiv.sigmaSubtype t).symm
  rw [← h]
  rfl

theorem submatrix_mul_of_support {ρ κ ρ' κ' : Type*} [Fintype κ] (X : Matrix ρ (BlockIndex d m) ℂ)
    (Y : Matrix (BlockIndex d m) κ ℂ) (f : ρ' → ρ) (g : κ' → κ) (t : Fin k)
    (hY : ∀ ω c, Y ω (g c) ≠ 0 → ω.1 = t) :
    (X * Y).submatrix f g =
      X.submatrix f (blockEmbedding m t) * Y.submatrix (blockEmbedding m t) g := by
  ext r c
  simp only [submatrix_apply, Matrix.mul_apply]
  rw [Fintype.sum_sigma, Finset.sum_eq_single t]
  · rfl
  · intro i _ hi
    refine Finset.sum_eq_zero fun p _ => ?_
    by_cases h0 : Y ⟨i, p⟩ (g c) = 0
    · rw [h0, mul_zero]
    · exact absurd (hY _ _ h0) hi
  · simp

theorem rank_submatrix_of_support {κ κ' : Type*} [Fintype κ] [Fintype κ']
    (Y : Matrix (BlockIndex d m) κ ℂ) (g : κ' → κ) (t : Fin k)
    (hY : ∀ ω c, Y ω (g c) ≠ 0 → ω.1 = t) :
    (Y.submatrix (blockEmbedding m t) g).rank = (Y.submatrix id g).rank := by
  classical
  have e : Y.submatrix id g = (1 : Matrix (BlockIndex d m) (BlockIndex d m) ℂ).submatrix id
      (blockEmbedding m t) * Y.submatrix (blockEmbedding m t) g := by
    have := submatrix_mul_of_support (1 : Matrix (BlockIndex d m) (BlockIndex d m) ℂ) Y id g t hY
    rwa [Matrix.one_mul] at this
  have hinv : (1 : Matrix (BlockIndex d m) (BlockIndex d m) ℂ).submatrix (blockEmbedding m t) id *
      (1 : Matrix (BlockIndex d m) (BlockIndex d m) ℂ).submatrix id (blockEmbedding m t) = 1 := by
    ext p q
    rw [Matrix.mul_apply, Finset.sum_eq_single (blockEmbedding m t p)]
    · simp [Matrix.one_apply, blockEmbedding]
    · intro c _ hc
      simp [Matrix.one_apply, Ne.symm hc]
    · simp
  rw [e, rank_eq_of_left_inverse _ _ hinv]

theorem mul_standardAction_submatrix {ρ ρ' : Type*} (X : Matrix ρ (BlockIndex d m) ℂ)
    (b : BlockAlgebra d) (f : ρ' → ρ) (t : Fin k) :
    (X * standardAction m b).submatrix f (blockEmbedding m t) =
      X.submatrix f (blockEmbedding m t) * (b t ⊗ₖ (1 : Matrix (Fin (m t)) (Fin (m t)) ℂ)) := by
  rw [submatrix_mul_of_support X (standardAction m b) f (blockEmbedding m t) t]
  · congr 1
    ext p q
    rw [submatrix_apply, blockEmbedding, blockEmbedding, standardAction, blockDiagonal'_apply_eq]
  · intro ω c h
    by_contra hne
    exact h (standardAction_apply_ne m b hne _ _)

theorem standardAction_mul_submatrix {κ κ' : Type*} [Fintype κ] (X : Matrix (BlockIndex d m) κ ℂ)
    (b : BlockAlgebra d) (g : κ' → κ) (t : Fin k) :
    (standardAction m b * X).submatrix (blockEmbedding m t) g =
      (b t ⊗ₖ (1 : Matrix (Fin (m t)) (Fin (m t)) ℂ)) * X.submatrix (blockEmbedding m t) g := by
  ext r c
  simp only [submatrix_apply, Matrix.mul_apply]
  rw [Fintype.sum_sigma, Finset.sum_eq_single t]
  · refine Finset.sum_congr rfl fun y _ => ?_
    obtain ⟨y1, y2⟩ := y
    obtain ⟨r1, r2⟩ := r
    rw [blockEmbedding, standardAction_apply_same, kronecker_apply]
    rfl
  · intro i _ hi
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [show standardAction m b (blockEmbedding m t r) ⟨i, p⟩ = 0 from
      standardAction_apply_ne m b (Ne.symm hi) _ _, zero_mul]
  · simp

theorem standardAction_blockUnit (i : Fin k) :
    standardAction m (blockUnit i : BlockAlgebra d) =
      Matrix.diagonal fun ω : BlockIndex d m => if ω.1 = i then 1 else 0 := by
  ext ⟨j, p⟩ ⟨j', q⟩
  by_cases hj : j = j'
  · subst hj
    rw [standardAction_apply_same, Matrix.diagonal_apply]
    by_cases hji : j = i
    · subst hji
      simp only [blockUnit, Pi.single_eq_same, ite_true]
      by_cases hpq : p = q
      · subst hpq
        simp
      · rw [ite_eq_right (fun h => hpq (eq_of_heq (Sigma.ext_iff.1 h).2))]
        obtain ⟨p1, p2⟩ := p
        obtain ⟨q1, q2⟩ := q
        by_cases h1 : p1 = q1
        · subst h1
          have h2 : p2 ≠ q2 := fun h => hpq (by rw [h])
          rw [Matrix.one_apply_ne h2, mul_zero]
        · rw [Matrix.one_apply_ne h1, zero_mul]
    · simp only [blockUnit, Pi.single_eq_of_ne hji, Matrix.zero_apply, zero_mul]
      simp [hji]
  · rw [standardAction_apply_ne m _ hj, Matrix.diagonal_apply_ne]
    intro h
    exact hj (Sigma.ext_iff.1 h).1

theorem support_of_intertwining (X : Matrix (BlockIndex d m) (BlockIndex d m) ℂ)
    (f : Fin k → Fin k)
    (hX : ∀ i, X * standardAction m (blockUnit i : BlockAlgebra d) =
      standardAction m (blockUnit (f i) : BlockAlgebra d) * X) :
    ∀ ω' ω, X ω' ω ≠ 0 → ω'.1 = f ω.1 := by
  intro ω' ω h
  have e := congrFun (congrFun (hX ω.1) ω') ω
  rw [standardAction_blockUnit, standardAction_blockUnit, Matrix.mul_diagonal,
    Matrix.diagonal_mul, ite_eq_left rfl, mul_one] at e
  by_contra hne
  rw [ite_eq_right hne, zero_mul] at e
  exact h e

theorem mul_support {X Y : Matrix (BlockIndex d m) (BlockIndex d m) ℂ} {f f' : Fin k → Fin k}
    (hX : ∀ ω' ω, X ω' ω ≠ 0 → ω'.1 = f ω.1) (hY : ∀ ω' ω, Y ω' ω ≠ 0 → ω'.1 = f' ω.1) :
    ∀ ω' ω, (X * Y) ω' ω ≠ 0 → ω'.1 = f (f' ω.1) := by
  intro ω' ω h
  rw [Matrix.mul_apply] at h
  obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have h1 := hX ω' c (left_ne_zero_of_mul hc)
  have h2 := hY c ω (right_ne_zero_of_mul hc)
  rw [h1, h2]

end B0163
