module

public import B0114.SignMatrix.Commutator

@[expose] public section

namespace B0114

open Matrix Module

theorem card_le_rank_of_mul_eq_one {F : Type*} [Field F] {G : Type*} [Fintype G] [DecidableEq G]
    {N : ℕ} (W : Matrix G (Fin N) F) (U : Matrix (Fin N) G F) (h : W * U = 1) :
    Fintype.card G ≤ U.rank ∧ Fintype.card G ≤ W.rank := by
  constructor
  · have := rank_mul_le_right W U
    rwa [h, rank_one] at this
  · have := rank_mul_le_left W U
    rwa [h, rank_one] at this

theorem ne_zero_of_map_ne_zero {K L : Type*} [Field K] [Field L] (f : K →+* L) {m n : Type*}
    (X : Matrix m n K) (i : m) (j : n) (h : (X.map f) i j ≠ 0) : X i j ≠ 0 := fun h0 =>
  h (by simp [h0])

theorem three_block_rank_bound_aux {F : Type*} [Field F] {G₁ G₂ G₃ α β : Type*} [Fintype G₁]
    [Fintype G₂] [Fintype G₃] [DecidableEq G₁] [DecidableEq G₂] [DecidableEq G₃] [Fintype α]
    [DecidableEq α] [Fintype β] [DecidableEq β] {N : ℕ}
    (W₁ : Matrix G₁ (Fin N) F) (W₂ : Matrix G₂ (Fin N) F) (W₃ : Matrix G₃ (Fin N) F)
    (U₁ : Matrix (Fin N) G₁ F) (U₂ : Matrix (Fin N) G₂ F) (U₃ : Matrix (Fin N) G₃ F)
    (ρ₁ : G₁ → α) (ρ₂ : G₂ → α) (ρ₃ : G₃ → α) (σ₁ : G₁ → β) (σ₂ : G₂ → β) (σ₃ : G₃ → β)
    (h₁ : W₁ * U₁ = 1) (h₂ : W₂ * U₂ = 1) (h₃ : W₃ * U₃ = 1)
    (hR : ∀ i j, (W₂ * U₁) i j ≠ 0 → ρ₂ i = ρ₁ j)
    (hC : ∀ i j, (W₃ * U₂) i j ≠ 0 → σ₃ i = σ₂ j)
    (hV : ∀ i j, (W₃ * U₁) i j ≠ 0 → ρ₃ i = ρ₁ j ∨ σ₃ i = σ₁ j)
    (hdC : ∀ i j, σ₃ i = σ₂ j → ρ₃ i ≠ ρ₂ j)
    (hdR : ∀ i j, ρ₂ i = ρ₁ j → σ₂ i ≠ σ₁ j) :
    Fintype.card G₁ + 5 * Fintype.card G₂ + Fintype.card G₃ ≤ 6 * N := by
  classical
  obtain ⟨u1, -⟩ := card_le_rank_of_mul_eq_one W₁ U₁ h₁
  obtain ⟨u2, w2⟩ := card_le_rank_of_mul_eq_one W₂ U₂ h₂
  obtain ⟨-, w3⟩ := card_le_rank_of_mul_eq_one W₃ U₃ h₃
  have sR := rank_mul_ge W₂ U₁
  have sC := rank_mul_ge W₃ U₂
  rw [Fintype.card_fin] at sR sC
  have hS : (W₃ * U₂) * (W₂ * U₁) - W₃ * U₁ = W₃ * (U₂ * W₂ - 1) * U₁ := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
  have hZ : (U₂ * W₂ - 1) * U₂ = 0 := by
    rw [Matrix.sub_mul, Matrix.mul_assoc, h₂, Matrix.mul_one, Matrix.one_mul, sub_self]
  have hS1 := rank_add_rank_le_card_of_mul_eq_zero hZ
  rw [Fintype.card_fin] at hS1
  have hS2 : ((W₃ * U₂) * (W₂ * U₁) - W₃ * U₁).rank ≤ (U₂ * W₂ - 1).rank := by
    rw [hS]
    exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  let L := FractionRing (MvPolynomial (α ⊕ β) F)
  let φ := algebraMap F L
  let ξ : α → L := fun p => algebraMap (MvPolynomial (α ⊕ β) F) L
    (MvPolynomial.X (Sum.inl p))
  let η : β → L := fun q => algebraMap (MvPolynomial (α ⊕ β) F) L
    (MvPolynomial.X (Sum.inr q))
  have gC : (W₃ * U₂).rank ≤ (commutator ξ ρ₃ ρ₂ ((W₃ * U₂).map φ)).rank :=
    rank_le_rank_commutator (W₃ * U₂) ρ₃ ρ₂ σ₃ σ₂ hC hdC Sum.inl Sum.inl_injective
  have gR : (W₂ * U₁).rank ≤ (commutator η σ₂ σ₁ ((W₂ * U₁).map φ)).rank :=
    rank_le_rank_commutator (W₂ * U₁) σ₂ σ₁ ρ₂ ρ₁ hR hdR Sum.inr Sum.inr_injective
  have hid : commutator ξ ρ₃ ρ₁ (commutator η σ₃ σ₁
      ((W₃ * U₂).map φ * (W₂ * U₁).map φ - (W₃ * U₁).map φ)) =
      commutator ξ ρ₃ ρ₂ ((W₃ * U₂).map φ) * commutator η σ₂ σ₁ ((W₂ * U₁).map φ) := by
    rw [commutator_sub, commutator_sub]
    have e1 : commutator ξ ρ₃ ρ₁ (commutator η σ₃ σ₁ ((W₃ * U₁).map φ)) = 0 :=
      commutator_commutator_eq_zero ξ η ρ₃ ρ₁ σ₃ σ₁ _ fun i j h =>
        hV i j (ne_zero_of_map_ne_zero φ _ i j h)
    have e2 : commutator η σ₃ σ₁ ((W₃ * U₂).map φ * (W₂ * U₁).map φ) =
        (W₃ * U₂).map φ * commutator η σ₂ σ₁ ((W₂ * U₁).map φ) := by
      rw [commutator_mul η σ₃ σ₂ σ₁,
        commutator_eq_zero η σ₃ σ₂ _ fun i j h => hC i j (ne_zero_of_map_ne_zero φ _ i j h),
        Matrix.zero_mul, zero_add]
    have e3 : commutator ξ ρ₃ ρ₁ ((W₃ * U₂).map φ * commutator η σ₂ σ₁ ((W₂ * U₁).map φ)) =
        commutator ξ ρ₃ ρ₂ ((W₃ * U₂).map φ) * commutator η σ₂ σ₁ ((W₂ * U₁).map φ) := by
      rw [commutator_mul ξ ρ₃ ρ₂ ρ₁,
        commutator_commutator_eq_zero ξ η ρ₂ ρ₁ σ₂ σ₁ _ fun i j h =>
          Or.inl (hR i j (ne_zero_of_map_ne_zero φ _ i j h)),
        Matrix.mul_zero, add_zero]
    rw [e2, e3, e1, sub_zero]
  have hmapS : (W₃ * U₂).map φ * (W₂ * U₁).map φ - (W₃ * U₁).map φ =
      ((W₃ * U₂) * (W₂ * U₁) - W₃ * U₁).map φ := by
    simp only [Matrix.map_sub _ (map_sub φ), Matrix.map_mul]
  have four : (commutator ξ ρ₃ ρ₂ ((W₃ * U₂).map φ) *
      commutator η σ₂ σ₁ ((W₂ * U₁).map φ)).rank ≤
      4 * ((W₃ * U₂) * (W₂ * U₁) - W₃ * U₁).rank := by
    rw [← hid]
    refine (rank_commutator_le _ _ _ _).trans ?_
    refine (Nat.mul_le_mul_left 2 (rank_commutator_le _ _ _ _)).trans ?_
    rw [hmapS]
    have := rank_map_le φ ((W₃ * U₂) * (W₂ * U₁) - W₃ * U₁)
    omega
  have syl := rank_mul_ge (commutator ξ ρ₃ ρ₂ ((W₃ * U₂).map φ))
    (commutator η σ₂ σ₁ ((W₂ * U₁).map φ))
  omega

theorem three_block_rank_bound {F : Type*} [Field F] {K α β : Type*} [Fintype K] [DecidableEq K]
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] (M : Matrix K K F)
    (p₁ p₂ p₃ : K → Prop) [DecidablePred p₁] [DecidablePred p₂] [DecidablePred p₃]
    (ρ : K → α) (σ : K → β)
    (h₁ : ∀ k k', p₁ k → p₁ k' → M k k' = if k = k' then 1 else 0)
    (h₂ : ∀ k k', p₂ k → p₂ k' → M k k' = if k = k' then 1 else 0)
    (h₃ : ∀ k k', p₃ k → p₃ k' → M k k' = if k = k' then 1 else 0)
    (hR : ∀ k k', p₂ k → p₁ k' → M k k' ≠ 0 → ρ k = ρ k')
    (hC : ∀ k k', p₃ k → p₂ k' → M k k' ≠ 0 → σ k = σ k')
    (hV : ∀ k k', p₃ k → p₁ k' → M k k' ≠ 0 → ρ k = ρ k' ∨ σ k = σ k')
    (hdC : ∀ k k', p₃ k → p₂ k' → σ k = σ k' → ρ k ≠ ρ k')
    (hdR : ∀ k k', p₂ k → p₁ k' → ρ k = ρ k' → σ k ≠ σ k') :
    Fintype.card {k // p₁ k} + 5 * Fintype.card {k // p₂ k} + Fintype.card {k // p₃ k} ≤
      6 * M.rank := by
  obtain ⟨W, U, hWU⟩ := exists_mul_eq_rank M
  have hsub : ∀ (p q : K → Prop), W.submatrix (Subtype.val : {k // p k} → K) id *
      U.submatrix id (Subtype.val : {k // q k} → K) =
      M.submatrix (Subtype.val : {k // p k} → K) (Subtype.val : {k // q k} → K) := by
    intro p q
    rw [← submatrix_mul _ _ _ _ _ Function.bijective_id]
    exact congrArg (fun X : Matrix K K F => X.submatrix (Subtype.val : {k // p k} → K)
      (Subtype.val : {k // q k} → K)) hWU.symm
  have hId : ∀ (p : K → Prop), (∀ k k', p k → p k' → M k k' = if k = k' then 1 else 0) →
      W.submatrix (Subtype.val : {k // p k} → K) id *
        U.submatrix id (Subtype.val : {k // p k} → K) = 1 := by
    intro p hp
    rw [hsub]
    ext a b
    rw [Matrix.submatrix_apply, hp _ _ a.2 b.2, Matrix.one_apply]
    simp [Subtype.ext_iff]
  have hent : ∀ (p q : K → Prop) (i : {k // p k}) (j : {k // q k}),
      (W.submatrix (Subtype.val : {k // p k} → K) id *
        U.submatrix id (Subtype.val : {k // q k} → K)) i j = M i.1 j.1 := by
    intro p q i j
    rw [hsub]
    rfl
  exact three_block_rank_bound_aux (W.submatrix (Subtype.val : {k // p₁ k} → K) id)
    (W.submatrix (Subtype.val : {k // p₂ k} → K) id)
    (W.submatrix (Subtype.val : {k // p₃ k} → K) id)
    (U.submatrix id (Subtype.val : {k // p₁ k} → K))
    (U.submatrix id (Subtype.val : {k // p₂ k} → K))
    (U.submatrix id (Subtype.val : {k // p₃ k} → K))
    (fun i => ρ i.1) (fun i => ρ i.1) (fun i => ρ i.1)
    (fun i => σ i.1) (fun i => σ i.1) (fun i => σ i.1)
    (hId p₁ h₁) (hId p₂ h₂) (hId p₃ h₃)
    (fun i j h => hR i.1 j.1 i.2 j.2 (by rwa [hent] at h))
    (fun i j h => hC i.1 j.1 i.2 j.2 (by rwa [hent] at h))
    (fun i j h => hV i.1 j.1 i.2 j.2 (by rwa [hent] at h))
    (fun i j h => hdC i.1 j.1 i.2 j.2 h)
    (fun i j h => hdR i.1 j.1 i.2 j.2 h)

end B0114
