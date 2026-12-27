module

public import B0099.PartialShift.Basic

@[expose] public section

namespace B0099

open B0044 (partialMapMatrix)

variable (K L : ℕ) (F : Type*) [Field F]

def firstHalfProjection : Matrix (Fin (2 * K) × Fin L) (Fin (2 * K) × Fin L) F :=
  coordinateProjection F fun p => decide (p.1.val < K)

theorem secondShift_pow_eq :
    partialMapMatrix F (secondShift K L) ^ L = firstHalfProjection K L F :=
  secondShift_pow K L F

theorem firstHalfProjection_mul_self :
    firstHalfProjection K L F * firstHalfProjection K L F = firstHalfProjection K L F := by
  rw [firstHalfProjection, coordinateProjection_mul_coordinateProjection]
  simp

theorem firstHalfProjection_mul_firstShift_pow :
    firstHalfProjection K L F * partialMapMatrix F (firstShift K L) ^ K = 0 := by
  ext p q
  rw [firstHalfProjection, coordinateProjection_mul_apply, firstShift_pow_apply, Matrix.zero_apply]
  split_ifs with h1 h2
  · have := h2.1
    simp only [decide_eq_true_eq] at h1
    omega
  · rfl
  · rfl

theorem firstShift_pow_mul_firstHalfProjection :
    partialMapMatrix F (firstShift K L) ^ K * firstHalfProjection K L F =
      partialMapMatrix F (firstShift K L) ^ K := by
  ext p q
  have := p.1.isLt
  rw [firstHalfProjection, mul_coordinateProjection_apply, firstShift_pow_apply]
  simp only [decide_eq_true_eq]
  split_ifs <;> first | rfl | omega

theorem card_le_rank_firstShift_pow :
    K * L ≤ (partialMapMatrix F (firstShift K L) ^ K).rank := by
  have := B0044.card_le_rank_of_cols (κ := Fin K × Fin L)
    (partialMapMatrix F (firstShift K L) ^ K) (fun t => (⟨t.1.val, by omega⟩, t.2))
    (fun t => (⟨t.1.val + K, by omega⟩, t.2)) (fun _ => 1)
    (fun x y h => by
      simp only [Prod.ext_iff, Fin.ext_iff] at h ⊢
      omega)
    (fun _ => one_ne_zero) fun t i => by
      rw [firstShift_pow_apply]
      refine if_congr ?_ rfl rfl
      simp only [Prod.ext_iff, Fin.ext_iff]
  simpa using this

theorem weighted_rank_distance (A' B' : Matrix (Fin (2 * K) × Fin L) (Fin (2 * K) × Fin L) F)
    (hc : A' * B' = B' * A') :
    K * L ≤ L * (partialMapMatrix F (secondShift K L) - A').rank +
      K * (partialMapMatrix F (firstShift K L) - B').rank := by
  have h := rank_pow_le_of_idempotent (p := L) (k := K) (A := partialMapMatrix F (secondShift K L))
    (B := partialMapMatrix F (firstShift K L))
    (by rw [secondShift_pow_eq, firstHalfProjection_mul_self])
    (by rw [secondShift_pow_eq, firstHalfProjection_mul_firstShift_pow])
    (by rw [secondShift_pow_eq, firstShift_pow_mul_firstHalfProjection]) hc
  have h2 := card_le_rank_firstShift_pow K L F
  omega

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ℕ)

theorem blockDiagonal_const_pow (X : Matrix ι ι F) (n : ℕ) :
    (Matrix.blockDiagonal fun _ : Fin r => X) ^ n =
      Matrix.blockDiagonal fun _ : Fin r => X ^ n := by
  rw [← Matrix.blockDiagonal_pow]
  rfl

omit [DecidableEq ι] in
theorem blockDiagonal_const_mul (X Y : Matrix ι ι F) :
    (Matrix.blockDiagonal fun _ : Fin r => X) * Matrix.blockDiagonal (fun _ : Fin r => Y) =
      Matrix.blockDiagonal fun _ : Fin r => X * Y :=
  (Matrix.blockDiagonal_mul _ _).symm

omit [Fintype ι] [DecidableEq ι] in
theorem blockDiagonal_const_sub (X Y : Matrix ι ι F) :
    (Matrix.blockDiagonal fun _ : Fin r => X) - Matrix.blockDiagonal (fun _ : Fin r => Y) =
      Matrix.blockDiagonal fun _ : Fin r => X - Y :=
  (Matrix.blockDiagonal_sub _ _).symm

omit [Fintype ι] [DecidableEq ι] in
theorem blockDiagonal_const_zero :
    (Matrix.blockDiagonal fun _ : Fin r => (0 : Matrix ι ι F)) = 0 :=
  Matrix.blockDiagonal_zero

end

variable (r : ℕ)

theorem weighted_rank_distance_blockDiagonal
    (A' B' : Matrix ((Fin (2 * K) × Fin L) × Fin r) ((Fin (2 * K) × Fin L) × Fin r) F)
    (hc : A' * B' = B' * A') :
    r * (K * L) ≤
      L * ((Matrix.blockDiagonal fun _ : Fin r => partialMapMatrix F (secondShift K L)) - A').rank +
        K * ((Matrix.blockDiagonal fun _ : Fin r => partialMapMatrix F (firstShift K L)) -
          B').rank := by
  have h := rank_pow_le_of_idempotent (p := L) (k := K)
    (A := Matrix.blockDiagonal fun _ : Fin r => partialMapMatrix F (secondShift K L))
    (B := Matrix.blockDiagonal fun _ : Fin r => partialMapMatrix F (firstShift K L))
    (by rw [blockDiagonal_const_pow, secondShift_pow_eq, blockDiagonal_const_mul,
      firstHalfProjection_mul_self])
    (by rw [blockDiagonal_const_pow, blockDiagonal_const_pow, secondShift_pow_eq,
      blockDiagonal_const_mul, firstHalfProjection_mul_firstShift_pow, blockDiagonal_const_zero])
    (by rw [blockDiagonal_const_pow, blockDiagonal_const_pow, secondShift_pow_eq,
      blockDiagonal_const_mul, firstShift_pow_mul_firstHalfProjection]) hc
  have h2 := B0044.card_le_rank_of_cols (κ := (Fin K × Fin L) × Fin r)
    ((Matrix.blockDiagonal fun _ : Fin r => partialMapMatrix F (firstShift K L)) ^ K)
    (fun t => ((⟨t.1.1.val, by omega⟩, t.1.2), t.2))
    (fun t => ((⟨t.1.1.val + K, by omega⟩, t.1.2), t.2)) (fun _ => 1)
    (fun x y h => by
      simp only [Prod.ext_iff, Fin.ext_iff] at h ⊢
      omega)
    (fun _ => one_ne_zero) fun t i => by
      rw [blockDiagonal_const_pow]
      simp only [Matrix.blockDiagonal_apply]
      rw [firstShift_pow_apply, ← ite_and]
      refine if_congr ?_ rfl rfl
      simp only [Prod.ext_iff, Fin.ext_iff]
      constructor <;> intro h <;> omega
  simp only [Fintype.card_prod, Fintype.card_fin] at h2
  nlinarith

theorem commutator_rank (hK : 1 ≤ K) (hL : 1 ≤ L) :
    (partialMapMatrix F (secondShift K L) * partialMapMatrix F (firstShift K L) -
      partialMapMatrix F (firstShift K L) * partialMapMatrix F (secondShift K L)).rank = 1 := by
  refine le_antisymm ?_ ?_
  · have := rank_le_card_of_cols
      (partialMapMatrix F (secondShift K L) * partialMapMatrix F (firstShift K L) -
        partialMapMatrix F (firstShift K L) * partialMapMatrix F (secondShift K L))
      (fun _ : Unit => ((⟨K - 1, by omega⟩, ⟨L - 1, by omega⟩) : Fin (2 * K) × Fin L)) fun j => ?_
    · simpa using this
    by_cases hj : j = (⟨K - 1, by omega⟩, ⟨L - 1, by omega⟩)
    · exact Or.inl ⟨(), fun i => by rw [hj]⟩
    · refine Or.inr fun i => ?_
      rw [secondShift_mul_firstShift_sub_apply K L F hK hL, ite_eq_right (fun h => hj h.2)]
  · have := B0044.card_le_rank_of_cols (κ := Unit)
      (partialMapMatrix F (secondShift K L) * partialMapMatrix F (firstShift K L) -
        partialMapMatrix F (firstShift K L) * partialMapMatrix F (secondShift K L))
      (fun _ => (⟨K - 1, by omega⟩, ⟨L - 1, by omega⟩)) (fun _ => (⟨K, by omega⟩, ⟨0, by omega⟩))
      (fun _ => -1) (fun _ _ _ => rfl) (fun _ => neg_ne_zero.mpr one_ne_zero) fun _ i => by
        rw [secondShift_mul_firstShift_sub_apply K L F hK hL]
        exact if_congr (and_iff_left rfl) rfl rfl
    simpa using this

theorem commutator_rank_blockDiagonal (hK : 1 ≤ K) (hL : 1 ≤ L) :
    ((Matrix.blockDiagonal fun _ : Fin r => partialMapMatrix F (secondShift K L)) *
        (Matrix.blockDiagonal fun _ : Fin r => partialMapMatrix F (firstShift K L)) -
      (Matrix.blockDiagonal fun _ : Fin r => partialMapMatrix F (firstShift K L)) *
        (Matrix.blockDiagonal fun _ : Fin r => partialMapMatrix F (secondShift K L))).rank =
      r := by
  rw [blockDiagonal_const_mul, blockDiagonal_const_mul, blockDiagonal_const_sub]
  refine le_antisymm ?_ ?_
  · have := rank_le_card_of_cols (Matrix.blockDiagonal fun _ : Fin r =>
      partialMapMatrix F (secondShift K L) * partialMapMatrix F (firstShift K L) -
        partialMapMatrix F (firstShift K L) * partialMapMatrix F (secondShift K L))
      (fun t : Fin r => (((⟨K - 1, by omega⟩, ⟨L - 1, by omega⟩) : Fin (2 * K) × Fin L), t))
      fun j => ?_
    · simpa using this
    rcases j with ⟨j₁, j₂⟩
    by_cases hj : j₁ = (⟨K - 1, by omega⟩, ⟨L - 1, by omega⟩)
    · subst hj
      exact Or.inl ⟨j₂, fun i => rfl⟩
    · refine Or.inr fun i => ?_
      have h0 : (partialMapMatrix F (secondShift K L) * partialMapMatrix F (firstShift K L) -
          partialMapMatrix F (firstShift K L) * partialMapMatrix F (secondShift K L)) i.1 j₁ =
            0 := by
        rw [secondShift_mul_firstShift_sub_apply K L F hK hL]
        exact ite_eq_right fun h => hj h.2
      simp only [Matrix.blockDiagonal_apply, h0, ite_self]
  · have := B0044.card_le_rank_of_cols (κ := Fin r) (Matrix.blockDiagonal fun _ : Fin r =>
      partialMapMatrix F (secondShift K L) * partialMapMatrix F (firstShift K L) -
        partialMapMatrix F (firstShift K L) * partialMapMatrix F (secondShift K L))
      (fun t => ((⟨K - 1, by omega⟩, ⟨L - 1, by omega⟩), t))
      (fun t => ((⟨K, by omega⟩, ⟨0, by omega⟩), t)) (fun _ => -1)
      (fun x y h => (Prod.ext_iff.mp h).2) (fun _ => neg_ne_zero.mpr one_ne_zero) fun t i => by
        rcases i with ⟨i₁, i₂⟩
        simp only [Matrix.blockDiagonal_apply]
        rw [secondShift_mul_firstShift_sub_apply K L F hK hL]
        by_cases h₁ : i₂ = t <;> by_cases h₂ : i₁ = (⟨K, by omega⟩, ⟨0, by omega⟩) <;>
          simp [h₁, h₂]
    simpa using this

end B0099
