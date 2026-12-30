module

public import B0187.Groups.Diagonal
public import B0187.Rank.Kronecker

@[expose] public section

namespace B0187

noncomputable section

open Matrix Statements Filter Topology

variable {k : Type*} [Field k] {m : ℕ}

theorem rank_neg {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι k) :
    (-A).rank = A.rank := by exact_mod_cast rank_neg_real A

theorem exists_unit_rank_sub_le (X Y : Matrix (Fin m) (Fin m) k) :
    ∃ U : GL (Fin m) k, (X - U.val).rank ≤ (X * Y - 1).rank := by
  obtain ⟨V, W, e, ⟨v, rfl⟩, ⟨w, rfl⟩, he⟩ := Matrix.exists_rank_normal_form X
  refine ⟨v⁻¹ * w⁻¹, ?_⟩
  have hr : (X - (v⁻¹ * w⁻¹).val).rank ≤
      (v.val * (X - (v⁻¹ * w⁻¹).val) * w.val).rank := by
    have hh := rank_mul_le_right (v⁻¹).val (v.val * (X - (v⁻¹ * w⁻¹).val))
    rw [← mul_assoc, Units.inv_mul, one_mul] at hh
    refine hh.trans ?_
    have ht := rank_mul_le_left (v.val * (X - (v⁻¹ * w⁻¹).val) * w.val) (w⁻¹).val
    rwa [mul_assoc, Units.mul_inv, mul_one] at ht
  rw [mul_sub, sub_mul, he, Units.val_mul, ← mul_assoc, Units.mul_inv, one_mul, Units.inv_mul]
    at hr
  let L : Matrix (Fin X.rank) (Fin X.rank) k := 1
  let Z : Matrix (Fin (Fintype.card (Fin m) - X.rank)) (Fin (Fintype.card (Fin m) - X.rank)) k :=
    -1
  have hd : (fromBlocks L 0 0 (0 : Matrix (Fin (Fintype.card (Fin m) - X.rank))
      (Fin (Fintype.card (Fin m) - X.rank)) k)).submatrix e e - 1 =
        (fromBlocks 0 0 0 Z).submatrix e e := by
    rw [← Matrix.submatrix_one_equiv e, ← Matrix.fromBlocks_one]
    ext i j
    simp only [Matrix.sub_apply, Matrix.submatrix_apply]
    cases e i <;> cases e j <;> simp [L, Z]
  rw [hd, Matrix.rank_submatrix, rank_fromBlocks_zero, rank_zero, zero_add] at hr
  have hz : Z.rank = Fintype.card (Fin m) - X.rank := by
    rw [show Z = -1 from rfl, rank_neg, rank_one, Fintype.card_fin]
  rw [hz] at hr
  have hh := rank_add_le (X * Y) (-(X * Y - 1))
  rw [show X * Y + -(X * Y - 1) = 1 by abel, rank_one, rank_neg] at hh
  have := rank_mul_le_left X Y
  rw [Units.val_mul]
  omega

variable {n : ℕ → ℕ} {ω : Ultrafilter ℕ}

theorem exists_unit_lift (x : (RankUltraproduct k n ω)ˣ) :
    ∃ u : (i : ℕ) → GL (Fin (n i)) k, projectedUnit ω u = x := by
  let X := representative x.val
  let Y := representative (x⁻¹).val
  have h : IsNegligible ω (X * Y - 1) := by
    rw [← projection_eq_zero_iff]
    simp [X, Y]
  choose u hu using fun i => exists_unit_rank_sub_le (X i) (Y i)
  let U : MatrixSequence k n := fun i => (u i).val
  have he : IsNegligible ω (X - U) :=
    squeeze_zero (expandedRank_nonneg _) (fun i =>
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (hu i)) (Nat.cast_nonneg _)) h
  rw [← projection_eq_zero_iff, map_sub, sub_eq_zero] at he
  exact ⟨u, Units.ext (he.symm.trans (projection_representative x.val))⟩

end

end B0187
