module

public import B0187.Groups.UnitMetric
public import Mathlib.LinearAlgebra.Matrix.Reindex

@[expose] public section

namespace B0187

noncomputable section

open Statements Filter Topology Matrix

variable {k : Type*} [Field k] {n : ℕ → ℕ} {ω : Ultrafilter ℕ} {a : ℕ}

def flattenMatrix (X : ExpandedSequence k n a a) : MatrixSequence k (fun i => a * n i) :=
  fun i => (X i).submatrix finProdFinEquiv.symm finProdFinEquiv.symm

theorem flattenMatrix_mul (X Y : ExpandedSequence k n a a) :
    flattenMatrix (X * Y) = flattenMatrix X * flattenMatrix Y := by
  funext i
  simp only [flattenMatrix, Pi.mul_apply, Matrix.submatrix_mul_equiv]

theorem flattenMatrix_one :
    flattenMatrix (1 : ExpandedSequence k n a a) = 1 :=
  funext fun _ => Matrix.submatrix_one_equiv _

theorem blockProjection_sub (X Y : ExpandedSequence k n a a) :
    blockProjection ω (X - Y) = blockProjection ω X - blockProjection ω Y := by
  ext s t
  exact map_sub (projection k n ω)
    (fun i => Matrix.of fun x y => X i (s, x) (t, y))
    (fun i => Matrix.of fun x y => Y i (s, x) (t, y))

theorem blockProjection_one : blockProjection ω (1 : ExpandedSequence k n a a) = 1 := by
  ext s t
  have he : (fun i => Matrix.of fun (x y : Fin (n i)) =>
      (1 : ExpandedSequence k n a a) i (s, x) (t, y)) =
      (if s = t then 1 else 0 : MatrixSequence k n) := by
    funext i
    ext x y
    by_cases h : s = t <;> simp [Matrix.one_apply, h]
  simp only [blockProjection, Matrix.of_apply, he, Matrix.one_apply, apply_ite, map_one, map_zero]
  split_ifs <;> rfl

theorem expandedRank_flattenMatrix (X : ExpandedSequence k n a a) (i : ℕ) :
    expandedRank (flattenMatrix X) i = ((X i).rank : ℝ) / n i / a := by
  rw [expandedRank, flattenMatrix, rank_submatrix, Nat.cast_mul, mul_comm, div_div]

theorem negligible_flattenMatrix_iff [NeZero a] (X : ExpandedSequence k n a a) :
    IsNegligible ω (flattenMatrix X) ↔ blockProjection ω X = 0 := by
  let M := fun (s t : Fin a) (i : ℕ) => Matrix.of fun (x y : Fin (n i)) =>
    X i (s, x) (t, y)
  constructor
  · intro h
    have ht := (show Tendsto (expandedRank (flattenMatrix X)) ω (𝓝 0) from h).mul_const (a : ℝ)
    rw [zero_mul] at ht
    ext s t
    change projection k n ω (M s t) = 0
    rw [projection_eq_zero_iff]
    refine squeeze_zero (expandedRank_nonneg _) (fun i => ?_) ht
    rw [expandedRank_flattenMatrix,
      div_mul_cancel₀ _ (by exact_mod_cast NeZero.ne a)]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    exact_mod_cast Matrix.rank_submatrix_le (X i) (Prod.mk s) (Prod.mk t)
  · intro h
    have hm (s t : Fin a) : IsNegligible ω (M s t) :=
      (projection_eq_zero_iff _).mp (congrArg (fun Z => Z s t) h)
    have ht := (tendsto_rank_blockMatrix M hm).div_const (a : ℝ)
    rw [zero_div] at ht
    exact ht.congr (fun i => (expandedRank_flattenMatrix X i).symm)

theorem projection_flattenMatrix_eq [NeZero a] {X Y : ExpandedSequence k n a a} :
    projection k _ ω (flattenMatrix X) = projection k _ ω (flattenMatrix Y) ↔
      blockProjection ω X = blockProjection ω Y := by
  rw [← sub_eq_zero, ← map_sub, projection_eq_zero_iff, ← sub_eq_zero (a := blockProjection ω X),
    ← blockProjection_sub, ← negligible_flattenMatrix_iff]
  rfl

end

end B0187
