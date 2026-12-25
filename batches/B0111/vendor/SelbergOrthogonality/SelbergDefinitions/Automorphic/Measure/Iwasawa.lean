module

public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Pi.Interval
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Matrix.Swap
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Group.ModularCharacter
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.Topology.MetricSpace.ProperSpace
public import SelbergDefinitions.Automorphic.Measure.GLReal
public import SelbergDefinitions.Automorphic.Reduce.Strong

@[expose] public section

noncomputable section
open MeasureTheory Measure Topology ENNReal Matrix Set

namespace Selberg.Automorphic.Measure
open Selberg.Automorphic.Reduce

variable {n : ℕ}

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

def Bsub (n : ℕ) : Subgroup (GL (Fin n) ℝ) := by
  have upper_mul_diag {M N : Mat n} (hM : M.IsUpperTriangular) (hN : N.IsUpperTriangular)
      (i : Fin n) : (M * N) i i = M i i * N i i := by
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · intro k _ hk
      rcases lt_or_gt_of_ne hk with h | h
      · rw [hM h, zero_mul]
      · rw [hN h, mul_zero]
    · simp
  exact {
    carrier := {g | (g : Mat n).IsUpperTriangular ∧ ∀ i, 0 < (g : Mat n) i i}
    mul_mem' {g h} hg hh := by
      refine ⟨?_, fun i => ?_⟩
      · rw [Units.val_mul]
        exact hg.1.mul hh.1
      · rw [Units.val_mul, upper_mul_diag hg.1 hh.1]
        exact mul_pos (hg.2 i) (hh.2 i)
    one_mem' := ⟨by rw [Units.val_one]; exact blockTriangular_one, fun i => by simp⟩
    inv_mem' {g} hg := by
      have hu : ((g⁻¹ : GL (Fin n) ℝ) : Mat n).IsUpperTriangular := by
        let _ := Units.invertible g
        rw [Matrix.coe_units_inv]
        exact blockTriangular_inv_of_blockTriangular hg.1
      refine ⟨hu, fun i => ?_⟩
      have h1 := upper_mul_diag hg.1 hu i
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_apply_eq] at h1
      exact (pos_iff_pos_of_mul_pos (h1 ▸ one_pos)).mp (hg.2 i) }

def Ksub (n : ℕ) : Subgroup (GL (Fin n) ℝ) where
  carrier := {k | (k : Mat n)ᵀ * k = 1}
  mul_mem' {a b} ha hb := by
    simp only [mem_ofPred_eq, Units.val_mul, transpose_mul] at *
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (a : Mat n)ᵀ, ha, Matrix.one_mul, hb]
  one_mem' := by simp
  inv_mem' {k} hk := by
    simp only [mem_ofPred_eq] at *
    rw [Matrix.coe_units_inv, Matrix.inv_eq_left_inv hk, transpose_transpose]
    exact mul_eq_one_comm.mp hk

def orthE (n : ℕ) : Set (E n) := {X | (Matrix.of X)ᵀ * Matrix.of X = 1}

instance compactSpace_Ksub : CompactSpace (Ksub n) := by
  apply isCompact_iff_compactSpace.mp
  have isCompact_orthE : IsCompact (orthE n) := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · exact isClosed_eq ((continuous_id.matrix_transpose).matrix_mul continuous_id) continuous_const
    · refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨1, fun X hX => ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
      refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => ?_
      have h := congrFun (congrFun (show (Matrix.of X)ᵀ * Matrix.of X = 1 from hX) j) j
      rw [Matrix.mul_apply, one_apply_eq] at h
      have hle : X i j * X i j ≤ 1 := by
        rw [← h]
        exact Finset.single_le_sum (f := fun k => (Matrix.of X)ᵀ j k * Matrix.of X k j)
          (fun k _ => mul_self_nonneg (X k j)) (Finset.mem_univ i)
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> nlinarith
  have isOpenEmbedding_val_GL (n : ℕ) :
      IsOpenEmbedding (Units.val : GL (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) := by
    let _ : NormedRing (Matrix (Fin n) (Fin n) ℝ) := Matrix.linftyOpNormedRing
    let _ : NormedAlgebra ℝ (Matrix (Fin n) (Fin n) ℝ) := Matrix.linftyOpNormedAlgebra
    exact Units.isOpenEmbedding_val
  have isOpenEmbedding_ev : IsOpenEmbedding (ev (n := n)) := isOpenEmbedding_val_GL n
  have hs : orthE n ⊆ range (ev (n := n)) := fun X hX =>
    ⟨⟨Matrix.of X, (Matrix.of X)ᵀ, mul_eq_one_comm.mp hX, hX⟩, rfl⟩
  have e : (Ksub n : Set (GL (Fin n) ℝ)) = ev ⁻¹' orthE n := rfl
  rw [e, isOpenEmbedding_ev.isInducing.isCompact_preimage_iff hs]
  exact isCompact_orthE

def haarK (n : ℕ) : Measure (Ksub n) := haarMeasure ⊤

end Selberg.Automorphic.Measure
