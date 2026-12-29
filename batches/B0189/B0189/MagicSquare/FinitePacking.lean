module

public import B0189.MagicSquare.PackingBound
public import B0189.ApproximateRank.Ultraproduct
public import Mathlib.Analysis.CStarAlgebra.Matrix

@[expose] public section

noncomputable section

namespace B0189.MagicSquare

open Matrix Statements
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {m r : ℕ}

def matrixState (hm : 0 < m) : TracialState (Matrix (Fin m) (Fin m) ℂ) where
  toLinearMap := (((m : ℝ)⁻¹ : ℝ) : ℂ) • traceLinearMap (Fin m) ℂ ℂ
  map_one := by
    have h : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    simp [h]
  nonneg X := normalizedTrace_conjTranspose_mul_self_nonneg X
  map_mul_comm X Y := by simp [trace_mul_comm X Y]

theorem finite_bound (P : Fin graph.n → Matrix (Fin m) (Fin m) ℂ) (hr : 0 < r)
    (hp : ∀ i, IsStarProjection (P i) ∧ (P i).rank = r)
    (ho : ∀ i j, ¬ graph.rel i j →
      ‖toEuclideanCLM (𝕜 := ℂ) (P i * P j)‖ ≤ 4 * (1 / 8500000) ^ 2) :
    14172 / (59 + 1 / 1000000) ≤ (m : ℝ) / r := by
  let v : Fin graph.n := ⟨0, by rw [graph_order]; decide⟩
  have hm : 0 < m := by
    have h := rank_le_card_width (P v)
    rw [Fintype.card_fin, (hp v).2] at h
    exact hr.trans_le h
  let τ := matrixState hm
  have ht (i) : τ.toLinearMap (P i) = (((r : ℝ) / m : ℝ) : ℂ) := by
    change (((m : ℝ)⁻¹ : ℝ) : ℂ) * (P i).trace = _
    rw [trace_eq_rank (hp i).1.isIdempotentElem, (hp i).2]
    simp [div_eq_mul_inv, mul_comm]
  have hu (i j) (h : ¬ graph.rel i j) : ‖P i * P j‖ ≤ 1 / 18000000000000 := by
    rw [l2_opNorm_def]
    exact (ho i j h).trans (by norm_num)
  have he := (packingOf (τ := τ) P (fun i => ⟨(hp i).1, ht i⟩)
    (by norm_num) hu).bound_of_small le_rfl
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)] at he
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  linarith

end B0189.MagicSquare

end
