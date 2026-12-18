module

public import B0017.RankScore
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0017
open B0017.Statements
open Finset
noncomputable section

theorem setScore_sup {L R : Type*} [SemilatticeSup L] [OrderBot L] [AddCommGroup R]
    (h : L → R) (v : Fin 8 → L) :
    setScore (fun s => h (s.sup v)) =
      score h (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) := by
  simp only [setScore, score, sup_union, sup_singleton]

def functional : SetFunction →ₗ[ℝ] ℝ where
  toFun := setScore
  map_add' x y := by simp only [setScore, score, Pi.add_apply]; ring
  map_smul' t x := by
    simp only [setScore, score, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem rank_function_nonpos {r : SetFunction} (h : IsRankFunction r) : setScore r ≤ 0 := by
  obtain ⟨K, V, ring, add, m, fd, v, rfl⟩ := h
  rw [setScore_sup]
  apply rank_score_nonpos

theorem mixed_nonpos : closedCone IsRankFunction ⊆ {r | setScore r ≤ 0} := by
  apply closure_minimal
  · rintro _ ⟨n, a, h, valid, rfl⟩
    change functional (∑ i, a i • h i) ≤ 0
    rw [map_sum]
    refine sum_nonpos fun i _ => ?_
    rw [map_smul, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (valid i).1 (rank_function_nonpos (valid i).2)
  · exact isClosed_le functional.continuous_of_finiteDimensional continuous_const

theorem setScore_cast (r : Subsets → ℤ) :
    setScore (fun s => (r s : ℝ)) = ↑(setScore r : ℤ) := by
  simp only [setScore, score, Int.cast_add, Int.cast_sub]

end
end B0017
