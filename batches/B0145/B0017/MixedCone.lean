module

public import B0017.RankInequality
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0017
open B0017.Statements
open Finset
noncomputable section

theorem setIneqT_sup {L R : Type*} [SemilatticeSup L] [OrderBot L] [AddCommGroup R]
    (h : L → R) (v : Fin 8 → L) :
    setIneqT (fun s => h (s.sup v)) =
      ineqT h (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) := by
  simp only [setIneqT, ineqT, sup_union, sup_singleton]

def functional : SetFunction →ₗ[ℝ] ℝ where
  toFun := setIneqT
  map_add' x y := by simp only [setIneqT, ineqT, Pi.add_apply]; ring
  map_smul' t x := by
    simp only [setIneqT, ineqT, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem rank_function_nonpos {r : SetFunction} (h : IsRankFunction r) : setIneqT r ≤ 0 := by
  obtain ⟨K, V, ring, add, m, fd, v, rfl⟩ := h
  rw [setIneqT_sup]
  apply rank_ineqT_nonpos

theorem closedCone_subset {P : SetFunction → Prop} (f : SetFunction →ₗ[ℝ] ℝ)
    (h : ∀ r, P r → f r ≤ 0) : closedCone P ⊆ {r | f r ≤ 0} := by
  apply closure_minimal
  · rintro _ ⟨n, a, g, valid, rfl⟩
    change f (∑ i, a i • g i) ≤ 0
    rw [map_sum]
    refine sum_nonpos fun i _ => ?_
    rw [map_smul, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (valid i).1 (h _ (valid i).2)
  · exact isClosed_le f.continuous_of_finiteDimensional continuous_const

theorem mixed_nonpos : closedCone IsRankFunction ⊆ {r | setIneqT r ≤ 0} :=
  closedCone_subset functional fun _ => rank_function_nonpos

theorem setIneqT_cast (r : Subsets → ℤ) :
    setIneqT (fun s => (r s : ℝ)) = ↑(setIneqT r : ℤ) := by
  simp only [setIneqT, ineqT, Int.cast_add, Int.cast_sub]

end
end B0017
