module

public import B0198.RamifiedCharacters.Defs
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Algebra.BigOperators.Pi

public section

namespace B0198.RamifiedCharacters

theorem lattice_comparison : Statements.LatticeComparison := by
  classical
  intro p _ n M M'
  let N : (Fin n → ℚ_[p]) →ₗ[ℚ_[p]] (Fin n → ℚ_[p]) := M.symm.toLinearMap ∘ₗ M'.toLinearMap
  have expand (s : Fin n → ℚ_[p]) (i : Fin n) :
      N s i = ∑ j, s j * N (fun t => if j = t then 1 else 0) i := by
    conv_lhs => rw [pi_eq_sum_univ s]
    rw [map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul]
  let R : ℝ := ∑ i, ∑ j, ‖N (fun t => if j = t then 1 else 0) i‖
  have hR0 : 0 ≤ R := by positivity
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨a, ha⟩ := pow_unbounded_of_one_lt R hp
  refine ⟨a, ?_⟩
  rintro x ⟨s, hs, rfl⟩
  refine ⟨(p : ℚ_[p]) ^ a • N s, fun i => ?_, ?_⟩
  · have bound : ‖N s i‖ ≤ R := by
      rw [expand]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hR0 fun j _ => ?_
      rw [norm_mul]
      calc ‖s j‖ * ‖N (fun t => if j = t then 1 else 0) i‖
          ≤ 1 * ‖N (fun t => if j = t then 1 else 0) i‖ := by
            gcongr
            exact hs j
        _ = ‖N (fun t => if j = t then 1 else 0) i‖ := one_mul _
        _ ≤ ∑ j, ‖N (fun t => if j = t then 1 else 0) i‖ :=
            Finset.single_le_sum (f := fun j => ‖N (fun t => if j = t then 1 else 0) i‖)
              (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
        _ ≤ R := Finset.single_le_sum
            (f := fun i => ∑ j, ‖N (fun t => if j = t then 1 else 0) i‖)
            (fun _ _ => by positivity) (Finset.mem_univ i)
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_pow, Padic.norm_p, inv_pow]
    calc ((p : ℝ) ^ a)⁻¹ * ‖N s i‖ ≤ ((p : ℝ) ^ a)⁻¹ * R := by gcongr
      _ ≤ 1 := by
        rw [inv_mul_le_iff₀ (by positivity), mul_one]
        exact ha.le
  · rw [map_smul]
    change (p : ℚ_[p]) ^ a • M (M.symm (M' s)) = _
    rw [LinearEquiv.apply_symm_apply]

end B0198.RamifiedCharacters
