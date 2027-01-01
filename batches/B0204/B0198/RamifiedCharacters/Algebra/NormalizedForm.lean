module

public import B0198.RamifiedCharacters.Defs
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Algebra.BigOperators.Pi

public section

namespace B0198.RamifiedCharacters

theorem normalized_form : Statements.NormalizedForm := by
  classical
  intro p _ n M β hβ T
  let e : Fin n → Fin n → ℚ_[p] := fun i t => if i = t then 1 else 0
  let q : Fin n → Fin n → ℚ_[p] := fun i j => β (M (e i)) (M (e j))
  have expand (s t : Fin n → ℚ_[p]) : β (M s) (M t) = ∑ i, ∑ j, s i * t j * q i j := by
    conv_lhs => rw [pi_eq_sum_univ s, pi_eq_sum_univ t]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [q, e]
    ring
  have he (i : Fin n) : e i ∈ {x : Fin n → ℚ_[p] | ∀ i, ‖x i‖ ≤ 1} := by
    intro t
    simp only [e]
    split_ifs <;> simp
  obtain ⟨i1, j1, h1⟩ : ∃ i j, q i j ≠ 0 := by
    by_contra! hall
    apply hβ
    refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
    rw [← M.apply_symm_apply x, ← M.apply_symm_apply y, expand]
    simp [hall]
  obtain ⟨⟨i0, j0⟩, -, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun ij : Fin n × Fin n => ‖q ij.1 ij.2‖) ⟨(i1, j1), Finset.mem_univ _⟩
  have q0 : q i0 j0 ≠ 0 := by
    intro h0
    have := hmax (i1, j1) (Finset.mem_univ _)
    simp only [h0, norm_zero] at this
    exact h1 (norm_le_zero_iff.mp this)
  have qpos : 0 < ‖q i0 j0‖ := norm_pos_iff.mpr q0
  refine ⟨(q i0 j0)⁻¹, inv_ne_zero q0, ?_, M (e i0), ⟨e i0, he i0, rfl⟩, M (e j0),
    ⟨e j0, he j0, rfl⟩, inv_mul_cancel₀ q0⟩
  rintro x ⟨s, hs, rfl⟩ y ⟨t, ht, rfl⟩
  rw [expand, norm_mul, norm_inv, inv_mul_le_iff₀ qpos, mul_one]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg qpos.le fun i _ => ?_
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg qpos.le fun j _ => ?_
  rw [norm_mul, norm_mul]
  calc ‖s i‖ * ‖t j‖ * ‖q i j‖ ≤ 1 * 1 * ‖q i0 j0‖ := by
        gcongr
        exacts [hs i, ht j, hmax (i, j) (Finset.mem_univ _)]
    _ = ‖q i0 j0‖ := by ring

end B0198.RamifiedCharacters
