module

public import B0142.Sharp.ProjectionCovariance
public import Mathlib.Analysis.InnerProductSpace.Orthogonal

@[expose] public section

namespace B0142

open Real
open scoped RealInnerProductSpace

theorem exists_gram_vectors {n : ℕ} (hn : 1 ≤ n) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    (hm1 : ∑ i, m i = 1) {c : ℝ} (hc : 0 ≤ c) :
    ∃ v : Fin n → EuclideanSpace ℝ (Fin (n - 1)), ∀ i j,
      ⟪v i, v j⟫ = c * ((if i = j then 1 / m i else 0) - 1) := by
  classical
  set u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun k ↦ √(m k) with hu
  have hu1 : ⟪u, u⟫ = 1 := by
    rw [inner_euclidean_eq, ← hm1]
    exact Finset.sum_congr rfl fun k _ ↦ Real.mul_self_sqrt (hm k).le
  have hu0 : u ≠ 0 := by
    intro h
    rw [h, inner_zero_left] at hu1
    exact zero_ne_one hu1
  set a : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦
    WithLp.toLp 2 fun k ↦ if k = i then 1 / √(m i) else 0 with ha
  have hs : ∀ i, √(m i) ≠ 0 := fun i ↦ (Real.sqrt_pos.2 (hm i)).ne'
  have hav : ∀ i (v : EuclideanSpace ℝ (Fin n)), ⟪a i, v⟫ = 1 / √(m i) * v i := fun i v ↦ by
    rw [inner_euclidean_eq]
    simp [ha, ite_mul]
  have hau : ∀ i, ⟪a i, u⟫ = 1 := fun i ↦ by
    rw [hav]
    simp only [hu, PiLp.toLp_apply]
    exact one_div_mul_cancel (hs i)
  have haa : ∀ i j, ⟪a i, a j⟫ = if i = j then 1 / m i else 0 := fun i j ↦ by
    rw [hav]
    simp only [ha, PiLp.toLp_apply]
    split_ifs with h
    · subst h
      rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (hm i).le]
    · rw [mul_zero]
  have hw : ∀ i, a i - u ∈ (ℝ ∙ u)ᗮ := fun i ↦ by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, real_inner_comm,
      hau, hu1, sub_self]
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = (n - 1) + 1) :=
    ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
  have hfin : Module.finrank ℝ (ℝ ∙ u)ᗮ = n - 1 :=
    Submodule.finrank_orthogonal_span_singleton hu0
  set b := (stdOrthonormalBasis ℝ (ℝ ∙ u)ᗮ).reindex (finCongr hfin) with hb
  refine ⟨fun i ↦ √c • b.repr ⟨a i - u, hw i⟩, fun i j ↦ ?_⟩
  rw [real_inner_smul_left, real_inner_smul_right, LinearIsometryEquiv.inner_map_map,
    Submodule.coe_inner]
  simp only
  rw [inner_sub_left, inner_sub_right, inner_sub_right, haa, hau, real_inner_comm (a j) u, hau,
    hu1, ← mul_assoc, Real.mul_self_sqrt hc]
  ring

end B0142
