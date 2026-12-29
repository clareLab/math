module

public import B0178.Flock.AlgebraicFlock
public import Mathlib.LinearAlgebra.Dimension.RankNullity

@[expose] public section

noncomputable section

namespace B0178

open Module

variable {K α : Type} [Field K]

open scoped Classical in
def coordinateProjection (K : Type) [Field K] (J : Set α) : (α → K) →ₗ[K] (α → K) :=
  LinearMap.pi fun j => if j ∈ J then LinearMap.proj j else 0

open scoped Classical in
theorem coordinateProjection_apply (J : Set α) (w : α → K) (j : α) :
    coordinateProjection K J w j = if j ∈ J then w j else 0 := by
  simp only [coordinateProjection, LinearMap.pi_apply]
  split_ifs <;> simp

theorem coordinateProjection_comp_zeroAt [DecidableEq α] {J : Set α} {i : α} (hi : i ∉ J) :
    (coordinateProjection K J).comp (zeroAt K i) = coordinateProjection K J := by
  refine LinearMap.ext fun w => funext fun j => ?_
  rw [LinearMap.comp_apply, coordinateProjection_apply, coordinateProjection_apply,
    zeroAt_apply]
  by_cases hj : j ∈ J
  · have hji : j ≠ i := fun h => hi (h ▸ hj)
    simp [hj, hji]
  · simp [hj]

theorem finrank_map_add_finrank_inf_ker [Finite α] (f : (α → K) →ₗ[K] K)
    (p : Submodule K (α → K)) :
    finrank K (p.map f) + finrank K (p ⊓ LinearMap.ker f : Submodule K (α → K)) =
      finrank K p := by
  have h := f.rank_map_add_rank_inf_ker p
  rw [← finrank_eq_rank, ← finrank_eq_rank, ← finrank_eq_rank] at h
  exact_mod_cast h

theorem finrank_map_coordinateProjection_insert [Finite α] [DecidableEq α]
    {W W' : Submodule K (α → K)} {i : α} {J : Set α} (hi : i ∉ J)
    (h : W ⊓ LinearMap.ker (LinearMap.proj i) = W'.map (zeroAt K i)) :
    finrank K (W.map (coordinateProjection K (insert i J))) =
      finrank K (W.map (LinearMap.proj i)) + finrank K (W'.map (coordinateProjection K J)) := by
  have hagree : ∀ w : α → K, w i = 0 →
      coordinateProjection K (insert i J) w = coordinateProjection K J w := by
    intro w hw
    funext j
    rw [coordinateProjection_apply, coordinateProjection_apply]
    by_cases hj : j = i
    · subst hj
      simp [hw, hi]
    · by_cases hjJ : j ∈ J <;> simp [hjJ, hj]
  have h1 : (W.map (coordinateProjection K (insert i J))).map (LinearMap.proj i) =
      W.map (LinearMap.proj i) := by
    rw [← Submodule.map_comp]
    congr 1
    refine LinearMap.ext fun w => ?_
    rw [LinearMap.comp_apply, LinearMap.proj_apply, coordinateProjection_apply]
    simp
  have h2 : W.map (coordinateProjection K (insert i J)) ⊓ LinearMap.ker (LinearMap.proj i) =
      (W ⊓ LinearMap.ker (LinearMap.proj i)).map (coordinateProjection K J) := by
    ext v
    simp only [Submodule.mem_inf, Submodule.mem_map, LinearMap.mem_ker, LinearMap.proj_apply]
    constructor
    · rintro ⟨⟨w, hw, rfl⟩, hv⟩
      have hwi : w i = 0 := by
        rw [coordinateProjection_apply] at hv
        simpa using hv
      exact ⟨w, ⟨hw, hwi⟩, (hagree w hwi).symm⟩
    · rintro ⟨w, ⟨hw, hwi⟩, rfl⟩
      refine ⟨⟨w, hw, hagree w hwi⟩, ?_⟩
      rw [coordinateProjection_apply]
      simp [hi]
  have h3 : (W ⊓ LinearMap.ker (LinearMap.proj i)).map (coordinateProjection K J) =
      W'.map (coordinateProjection K J) := by
    rw [h, ← Submodule.map_comp, coordinateProjection_comp_zeroAt hi]
  have key := finrank_map_add_finrank_inf_ker (LinearMap.proj i)
    (W.map (coordinateProjection K (insert i J)))
  rw [h1, h2, h3] at key
  omega

end B0178
