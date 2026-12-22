module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Pi

@[expose] public section

namespace B0051

theorem solvable_or_separated {F X ι : Type} [Field F] [AddCommGroup X] [Module F X]
    (U : ι → Submodule F X) (L : (ι → X) →ₗ[F] (ι → X)) (t : ι → X) :
    (∃ β, ∀ i, t i - L β i ∈ U i) ∨
      ∃ f : Module.Dual F (ι → X), f t ≠ 0 ∧ (∀ β, f (L β) = 0) ∧
        ∀ y : ι → X, (∀ i, y i ∈ U i) → f y = 0 := by
  let S := LinearMap.range L ⊔ Submodule.pi Set.univ U
  by_cases ht : t ∈ S
  · obtain ⟨y, hy, z, hz, eq⟩ := Submodule.mem_sup.mp ht
    obtain ⟨β, rfl⟩ := LinearMap.mem_range.mp hy
    refine Or.inl ⟨β, fun i => ?_⟩
    rw [← eq, Pi.add_apply, add_sub_cancel_left]
    exact (Submodule.mem_pi.mp hz) i (Set.mem_univ i)
  obtain ⟨f, hf, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem ht inferInstance
  have vanish (y : ι → X) (hy : y ∈ S) : f y = 0 := by
    have mem : f y ∈ S.map f := Submodule.mem_map_of_mem hy
    rw [hmap] at mem
    exact (Submodule.mem_bot F).mp mem
  refine Or.inr ⟨f, hf, fun β => vanish _ ?_, fun y hy => vanish y ?_⟩
  · exact Submodule.mem_sup_left (LinearMap.mem_range_self L β)
  · exact Submodule.mem_sup_right (Submodule.mem_pi.mpr fun i _ => hy i)

end B0051
