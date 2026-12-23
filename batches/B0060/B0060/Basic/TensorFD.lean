module

public import B0060.Basic.CopiesAlg

@[expose] public section

namespace B0060

open scoped TensorProduct ComplexOrder
open UniformSpace

universe u v

theorem finiteDimensional_completion {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] : FiniteDimensional ℂ (Completion E) := by
  have hcl : IsClosed (Set.range ((↑) : E → Completion E)) := by
    have h : Set.range ((↑) : E → Completion E) =
        (LinearMap.range (Completion.toComplL : E →L[ℂ] Completion E).toLinearMap :
          Set (Completion E)) := by
      ext y
      simp
    rw [h]
    exact Submodule.isClosed_of_finiteDimensional _
  have hsurj : Function.Surjective (Completion.toComplL : E →L[ℂ] Completion E) := by
    intro y
    have hy : y ∈ closure (Set.range ((↑) : E → Completion E)) := by
      rw [Completion.denseRange_coe.closure_range]
      exact Set.mem_univ y
    rw [hcl.closure_eq] at hy
    obtain ⟨x, rfl⟩ := hy
    exact ⟨x, rfl⟩
  exact Module.Finite.of_surjective (Completion.toComplL : E →L[ℂ] Completion E).toLinearMap hsurj

variable {ℬ : Type u} {𝒟 : Type v} [CStarAlgebra ℬ] [CStarAlgebra 𝒟] [PartialOrder ℬ]
  [StarOrderedRing ℬ] [PartialOrder 𝒟] [StarOrderedRing 𝒟]

theorem finiteDimensional_gns (f : ℬ →ₚ[ℂ] ℂ) [FiniteDimensional ℂ ℬ] :
    FiniteDimensional ℂ f.GNS := by
  have : FiniteDimensional ℂ f.PreGNS := LinearEquiv.finiteDimensional f.toPreGNS
  exact finiteDimensional_completion

theorem finiteDimensional_tensH (f : ℬ →ₚ[ℂ] ℂ) (g : 𝒟 →ₚ[ℂ] ℂ) [FiniteDimensional ℂ ℬ]
    [FiniteDimensional ℂ 𝒟] : FiniteDimensional ℂ (TensH f g) := by
  have := finiteDimensional_gns f
  have := finiteDimensional_gns g
  exact finiteDimensional_completion (E := f.GNS ⊗[ℂ] g.GNS)

theorem copiesAlg_finiteDimensional (f : ℬ →ₚ[ℂ] ℂ) (g : 𝒟 →ₚ[ℂ] ℂ) [FiniteDimensional ℂ ℬ]
    [FiniteDimensional ℂ 𝒟] : FiniteDimensional ℂ (copiesAlg f g) := by
  have := finiteDimensional_tensH f g
  let i : copiesAlg f g →ₗ[ℂ] (TensH f g →L[ℂ] TensH f g) :=
    { toFun := Subtype.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact FiniteDimensional.of_injective i Subtype.val_injective

end B0060
