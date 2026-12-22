module

public import B0037.InfiniteField

@[expose] public section

namespace B0037

open Module Statements

noncomputable section

universe u v w

theorem eps_close_finite_fields : Statements.EpsCloseFiniteFields.{u, v, w} := by
  refine ⟨?_, ?_⟩
  · intro K R _ _ _ _ _ H hH
    exact ⟨fun M hM => normRank_isSylvester M hM, fun ε hε => epsClose_of_normRank_close hH ε hε,
      fun d hd ε hε => epsClose_of_dist_lt hH d hd ε hε⟩
  · intro K _ _
    exact ⟨hyperfinite_dim2, exists_not_epsClose_normRank_eq,
      fun _ d hd δ hδ => exists_not_epsClose_dist_lt d hd δ hδ⟩

theorem common_map_kernel : Statements.CommonMapKernel.{u, v, w} := by
  intro K R _ _ _ _ _ t A m Y
  let e : (∀ p : Σ c, Fin (m c), (A p.1).carrier) ≃ₗ[R] (∀ c, Fin (m c) → (A c).carrier) :=
    LinearEquiv.piCurry R (fun c (_ : Fin (m c)) => (A c).carrier)
  have hker : ∀ {X Z : Type _} [AddCommGroup X] [Module R X] [Module K X] [IsScalarTower K R X]
      [AddCommGroup Z] [Module R Z] [Module K Z] [IsScalarTower K R Z] (f : X ≃ₗ[R] Z)
      (F : Z →ₗ[R] Y.carrier),
      finrank K ↥(LinearMap.ker (F ∘ₗ (f : X →ₗ[R] Z))) = finrank K ↥(LinearMap.ker F) := by
    intro X Z _ _ _ _ _ _ _ _ f F
    rw [LinearMap.ker_comp, Submodule.comap_equiv_eq_map_symm]
    exact ((f.symm.submoduleMap (LinearMap.ker F)).restrictScalars K).finrank_eq.symm
  refine ⟨fun F U => ?_, fun β h => ?_⟩
  · have h1 := sigmaU_le_finrank_ker_add A (Sigma.fst : (Σ c, Fin (m c)) → Fin t) Y
      (F ∘ₗ (e : _ →ₗ[R] _)) U
    rw [sigmaU_sigma, hker] at h1
    exact h1
  · obtain ⟨θ, hθ⟩ := exists_small_kernel A (Sigma.fst : (Σ c, Fin (m c)) → Fin t) Y β
      (fun U => by rw [sigmaU_sigma]; exact h U)
    refine ⟨sumHom A Sigma.fst Y θ ∘ₗ (e.symm : _ →ₗ[R] _), ?_⟩
    rw [hker, ← Nat.card_eq_fintype_card]
    exact hθ

end

end B0037
