module

public import Mathlib.LinearAlgebra.Prod
public import B0134.Linear.Rank

@[expose] public section

namespace B0134

open Module B0038

universe u

noncomputable section

variable {K : Type u} [Field K] {U W Y : Type*} [AddCommGroup U] [Module K U] [AddCommGroup W]
  [Module K W] [AddCommGroup Y] [Module K Y]

theorem finrank_map_add_finrank_inf_ker [FiniteDimensional K U] (f : U →ₗ[K] W)
    (S : Submodule K U) :
    finrank K ↥(S.map f) + finrank K ↥(S ⊓ LinearMap.ker f) = finrank K S := by
  have h₁ := LinearMap.finrank_range_add_finrank_ker (f ∘ₗ S.subtype)
  rw [LinearMap.range_comp, Submodule.range_subtype, LinearMap.ker_comp] at h₁
  rw [← h₁, ← Submodule.finrank_map_subtype_eq S (Submodule.comap S.subtype (LinearMap.ker f)),
    Submodule.map_comap_subtype]

theorem finrank_le_finrank_inf_ker_add [FiniteDimensional K U] [FiniteDimensional K W]
    (f : U →ₗ[K] W) (S : Submodule K U) (N : Submodule K W) (h : S.map f ≤ N) :
    finrank K S ≤ finrank K ↥(S ⊓ LinearMap.ker f) + finrank K N := by
  have h₁ := finrank_map_add_finrank_inf_ker f S
  have h₂ := Submodule.finrank_mono h
  omega

theorem finrank_comap_eq_add [FiniteDimensional K U] (f : U →ₗ[K] W)
    (hf : Function.Surjective f) (S : Submodule K W) :
    finrank K ↥(S.comap f) = finrank K S + finrank K (LinearMap.ker f) := by
  have h := finrank_map_add_finrank_inf_ker f (S.comap f)
  rw [Submodule.map_comap_eq_of_surjective hf, inf_eq_right.2 (LinearMap.ker_le_comap f)] at h
  exact h.symm

theorem finrank_map_add_finrank_of_le [FiniteDimensional K U] (S N : Submodule K U)
    (h : N ≤ S) : finrank K ↥(S.map N.mkQ) + finrank K N = finrank K S := by
  have h₁ := finrank_map_add_finrank_inf_ker N.mkQ S
  rwa [Submodule.ker_mkQ, inf_eq_right.2 h] at h₁

theorem finrank_prod_eq [FiniteDimensional K U] [FiniteDimensional K W] (S : Submodule K U)
    (T : Submodule K W) :
    finrank K ↥(S.prod T) = finrank K S + finrank K T := by
  rw [← Module.finrank_prod]
  exact LinearEquiv.finrank_eq
    { toFun := fun x => (⟨x.1.1, (Submodule.mem_prod.1 x.2).1⟩,
        ⟨x.1.2, (Submodule.mem_prod.1 x.2).2⟩)
      invFun := fun x => ⟨(x.1, x.2), Submodule.mem_prod.2 ⟨x.1.2, x.2.2⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem finrank_map_of_injective (f : U →ₗ[K] W)
    (hf : Function.Injective f) (S : Submodule K U) : finrank K ↥(S.map f) = finrank K S :=
  (Submodule.equivMapOfInjective f hf S).finrank_eq.symm

theorem rk_comp_of_injective (f : U →ₗ[K] W) (g : W →ₗ[K] Y)
    (hg : Function.Injective g) : rk (g ∘ₗ f) = rk f := by
  unfold rk
  rw [LinearMap.range_comp]
  exact (Submodule.equivMapOfInjective g hg _).finrank_eq.symm

end

end B0134
