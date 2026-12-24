module

public import B0081.Burnside.OrbitClass
public import B0081.Permutation.Basic

@[expose] public noncomputable section

namespace B0081

universe u

variable (Γ : Type u) [Group Γ]

def integralDifferences : Ideal (burnsideRing Γ) where
  carrier := {y | ∃ (X Y : Type u) (_ : Fintype X) (_ : Fintype Y) (_ : MulAction Γ X)
    (_ : MulAction Γ Y), IsomorphicPermutationModules ℤ Γ X Y ∧
      y = burnsideClass Γ X - burnsideClass Γ Y}
  add_mem' := by
    rintro _ _ ⟨X, Y, _, _, _, _, h, rfl⟩ ⟨X', Y', _, _, _, _, h', rfl⟩
    refine ⟨X ⊕ X', Y ⊕ Y', inferInstance, inferInstance, inferInstance, inferInstance,
      isomorphicPermutationModules_sum h h', ?_⟩
    rw [burnsideClass_sum, burnsideClass_sum]
    ring
  zero_mem' := by
    let : MulAction Γ PEmpty.{u + 1} := trivialMulAction Γ PEmpty
    exact ⟨PEmpty, PEmpty, inferInstance, inferInstance, inferInstance, inferInstance,
      IsomorphicPermutationModules.refl, (sub_self _).symm⟩
  smul_mem' := by
    rintro c _ ⟨X, Y, _, _, _, _, h, rfl⟩
    obtain ⟨A, B, _, _, _, _, rfl⟩ := exists_eq_burnsideClass_sub Γ c
    refine ⟨A × X ⊕ B × Y, A × Y ⊕ B × X, inferInstance, inferInstance, inferInstance,
      inferInstance, isomorphicPermutationModules_sum
        (isomorphicPermutationModules_prod_left A h)
        (isomorphicPermutationModules_prod_left B h.symm), ?_⟩
    rw [smul_eq_mul, burnsideClass_sum, burnsideClass_sum, burnsideClass_prod,
      burnsideClass_prod, burnsideClass_prod, burnsideClass_prod]
    ring

theorem sub_mem_integralDifferences {X Y : Type u} [Finite X] [Finite Y] [MulAction Γ X]
    [MulAction Γ Y] (h : IsomorphicPermutationModules ℤ Γ X Y) :
    burnsideClass Γ X - burnsideClass Γ Y ∈ integralDifferences Γ :=
  ⟨X, Y, Fintype.ofFinite X, Fintype.ofFinite Y, inferInstance, inferInstance, h, rfl⟩

variable {Γ} in
theorem eq_of_markHom_eq {a b : burnsideRing Γ} (h : ∀ K, markHom K a = markHom K b) : a = b :=
  Subtype.ext (funext h)

end B0081
