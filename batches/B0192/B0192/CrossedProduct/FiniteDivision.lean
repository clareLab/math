module

public import B0192.Descent.Projection
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

public section

namespace B0192.CrossedProduct

universe u

variable {K G : Type u} [DivisionRing K] [Group G] (X : CrossedProduct K G)

theorem isUnit_or_eq_zero_of_finite [Finite G] [NoZeroDivisors X.R] (a : X.R) :
    IsUnit a ∨ a = 0 := by
  by_cases ha : a = 0
  · exact Or.inr ha
  let _ := X.nontrivial
  let _ : Module K X.R := Module.compHom X.R X.coeff
  let v (g : G) : X.R := X.unit g
  have he : Submodule.span K (Set.range v) = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨f, rfl⟩ := X.bijective.2 x
    refine sum_mem fun g _ => ?_
    exact Submodule.smul_mem _ (f g) (Submodule.subset_span (Set.mem_range_self g))
  let _ : FiniteDimensional K X.R :=
    Module.Finite.of_fg_top (Submodule.fg_def.mpr ⟨_, Set.finite_range v, he⟩)
  let f : X.R →ₗ[K] X.R :=
    { toFun := fun x => x * a
      map_add' := fun x y => add_mul x y a
      map_smul' := fun b x => mul_assoc (X.coeff b) x a }
  have hi : Function.Injective f := fun x y h => mul_right_cancel₀ ha h
  obtain ⟨b, hb⟩ := LinearMap.surjective_of_injective hi 1
  change b * a = 1 at hb
  have h : a * b = 1 := mul_right_cancel₀ ha (by rw [mul_assoc, hb, mul_one, one_mul])
  exact Or.inl ⟨⟨a, b, h, hb⟩, rfl⟩

theorem eq_zero_of_sum_units [Fintype G] (c : G → K)
    (h : ∑ g, X.coeff (c g) * X.unit g = 0) : ∀ g, c g = 0 := by
  classical
  have he (g : G) : X.coordinates (Finsupp.single g (c g)) = X.coeff (c g) * X.unit g :=
    X.basisMap_single _ _
  have hz : ∑ g, Finsupp.single g (c g) = 0 := X.coordinates.injective (by
    rw [map_sum, map_zero]
    simp only [he]
    exact h)
  intro g
  have hh := DFunLike.congr_fun hz g
  simpa [Finsupp.finsetSum_apply, Finsupp.single_apply] using hh

end B0192.CrossedProduct
