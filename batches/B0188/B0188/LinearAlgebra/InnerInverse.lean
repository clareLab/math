module

public import B0188.LinearAlgebra.AugmentedComplex
public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

namespace B0188

open Matrix LinearMap

universe u v w

variable {R : Type u} [Ring R] {a b : ℕ}

theorem exists_innerInverse_of_range (T : Matrix (Fin a) (Fin b) R)
    (r : (Fin b → R) →ₗ[R] LinearMap.range T.vecMulLinear)
    (hr : ∀ x : LinearMap.range T.vecMulLinear, r x.val = x) : ∃ J, T * J * T = T := by
  obtain ⟨g, hg⟩ := Module.projective_lifting_property T.vecMulLinear.rangeRestrict r
    (by rintro ⟨_, x, rfl⟩; exact ⟨x, rfl⟩)
  refine ⟨g.toMatrixRight', Matrix.toLinearMapRight'.injective ?_⟩
  rw [Matrix.toLinearMapRight'_mul, Matrix.toLinearMapRight'_mul]
  have he : g.toMatrixRight'.toLinearMapRight' = g := LinearMap.toMatrixRight'.symm_apply_apply g
  rw [he]
  refine LinearMap.ext fun x => ?_
  have hh := LinearMap.congr_fun hg (T.vecMulLinear x)
  exact congrArg Subtype.val (hh.trans (hr (T.vecMulLinear.rangeRestrict x)))

namespace AugmentedComplex

theorem exists_innerInverse {ι : Type w} (F : ι → AugmentedComplex.{u,u} R)
    (hf : ∀ i, ∃ (j : ι) (f : Transition (F j) (F i)), f.Vanishes)
    (i : ι) (hi : ∀ m, Module.Injective R ((F i).X (m + 1)))
    (n : ℕ) (hn : ∀ j ≥ n, ∀ x, (F i).d j x = 0)
    (T : Matrix (Fin a) (Fin b) R)
    (e : LinearMap.range T.vecMulLinear ≃ₗ[R] (F i).X 0) : ∃ J, T * J * T = T := by
  obtain ⟨s, hs⟩ := exists_section F hf i hi n hn
  let L := LinearMap.range T.vecMulLinear
  obtain ⟨h, hh⟩ := (hi 0).out L.subtype L.subtype_injective (s ∘ₗ e.toLinearMap)
  refine exists_innerInverse_of_range T (e.symm.toLinearMap ∘ₗ (F i).d 0 ∘ₗ h) fun x => ?_
  change e.symm ((F i).d 0 (h (L.subtype x))) = x
  rw [hh, LinearMap.comp_apply, hs]
  exact e.symm_apply_apply x

end AugmentedComplex

end B0188
