module

public import B0177.Realization.Regular
public import Mathlib.Algebra.Field.TransferInstance
public import Mathlib.Logic.Equiv.Set

@[expose] public noncomputable section

namespace B0177

universe u v

theorem SylvesterRank.nontrivial {A : Type u} [Ring A] (r : SylvesterRank A) : Nontrivial A := by
  refine ⟨⟨0, 1, fun h => ?_⟩⟩
  have h₁ := r.rankOf_one
  rw [← h, r.rankOf_zero] at h₁
  exact zero_ne_one h₁

theorem algebraRankRegular : Criteria.AlgebraRankRegular.{u, v} := by
  intro k _ A _ _ r
  have := r.nontrivial
  set f : k →+* A := algebraMap k A
  have hf : Function.Injective f := f.injective
  set e₀ : k ≃ Set.range f := Equiv.ofInjective f hf
  let _ : Field (Set.range f) := e₀.symm.field
  let ι : Set.range f →+* A :=
    { toFun := Subtype.val
      map_one' := by
        show f 1 = 1
        rw [map_one]
      map_mul' := fun x y => by
        show f (e₀.symm x * e₀.symm y) = x.val * y.val
        rw [map_mul, Equiv.apply_ofInjective_symm hf x, Equiv.apply_ofInjective_symm hf y]
      map_zero' := by
        show f 0 = 0
        rw [map_zero]
      map_add' := fun x y => by
        show f (e₀.symm x + e₀.symm y) = x.val + y.val
        rw [map_add, Equiv.apply_ofInjective_symm hf x, Equiv.apply_ofInjective_symm hf y] }
  have hι : ∀ c : Set.range f, ∀ a : A, ι c * a = a * ι c := by
    rintro ⟨_, c, rfl⟩ a
    exact Algebra.commutes c a
  let _ : Algebra (Set.range f) A := RingHom.toAlgebra' ι hι
  obtain ⟨U, _, _, s, g, hU, hs, hg⟩ := exists_regular_realization_algebra (Set.range f) A r
  have hcen : ∀ c : k, ∀ u : U, g (f c) * u = u * g (f c) := by
    intro c u
    have h : f c = algebraMap (Set.range f) A (e₀ c) := rfl
    rw [h, AlgHom.commutes]
    exact Algebra.commutes _ u
  let _ : Algebra k U := RingHom.toAlgebra' (g.toRingHom.comp f) hcen
  exact ⟨U, inferInstance, inferInstance, s, { g.toRingHom with commutes' := fun c => rfl }, hU,
    hs, hg⟩

end B0177
