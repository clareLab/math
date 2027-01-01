module

public import B0177.Criteria

@[expose] public section

namespace B0177

universe u

theorem epi_preserves_involution : Criteria.EpiPreservesInvolution.{u} := by
  intro R U₁ U₂ _ _ _ _ _ _ f₁ f₂ hf h₁ h₂ g hg y
  let g' : U₁ →+* U₂ :=
    { toFun := fun x => star (g (star x))
      map_one' := by simp
      map_mul' := fun a b => by simp [star_mul]
      map_zero' := by simp
      map_add' := fun a b => by simp }
  have hgx : ∀ x, g (f₁ x) = f₂ x := fun x => by rw [← RingHom.comp_apply, hg]
  have hcomp : g'.comp f₁ = g.comp f₁ := by
    ext x
    change star (g (star (f₁ x))) = g (f₁ x)
    rw [← h₁, hgx, hgx, h₂, star_star]
  have hgg : g' = g := hf U₂ g' g hcomp
  have hy : g' (star y) = g (star y) := by rw [hgg]
  change star (g (star (star y))) = g (star y) at hy
  rw [star_star] at hy
  exact hy.symm

end B0177
