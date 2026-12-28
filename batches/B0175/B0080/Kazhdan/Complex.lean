module

public import B0080.Statements.Main
public import GroupApproximation.Kazhdan.Kazhdan

@[expose] public section

namespace B0080

open GroupApproximation

noncomputable def realIsometryHom (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    (H ≃ₗᵢ[ℂ] H) →* (H ≃ₗᵢ[ℝ] H) where
  toFun e := ⟨e.toLinearEquiv.restrictScalars ℝ, e.norm_map⟩
  map_one' := LinearIsometryEquiv.ext fun _ => rfl
  map_mul' _ _ := LinearIsometryEquiv.ext fun _ => rfl

theorem hasPropertyT_of_real {G : Type} [Group G] (h : HasKazhdanPropertyT.{0, 0} G) :
    HasPropertyT G := by
  obtain ⟨Q, κ, hκ, hQ⟩ := h
  refine ⟨Q, κ, hκ, fun H _ _ _ π ξ hξ hQξ => ?_⟩
  let : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
  exact hQ H ((realIsometryHom H).comp π) ξ hξ hQξ

end B0080
