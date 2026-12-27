module

public import Mathlib.Algebra.Field.ZMod
public import B0169.FreeCoordinates

@[expose] public section

namespace B0169

def FirstSyzygiesOfSlope : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : Type) [AddCommGroup W] [Module (ZMod p) W]
    [FiniteDimensional (ZMod p) W] (B : Submodule (ZMod p) (W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p))
    (b : ℕ) (β : Fin b → W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p),
    HasSlopeGT B 1280 → IsFlipStable B → (∀ i, β i ∈ B) → LinearIndependent (ZMod p) β →
      (∀ γ ∈ B, ∃ c : Fin b → ZMod p, γ = ∑ i, c i • β i) →
      ∀ G : Fin 10 → Fin b → (Fin 3 → W) →ₘₗ[ZMod p] ZMod p,
        (∀ h, pairExpansion β G h = 0) → ∀ j i, G j i ∈ LinearMap.range (pairSum β)

end B0169
