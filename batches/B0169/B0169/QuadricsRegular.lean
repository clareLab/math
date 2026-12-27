module

public import Mathlib.Algebra.Field.ZMod
public import B0169.QuadricBaseChange
public import B0169.SlopeOverAlgebraicClosure
public import B0169.PolarSlope

@[expose] public section

namespace B0169

open Module
open scoped TensorProduct

def QuadricsRegularOfSlope : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : Type) [AddCommGroup W] [Module (ZMod p) W]
    [FiniteDimensional (ZMod p) W] (B : Submodule (ZMod p) (W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p))
    (b : ℕ) (β : Fin b → W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p),
    HasSlopeGT B 1280 → IsFlipStable B → (∀ i, β i ∈ B) → LinearIndependent (ZMod p) β →
      RingTheory.Sequence.IsWeaklyRegular
        (MvPolynomial (Fin 5 × Fin (finrank (ZMod p) W)) (ZMod p))
        (List.ofFn (quadricSequence (finBasis (ZMod p) W) β))

theorem quadricsRegularOfSlope_of_slopeOverAlgebraicClosure (hK : SlopeOverAlgebraicClosure)
    (hreg : QuadricsRegularOverAlgebraicallyClosedField) : QuadricsRegularOfSlope := by
  intro p _ W _ _ _ B b β hB _ hβB hβ
  have hBK := hK p W B hB
  have h := hreg (AlgebraicClosure (ZMod p)) (AlgebraicClosure (ZMod p) ⊗[ZMod p] W)
    (Fin (finrank (ZMod p) W)) ((finBasis (ZMod p) W).baseChange (AlgebraicClosure (ZMod p)))
    _ b (fun i => LinearMap.BilinForm.baseChange (AlgebraicClosure (ZMod p)) (β i)) hBK
    (fun i => Submodule.subset_span ⟨β i, hβB i, rfl⟩) (linearIndependent_baseChange hβ)
  rw [ofFn_quadricSequence_baseChange] at h
  exact isWeaklyRegular_of_map _ h

theorem quadricsRegularOfSlope_of_quadricsRegularOverAlgebraicallyClosedField
    (hreg : QuadricsRegularOverAlgebraicallyClosedField) : QuadricsRegularOfSlope :=
  quadricsRegularOfSlope_of_slopeOverAlgebraicClosure slopeOverAlgebraicClosure hreg

end B0169
