module

public import B0206.Base.Carnot.HomogeneousStructure

@[expose] public section

namespace B0206

noncomputable section

open B0206.Base
variable {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
def homDim (σ : Stratification 𝔤) : ℕ :=
  ∑ j : Fin σ.step, ((j : ℕ) + 1) * Module.finrank ℝ (σ.layer ((j : ℕ) + 1))
def horizontalVector (σ : Stratification 𝔤) (i : Fin σ.horizontalRank) : CoordinateSpace 𝔤 :=
  σ.coordinateHorizontal (EuclideanSpace.single i 1)
structure TaylorData (σ : Stratification 𝔤) where
  K : ℕ
  trans : CoordinateSpace 𝔤 → ℝ → (EuclideanSpace ℝ (Fin K) →L[ℝ] EuclideanSpace ℝ (Fin K))
  psi : CoordinateSpace 𝔤 → ℝ
  g0 : CoordinateSpace 𝔤 → EuclideanSpace ℝ (Fin σ.horizontalRank)
  coefficients : CoordinateSpace 𝔤 → ℝ → EuclideanSpace ℝ (Fin K)
  const : EuclideanSpace ℝ (Fin K) →L[ℝ] EuclideanSpace ℝ (Fin σ.horizontalRank)
  CT : ℝ
  CR : ℝ

end

end B0206
