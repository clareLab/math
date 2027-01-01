module

public import B0206.Forest.Tree

@[expose] public section

namespace B0206.Forest

open B0206.Base

variable {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [FiniteDimensional ℝ 𝔤] {σ : Stratification 𝔤}

namespace NetTree

variable (N : NetTree σ) (P : TaylorData σ)

noncomputable def bumpCoefficients (c : CoordinateSpace 𝔤) (k : ℤ) : (N.normedForest P).Family :=
  fun v => if k ≤ N.level v then
    P.coefficients (displacement σ k c (N.point v)) (scale (N.level v) / scale k) else 0

noncomputable def coefficientMap {ι : Type} [Fintype ι] (b : ι → CoordinateSpace 𝔤 × ℤ) :
    (ι → ℝ) →ₗ[ℝ] (N.normedForest P).Family :=
  ∑ i, (LinearMap.proj i).smulRight (N.bumpCoefficients P (b i).1 (b i).2)

theorem coefficientMap_apply {ι : Type} [Fintype ι] (b : ι → CoordinateSpace 𝔤 × ℤ) (a : ι → ℝ) :
    N.coefficientMap P b a = ∑ i, a i • N.bumpCoefficients P (b i).1 (b i).2 := by
  simp [coefficientMap]

theorem coefficientMap_single {ι : Type} [Fintype ι] [DecidableEq ι] (b : ι → CoordinateSpace 𝔤 × ℤ)
    (i : ι) : N.coefficientMap P b (Pi.single i 1) = N.bumpCoefficients P (b i).1 (b i).2 := by
  rw [coefficientMap_apply]
  simp [Pi.single_apply]

end NetTree

end B0206.Forest
