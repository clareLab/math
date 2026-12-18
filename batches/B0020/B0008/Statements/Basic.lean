import Mathlib
import OAI.LinearAlgebra.SpectralBooks.GeodesicExtensionTower
import OAI.LinearAlgebra.SpectralBooks.SpectralDiagonal
import OAI.Geometry.HyperbolicGroups.Basic

namespace B0008.Statements

open OAI.LinearAlgebra.SpectralBooks OAI.HyperbolicObstruction

def EuclideanSpectral (K : Type) [Field K] (n : ℕ) : Prop :=
  Nonempty (SpectralPlacementPrices K (EuclideanSpace ℝ (Fin n)))

def GeodesicSpectralCATZero (K : Type) [Field K] : Prop :=
  ∀ (Y : Type) [MetricSpace Y] [CompleteSpace Y],
    SpectralPlacementPrices K Y → IsGeodesic Y → CATZero Y

def SpectralRealizable (K : Type) [Field K] {n : ℕ} (D : Fin n → Fin n → ℝ) : Prop :=
  ∃ (Y : Type) (_ : MetricSpace Y) (_ : SpectralPlacementPrices K Y) (x : Fin n → Y),
    ∀ i j, dist (x i) (x j) = D i j

def NegativeType {n : ℕ} (D : Fin n → Fin n → ℝ) : Prop :=
  ∀ b : Fin n → ℝ, ∑ i, b i = 0 → ∑ i, ∑ j, b i * b j * D i j ≤ 0

def L1Embeddable.{u} {n : ℕ} (D : Fin n → Fin n → ℝ) : Prop :=
  ∃ (α : Type u) (_ : MeasurableSpace α) (μ : MeasureTheory.Measure α)
    (f : Fin n → MeasureTheory.Lp ℝ 1 μ), ∀ i j, dist (f i) (f j) = D i j

def FourPoint (T : Type*) [PseudoMetricSpace T] : Prop :=
  ∀ x y z w : T, dist x y + dist z w ≤ max (dist x z + dist y w) (dist x w + dist y z)

def TreeProductEmbeddable.{u} {n : ℕ} (D : Fin n → Fin n → ℝ) : Prop :=
  ∃ (ι : Type u) (T : ι → Type u) (_ : ∀ k, PseudoMetricSpace (T k)),
    (∀ k, FourPoint (T k)) ∧ ∃ f : ∀ k, Fin n → T k,
      ∀ i j, HasSum (fun k => dist (f k i) (f k j) ^ 2) (D i j ^ 2)

end B0008.Statements
