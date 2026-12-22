import Mathlib
import OAI.LinearAlgebra.SpectralBooks.GeodesicExtensionTower
import OAI.LinearAlgebra.SpectralBooks.SpectralDiagonal
import OAI.Geometry.HyperbolicGroups.Basic

namespace B0020.Statements

open OAI.LinearAlgebra.SpectralBooks OAI.HyperbolicObstruction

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

noncomputable def tenPoint (i j : Fin 10) : ℝ :=
  if i = j then 0 else if i.val < 8 ∧ j.val < 8 then 2 else 2 / Real.sqrt 3

/-- R0056 Conditionally, spectral metrics need not be of negative type: the metric on ten points,
  eight at mutual distance 2 and two at 2/√3 from all others, is not of negative type and, for every
  field K, is realised with spectral prices over K if complete geodesic spaces with such prices are
  CAT(0) -/
def NotNegativeType : Prop :=
  (∀ (K : Type) [Field K], GeodesicSpectralCATZero K → SpectralRealizable K tenPoint) ∧
    ¬ NegativeType tenPoint

noncomputable def fivePoint (i j : Fin 5) : ℝ :=
  if i = j then 0 else if i.val < 3 ∧ j.val < 3 then 2
  else if 3 ≤ i.val ∧ 3 ≤ j.val then 1 else Real.sqrt 5 / 2

/-- R0057 Conditionally, spectral metrics need not embed in L1: the metric on five points, three at
  mutual distance 2, two at distance 1 and cross distances √5/2, embeds in no L1 space and, for
  every field K, is realised with spectral prices over K if complete geodesic spaces with such
  prices are CAT(0) -/
def NotL1.{u} : Prop :=
  (∀ (K : Type) [Field K], GeodesicSpectralCATZero K → SpectralRealizable K fivePoint) ∧
    ¬ L1Embeddable.{u} fivePoint

noncomputable def sevenPoint : Fin 7 → Fin 7 → ℝ :=
  ![![0, 1, 1, 1, 1, 1, 1],
    ![1, 0, √2, 2, √2, 2, √2],
    ![1, √2, 0, √2, 2, √2, 2],
    ![1, 2, √2, 0, √2, 2, 2],
    ![1, √2, 2, √2, 0, 2, 2],
    ![1, 2, √2, 2, 2, 0, √2],
    ![1, √2, 2, 2, 2, √2, 0]]

/-- R0058 Conditionally, spectral metrics need not embed in l2-products of trees: an explicit
  seven-point metric embeds isometrically in no l2-product of spaces satisfying the four-point
  condition and, for every field K, is realised with spectral prices over K if complete geodesic
  spaces with such prices are CAT(0) -/
def NotTreeProduct.{u} : Prop :=
  (∀ (K : Type) [Field K], GeodesicSpectralCATZero K → SpectralRealizable K sevenPoint) ∧
    ¬ TreeProductEmbeddable.{u} sevenPoint

end B0020.Statements
