import B0008.Statements.Basic

namespace B0008.Statements

open OAI.LinearAlgebra.SpectralBooks

/-- R0026 Books with any number of pages are spectral: if Euclidean (n+1)-space carries spectral
  prices and every complete geodesic space with spectral prices is CAT(0), then for every m
  the bounded piece of the m-page Euclidean book over an n-dimensional spine (heights in
  [0,1], spine cube [-1,1]^n) is realised in a space with spectral prices -/
def ManyPageBooks : Prop :=
  ∀ (K : Type) [Field K] (n m : ℕ), EuclideanSpectral K (n + 1) → GeodesicSpectralCATZero K →
    ∃ (Y : Type) (_ : MetricSpace Y) (_ : SpectralPlacementPrices K Y)
      (f : Fin m → ℝ → EuclideanSpace ℝ (Fin n) → Y),
      ∀ (i j : Fin m) (h h' : ℝ) (x x' : EuclideanSpace ℝ (Fin n)),
        h ∈ Set.Icc (0 : ℝ) 1 → h' ∈ Set.Icc (0 : ℝ) 1 →
        (∀ k, x k ∈ Set.Icc (-1 : ℝ) 1) → (∀ k, x' k ∈ Set.Icc (-1 : ℝ) 1) →
        dist (f i h x) (f j h' x') =
          Real.sqrt (dist x x' ^ 2 + (if i = j then (h - h') ^ 2 else (h + h') ^ 2))

noncomputable def tenPoint (i j : Fin 10) : ℝ :=
  if i = j then 0 else if i.val < 8 ∧ j.val < 8 then 2 else 2 / Real.sqrt 3

/-- R0027 Spectral metrics need not be of negative type: under the same two hypotheses for the
  plane, the ten-point metric with eight points at mutual distance 2 and two points at
  distance 2/sqrt(3) from all others is realised in a space with spectral prices and is not of
  negative type -/
def NotNegativeType : Prop :=
  (∀ (K : Type) [Field K], EuclideanSpectral K 2 → GeodesicSpectralCATZero K →
    SpectralRealizable K tenPoint) ∧ ¬ NegativeType tenPoint

noncomputable def fivePoint (i j : Fin 5) : ℝ :=
  if i = j then 0 else if i.val < 3 ∧ j.val < 3 then 2
  else if 3 ≤ i.val ∧ 3 ≤ j.val then 1 else Real.sqrt 5 / 2

/-- R0028 Spectral metrics need not embed in L1: under the same two hypotheses for the plane,
  the five-point metric with three points at mutual distance 2, two at distance 1 and cross
  distances sqrt(5)/2 is realised in a space with spectral prices and embeds isometrically in
  no L1 space -/
def NotL1.{u} : Prop :=
  (∀ (K : Type) [Field K], EuclideanSpectral K 2 → GeodesicSpectralCATZero K →
    SpectralRealizable K fivePoint) ∧ ¬ L1Embeddable.{u} fivePoint

end B0008.Statements
