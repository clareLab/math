import B0008.Statements.Basic

namespace B0008.Statements

noncomputable def sevenPoint : Fin 7 → Fin 7 → ℝ :=
  ![![0, 1, 1, 1, 1, 1, 1],
    ![1, 0, √2, 2, √2, 2, √2],
    ![1, √2, 0, √2, 2, √2, 2],
    ![1, 2, √2, 0, √2, 2, 2],
    ![1, √2, 2, √2, 0, 2, 2],
    ![1, 2, √2, 2, 2, 0, √2],
    ![1, √2, 2, 2, 2, √2, 0]]

/-- R0029 Spectral metrics need not embed in l2-products of trees: under the same two hypotheses
  for the plane, an explicit seven-point metric is realised in a space with spectral prices
  and embeds isometrically in no l2-product of spaces satisfying the four-point condition,
  Hilbert spaces included -/
def NotTreeProduct.{u} : Prop :=
  (∀ (K : Type) [Field K], EuclideanSpectral K 2 → GeodesicSpectralCATZero K →
    SpectralRealizable K sevenPoint) ∧ ¬ TreeProductEmbeddable.{u} sevenPoint

end B0008.Statements
