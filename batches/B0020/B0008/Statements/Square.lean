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

/-- R0029 Conditionally, spectral metrics need not embed in l2-products of trees: the seven-point
  metric with a point at distance 1 from six points p1, …, p6, where p_i and p_j are at distance
  sqrt(2) for {i,j} among {1,2}, {1,4}, {1,6}, {2,3}, {2,5}, {3,4}, {5,6} and at distance 2
  otherwise, embeds isometrically in no l2-product of spaces satisfying the four-point condition
  and, for every field K for which the two hypotheses of R0026 hold for the plane, is realised in a
  space with spectral prices over K -/
def NotTreeProduct.{u} : Prop :=
  (∀ (K : Type) [Field K], EuclideanSpectral K 2 → GeodesicSpectralCATZero K →
    SpectralRealizable K sevenPoint) ∧ ¬ TreeProductEmbeddable.{u} sevenPoint

end B0008.Statements
