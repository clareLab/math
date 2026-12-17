import B0008.Statements.Basic

namespace B0008.Statements

def binaryFive : Fin 5 → Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  ![!![0, 0; 0, 0], !![1, 0; 0, 1], !![1, 0; 0, 0], !![0, 0; 0, 1], !![1, 1; 0, 0]]

noncomputable def rankFive (i j : Fin 5) : ℝ :=
  Real.sqrt ((binaryFive i - binaryFive j).rank)

/-- R0030 The square-root-rank metric on the five binary 2x2 matrices 0, I, e11, e22 and e11+e12
  is realised in a space with spectral prices, if Euclidean 3-space carries spectral prices
  and every complete geodesic space with spectral prices is CAT(0) -/
def RankFivePoint : Prop :=
  ∀ (K : Type) [Field K], EuclideanSpectral K 3 → GeodesicSpectralCATZero K →
    SpectralRealizable K rankFive

end B0008.Statements
