import B0008.Statements.Basic

namespace B0008.Statements

def binaryFive : Fin 5 → Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  ![!![0, 0; 0, 0], !![1, 0; 0, 1], !![1, 0; 0, 0], !![0, 0; 0, 1], !![1, 1; 0, 0]]

noncomputable def rankFive (i j : Fin 5) : ℝ :=
  Real.sqrt ((binaryFive i - binaryFive j).rank)

/-- R0030 Conditionally, five binary matrices are spectral: for every field K, if Euclidean 3-space
  carries spectral prices over K and every complete geodesic space with them is CAT(0), √rank(A − B)
  on 2×2 matrices 0, I, e11, e22, e11+e12 over F_2 is realised in a space with spectral prices over
  K -/
def RankFivePoint : Prop :=
  ∀ (K : Type) [Field K], EuclideanSpectral K 3 → GeodesicSpectralCATZero K →
    SpectralRealizable K rankFive

end B0008.Statements
