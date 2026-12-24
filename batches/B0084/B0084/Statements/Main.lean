module

public import B0049.Statements.Main

@[expose] public section

namespace B0084

open Real B0049
open scoped RealInnerProductSpace

def IsPolyhedralCone {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ (N : ℕ) (y : Fin N → EuclideanSpace ℝ (Fin d)), K = {x | ∀ j, 0 ≤ ⟪y j, x⟫}

namespace Statements

/-- R0188 Among polyhedral cones of positive Gaussian measure, exactly the planar cones attain the
  bound of R0107: for every d ≥ 2 and polyhedral cone K ⊆ ℝ^d, with G standard Gaussian in ℝ^d, p =
  P(G ∈ K) and b = E[G·1_K(G)], if p > 0, then |b| = sin(πp)/√(2π) if and only if a linear isometry
  of ℝ^d maps S × ℝ^(d−2), S = {(r cos φ, r sin φ) : r ≥ 0, |φ| ≤ πp}, onto K -/
def PolyhedralConeFirstMomentEquality : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d) (K : Set (EuclideanSpace ℝ (Fin d))), IsPolyhedralCone K →
    0 < gaussianMass K →
    (‖gaussianFirstMoment K‖ = sin (π * gaussianMass K) / √(2 * π) ↔
      ∃ Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
        K = Q '' planarSector d hd (π * gaussianMass K))

end Statements

end B0084
