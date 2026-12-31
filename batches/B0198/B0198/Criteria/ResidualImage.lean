module

public import B0198.Corollaries
public import B0198.Criteria.Galois.Residual
public import B0198.Ranks.EllipticCurves

@[expose] public section

noncomputable section

namespace B0198.Criteria

open B0198.Twists B0198.Arithmetic NumberField

theorem residualSymmetricImage (hG : B0198.Statements.GeneratingClasses) :
    ResidualSymmetricImage := by
  intro 𝒜 w hE F L _ _ _ _ _ E _ U hU hres
  obtain ⟨A, hA, hR⟩ := hE.weierstrass F L E
  have hspan := mem_closure_of_residual hR (hE.torsion F L A hA) hres
  have hfull : HasFullSpan L E := ⟨0, fun k f => by simpa using hspan k f⟩
  exact ⟨hspan, ((ellipticMinimalRank hG 𝒜 w hE F L E U hU).1 hfull).1,
    fun A' hA' hR' => selmerCoranks hG 𝒜 w hE F L E U hfull hU A' hA' hR'⟩

end B0198.Criteria
