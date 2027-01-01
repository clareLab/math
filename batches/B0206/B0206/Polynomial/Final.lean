module

public import B0206.Polynomial.Construction

@[expose] public section

namespace B0206.Polynomial

theorem existsTaylorData : Auxiliary.PolynomialFinal := by
  intro 𝔤 _ _ _ σ h2
  exact ⟨taylorData σ h2, taylorData_spec σ h2⟩

end B0206.Polynomial
