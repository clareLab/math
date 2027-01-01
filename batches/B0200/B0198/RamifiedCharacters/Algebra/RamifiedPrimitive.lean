module

public import B0198.RamifiedCharacters.Defs

public section

namespace B0198.RamifiedCharacters

theorem ramified_primitive : Statements.RamifiedPrimitive := by
  intro K G V _ _ _ h2 σ c τ hτ
  constructor
  · rintro ⟨x, hx⟩
    have e : c τ = -((2 : K) • x) := by
      rw [hx τ, hτ x, two_smul]
      abel
    have hx' : -((2 : K)⁻¹ • c τ) = x := by
      rw [e, smul_neg, smul_smul, inv_mul_cancel₀ h2, one_smul, neg_neg]
    intro g
    rw [hx', hx g]
  · intro h
    exact ⟨_, h⟩

end B0198.RamifiedCharacters
