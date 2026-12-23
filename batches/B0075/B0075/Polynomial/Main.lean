module

public import B0075.Polynomial.Representation

@[expose] public section

namespace B0075

universe u v

theorem polynomialFactorisationOfMorphisms :
    Statements.PolynomialFactorisationOfMorphisms.{u, v} := by
  intro p hp k N
  refine ⟨representationDegree N k * N ^ 2 + N + 1, fun Z _ X S hk hr hN φ hφ => ?_⟩
  obtain ⟨r, hr'⟩ := hr
  have : Finite X := Nat.finite_of_card_ne_zero (by rw [hr']; exact pow_ne_zero _ hp.ne_zero)
  have : Fact (1 < p ^ 1) := ⟨by simpa using hp.one_lt⟩
  obtain ⟨m, g, h, hm, hg, rfl⟩ := exists_zmod_factorisation (q := p ^ 1) hp
    (by rw [pow_one, ZMod.natCast_self]) N k Z X S hk ⟨r, hr'⟩ hN φ hφ
  exact ⟨m, 1, g, h, by omega, by omega,
    isMorphism_degree_of_isNonclassicalPoly (hg.mono (by omega)), rfl⟩

end B0075
