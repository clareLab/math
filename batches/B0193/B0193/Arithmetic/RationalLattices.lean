module

public import B0193.Arithmetic.UniquePrimeLayers
public import B0193.Arithmetic.RationalUnramified
import Mathlib.NumberTheory.RamificationInertia.Galois

public section

open NumberField

namespace B0193

theorem rational_lattices : Statements.RationalLattices := by
  intro p d hp Ω _ _ _
  have : (Ideal.span {(p : ℤ)}).IsPrime :=
    (Nat.prime_iff_prime_int.mp hp.out).isMaximal_span_singleton.isPrime
  have h := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn
    (Ideal.span {(p : ℤ)}) (𝓞 ℚ) (ℚ ≃ₐ[ℚ] ℚ)
  rw [IsGaloisGroup.card_eq_finrank (ℚ ≃ₐ[ℚ] ℚ) ℚ ℚ, Module.finrank_self] at h
  exact unique_prime_layers p d ℚ Ω (Nat.dvd_one.mp ⟨_, h.symm⟩)
    (rational_unramified p Ω)

end B0193
