module

public import B0193.Arithmetic.SinglePrimeRamification
public import B0193.Arithmetic.RationalUnramified

public section

namespace B0193

theorem rational_single_prime : Statements.RationalSinglePrime := by
  intro p d hp Ω _ _ _ π cπ sπ P _ G hP
  exact (single_prime_ramification p d ℚ Ω π cπ sπ P hP).mp (rational_unramified p Ω)

end B0193
