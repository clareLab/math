module

public import B0193.Arithmetic.GaussianLattices
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal

public section

open NumberField

namespace B0193

theorem eisenstein_lattices : Statements.EisensteinLattices := by
  intro p d hp K Ω _ _ _ _ _ _ h
  have hK : Module.finrank ℚ K = 2 := by
    rw [IsCyclotomicExtension.Rat.finrank 3 K]
    decide
  have hD : (discr K).natAbs ≤ 2 ^ Module.finrank ℚ K := by
    rw [IsCyclotomicExtension.Rat.discr_prime 3 K, hK]
    decide
  have hb := small_discriminant_kernel p K Ω (le_of_eq hK.symm) hD
  refine unique_prime_layers p d K Ω ?_ hb
  rcases h with rfl | h
  · exact IsCyclotomicExtension.Rat.ncard_primesOver_of_prime 3 K
  · have hm : ¬ p ∣ 3 := by
      intro hd
      have := Nat.le_of_dvd (by decide : 0 < 3) hd
      have he : p = 2 := by omega
      subst p
      exact absurd hd (by decide)
    apply unique_prime_cyclotomic (m := 3) K hm
    rw [← ZMod.natCast_mod p 3, h, show Nat.totient 3 = 2 by decide]
    exact orderOf_eq_prime (by decide) (by decide)

end B0193
