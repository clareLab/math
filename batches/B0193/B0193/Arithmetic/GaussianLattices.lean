module

public import B0193.Arithmetic.UniquePrimeLayers
public import B0193.Arithmetic.GaussianTowers
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal

public section

open NumberField

namespace B0193

theorem unique_prime_cyclotomic {m p : ℕ} [NeZero m] [hp : Fact p.Prime]
    (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]
    (hm : ¬ p ∣ m) (ho : orderOf (p : ZMod m) = m.totient) :
    ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).ncard = 1 := by
  have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {m} ℚ K
  have : (Ideal.span {(p : ℤ)}).IsPrime :=
    (Nat.prime_iff_prime_int.mp hp.out).isMaximal_span_singleton.isPrime
  have h := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn
    (Ideal.span {(p : ℤ)}) (𝓞 K) (K ≃ₐ[ℚ] K)
  rw [IsCyclotomicExtension.Rat.ramificationIdxIn_eq_of_not_dvd p K hm,
    IsCyclotomicExtension.Rat.inertiaDegIn_eq_of_not_dvd p K hm, one_mul, ho,
    IsGaloisGroup.card_eq_finrank (K ≃ₐ[ℚ] K) ℚ K, IsCyclotomicExtension.Rat.finrank m K] at h
  exact (mul_right_cancel₀ (Nat.totient_pos.mpr (NeZero.pos m)).ne'
    (h.trans (one_mul _).symm))

theorem gaussian_lattices : Statements.GaussianLattices := by
  intro p d hp K Ω _ _ _ _ _ _ h
  refine unique_prime_layers p d K Ω ?_ (gaussian_towers p d K Ω).1
  rcases h with rfl | h
  · exact IsCyclotomicExtension.Rat.ncard_primesOver_of_prime_pow 2 1 K
  · have hm : ¬ p ∣ 4 := by
      intro hd
      have := Nat.le_of_dvd (by decide : 0 < 4) hd
      have he : p = 3 := by omega
      subst p
      exact absurd hd (by decide)
    apply unique_prime_cyclotomic (m := 4) K hm
    rw [← ZMod.natCast_mod p 4, h, show Nat.totient 4 = 2 by decide]
    exact orderOf_eq_prime (by decide) (by decide)

end B0193
