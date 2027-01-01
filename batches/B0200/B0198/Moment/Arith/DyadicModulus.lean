module

public import B0198.Moment.Arith.SimultaneousDetection
public import B0198.Arithmetic.PrincipalDivisors
public import Mathlib.RingTheory.Coprime.Lemmas

@[expose] public section

namespace B0198.Moment.Arith

open B0198.Arithmetic NumberField
open scoped Classical

variable {T : Type} [Field T] [NumberField T]

theorem absNorm_span_two : Ideal.absNorm (Ideal.span {(2 : 𝓞 T)}) = 2 ^ Module.finrank ℚ T := by
  rw [Ideal.absNorm_span_singleton]
  have h : (2 : 𝓞 T) = algebraMap ℤ (𝓞 T) 2 := by simp
  rw [h, Algebra.norm_algebraMap, RingOfIntegers.rank, Int.natAbs_pow]
  rfl

theorem span_two_le_of_dyadic {p : PrimeIdeal T} (hp : (2 : 𝓞 T) ∈ p.asIdeal) :
    Ideal.span {(2 : 𝓞 T)} ≤ p.asIdeal :=
  (Ideal.span_singleton_le_iff_mem _).mpr hp

theorem absNorm_le_two_pow_of_dyadic {p : PrimeIdeal T} (hp : (2 : 𝓞 T) ∈ p.asIdeal) :
    Ideal.absNorm p.asIdeal ≤ 2 ^ Module.finrank ℚ T := by
  have h := Ideal.absNorm_dvd_absNorm_of_le (span_two_le_of_dyadic hp)
  rw [absNorm_span_two] at h
  exact Nat.le_of_dvd (by positivity) h

theorem ord_two_eq_multiplicity (p : PrimeIdeal T) :
    ord p (Units.mk0 2 (by simp)) =
      (multiplicity p.asIdeal (Ideal.span {(2 : 𝓞 T)}) : ℤ) := by
  have h := ord_integral p (2 : 𝓞 T) two_ne_zero
  have e : Units.mk0 (algebraMap (𝓞 T) T 2) (by simp) = Units.mk0 (2 : T) (by simp) :=
    Units.ext (by simp only [Units.val_mk0]; exact map_ofNat (algebraMap (𝓞 T) T) 2)
  rw [e] at h
  exact h

theorem absNorm_rayModulus_dyadic_le (D : Finset (PrimeIdeal T))
    (hD : ∀ p ∈ D, (2 : 𝓞 T) ∈ p.asIdeal) :
    Ideal.absNorm (rayModulus D) ≤ 8 ^ Module.finrank ℚ T := by
  set k : PrimeIdeal T → ℕ := fun p => multiplicity p.asIdeal (Ideal.span {(2 : 𝓞 T)}) with hk
  have hspan0 : Ideal.span {(2 : 𝓞 T)} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact two_ne_zero
  have hexp : ∀ p ∈ D, (ord p (Units.mk0 2 (by simp))).toNat = k p := by
    intro p _
    rw [ord_two_eq_multiplicity]
    simp [hk]
  have hk1 : ∀ p ∈ D, 1 ≤ k p := by
    intro p hp
    have hdvd : p.asIdeal ∣ Ideal.span {(2 : 𝓞 T)} :=
      Ideal.dvd_iff_le.mpr (span_two_le_of_dyadic (hD p hp))
    exact multiplicity_pos_of_dvd hdvd (FiniteMultiplicity.of_prime_left p.prime hspan0)
  have hprod : (∏ p ∈ D, p.asIdeal ^ k p) ∣ Ideal.span {(2 : 𝓞 T)} := by
    apply Finset.prod_dvd_of_coprime
    · intro p _ q _ hpq
      apply IsCoprime.pow
      exact Ideal.isCoprime_of_isMaximal (fun h => hpq (IsDedekindDomain.HeightOneSpectrum.ext h))
    · intro p _
      exact pow_multiplicity_dvd _ _
  have hnorm := map_dvd Ideal.absNorm hprod
  rw [absNorm_span_two, map_prod] at hnorm
  have hle : ∏ p ∈ D, Ideal.absNorm (p.asIdeal ^ k p) ≤ 2 ^ Module.finrank ℚ T :=
    Nat.le_of_dvd (by positivity) hnorm
  have hray : Ideal.absNorm (rayModulus D) = ∏ p ∈ D, Ideal.absNorm p.asIdeal ^ (2 * k p + 1) := by
    unfold rayModulus
    rw [map_prod]
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [map_pow, hexp p hp]
  rw [hray]
  calc ∏ p ∈ D, Ideal.absNorm p.asIdeal ^ (2 * k p + 1)
      ≤ ∏ p ∈ D, (Ideal.absNorm p.asIdeal ^ k p) ^ 3 := by
        apply Finset.prod_le_prod fun p hp => ?_
        rw [← pow_mul]
        apply Nat.pow_le_pow_right
        · exact Nat.pos_of_ne_zero fun h => by
            rw [Ideal.absNorm_eq_zero_iff] at h
            exact p.ne_bot h
        · have := hk1 p hp
          omega
    _ = (∏ p ∈ D, Ideal.absNorm (p.asIdeal ^ k p)) ^ 3 := by
        rw [Finset.prod_pow]
        simp only [map_pow]
    _ ≤ (2 ^ Module.finrank ℚ T) ^ 3 := Nat.pow_le_pow_left hle 3
    _ = 8 ^ Module.finrank ℚ T := by rw [← pow_mul, mul_comm, pow_mul]; norm_num

end B0198.Moment.Arith
