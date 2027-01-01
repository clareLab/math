module

public import B0198.Arithmetic.PrincipalDivisors
public import Mathlib.RingTheory.ClassGroup.Basic

@[expose] public section

noncomputable section

namespace B0199.Moment.Means

open B0198.Arithmetic NumberField
open scoped nonZeroDivisors

variable {K : Type} [Field K] [NumberField K]

open scoped Classical

def primeIntegral (w : PrimeIdeal K) : IntegralIdeal K :=
  ⟨w.asIdeal, mem_nonZeroDivisors_iff_ne_zero.mpr w.prime.ne_zero⟩

def powerClass (p : ℕ) (I : IntegralIdeal K) :
    ClassGroup (𝓞 K) ⧸ (powMonoidHom p : ClassGroup (𝓞 K) →* ClassGroup (𝓞 K)).range :=
  QuotientGroup.mk (ClassGroup.mk0 I)

theorem exists_pair_generator (p : ℕ) (hp : 0 < p) (A A₀ : PrimeIdeal K)
    (h : powerClass p (primeIntegral A) = powerClass p (primeIntegral A₀)) :
    ∃ x : 𝓞 K, x ≠ 0 ∧ ∃ C : IntegralIdeal K,
      Ideal.span {x} = A.asIdeal * A₀.asIdeal ^ (p - 1) * C.1 ^ p := by
  rw [powerClass, powerClass, QuotientGroup.eq] at h
  obtain ⟨c, hc⟩ := h
  simp only [powMonoidHom_apply] at hc
  set a := ClassGroup.mk0 (primeIntegral A)
  set b := ClassGroup.mk0 (primeIntegral A₀)
  obtain ⟨C, hC⟩ := ClassGroup.mk0_surjective (R := 𝓞 K) (c * b⁻¹)
  have hab : a = b * (c ^ p)⁻¹ := by
    rw [hc, mul_inv_rev, inv_inv, mul_inv_cancel_left]
  let J : IntegralIdeal K := primeIntegral A * primeIntegral A₀ ^ (p - 1) * C ^ p
  have hJ : ClassGroup.mk0 J = 1 := by
    simp only [J, map_mul, map_pow, hC]
    change a * b ^ (p - 1) * (c * b⁻¹) ^ p = 1
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hp
    rw [hab, mul_pow, inv_pow, zero_add, Nat.add_sub_cancel, mul_assoc b,
      mul_comm (c ^ (n + 1))⁻¹ (b ^ n)]
    group
  have hpr : (J.1 : Ideal (𝓞 K)).IsPrincipal := (ClassGroup.mk0_eq_one_iff J.2).mp hJ
  obtain ⟨x, hx⟩ := hpr.principal
  have hx' : J.1 = Ideal.span {x} := hx
  have hx0 : x ≠ 0 := by
    intro he
    exact nonZeroDivisors.coe_ne_zero J (hx'.trans (Ideal.span_singleton_eq_bot.mpr he))
  refine ⟨x, hx0, C, ?_⟩
  rw [← hx']
  rfl

theorem multiplicity_pair (p : ℕ) (A A₀ w : PrimeIdeal K) (C : IntegralIdeal K) :
    (multiplicity w.asIdeal (A.asIdeal * A₀.asIdeal ^ (p - 1) * C.1 ^ p) : ℤ) =
      (if w = A then 1 else 0) + (p - 1 : ℕ) * (if w = A₀ then 1 else 0) +
        p * (multiplicity w.asIdeal C.1 : ℤ) := by
  have hA : A.asIdeal ≠ 0 := A.prime.ne_zero
  have hA₀ : A₀.asIdeal ≠ 0 := A₀.prime.ne_zero
  have hC : C.1 ≠ 0 := nonZeroDivisors.coe_ne_zero C
  have hw := w.prime
  rw [multiplicity_mul hw (FiniteMultiplicity.of_prime_left hw
      (mul_ne_zero (mul_ne_zero hA (pow_ne_zero _ hA₀)) (pow_ne_zero _ hC))),
    multiplicity_mul hw (FiniteMultiplicity.of_prime_left hw
      (mul_ne_zero hA (pow_ne_zero _ hA₀))),
    multiplicity_pow hw, multiplicity_pow hw,
    prime_multiplicity, prime_multiplicity]
  push_cast
  split_ifs <;> simp

theorem ord_pair (p : ℕ) (A A₀ w : PrimeIdeal K) (C : IntegralIdeal K) (x : 𝓞 K) (hx0 : x ≠ 0)
    (hx : Ideal.span {x} = A.asIdeal * A₀.asIdeal ^ (p - 1) * C.1 ^ p) :
    ord w (Units.mk0 (algebraMap (𝓞 K) K x) (by simpa using hx0)) =
      (if w = A then 1 else 0) + (p - 1 : ℕ) * (if w = A₀ then 1 else 0) +
        p * (multiplicity w.asIdeal C.1 : ℤ) := by
  rw [ord_integral w x hx0, hx, multiplicity_pair]

theorem ord_pair_cast (p : ℕ) [NeZero p] (A A₀ w : PrimeIdeal K) (C : IntegralIdeal K)
    (x : 𝓞 K) (hx0 : x ≠ 0)
    (hx : Ideal.span {x} = A.asIdeal * A₀.asIdeal ^ (p - 1) * C.1 ^ p) :
    ((ord w (Units.mk0 (algebraMap (𝓞 K) K x) (by simpa using hx0)) : ℤ) : ZMod p) =
      (if w = A then 1 else 0) - (if w = A₀ then 1 else 0) := by
  rw [ord_pair p A A₀ w C x hx0 hx]
  have hp1 : ((p - 1 : ℕ) : ZMod p) = -1 := by
    rw [Nat.cast_pred (Nat.pos_of_ne_zero (NeZero.ne p)), ZMod.natCast_self, zero_sub]
  split_ifs <;> simp [hp1]

end B0199.Moment.Means
