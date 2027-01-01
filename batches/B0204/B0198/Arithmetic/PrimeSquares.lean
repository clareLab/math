module

public import B0198.Arithmetic.RayPartition
public import B0198.Arithmetic.SquareDivisors
public import B0198.Arithmetic.SupportIdeal

@[expose] public section

namespace B0198.Arithmetic

open NumberField Finset
open scoped nonZeroDivisors Classical

variable {K : Type*} [Field K] [NumberField K]

def integralPrime (p : PrimeIdeal K) : IntegralIdeal K :=
  ⟨p.asIdeal, mem_nonZeroDivisors_iff_ne_zero.mpr p.prime.ne_zero⟩

theorem integralPrime_injective : Function.Injective (integralPrime (K := K)) :=
  fun _ _ he => IsDedekindDomain.HeightOneSpectrum.ext (congrArg Subtype.val he)

theorem primeNorm_two_le (p : PrimeIdeal K) : 2 ≤ primeNorm p := by
  have hp : Ideal.absNorm p.asIdeal ≠ 1 :=
    mt Ideal.absNorm_eq_one_iff.mp p.isPrime.ne_top
  have h := Ideal.absNorm_pos_of_nonZeroDivisors (integralPrime p)
  change 0 < Ideal.absNorm p.asIdeal at h
  unfold primeNorm
  exact_mod_cast (show 2 ≤ Ideal.absNorm p.asIdeal by omega)

def avoidsSquares (s : Finset (PrimeIdeal K)) (I : IntegralIdeal K) : Prop :=
  ∀ p ∈ s, ¬ integralPrime p ^ 2 ∣ I

theorem avoidsSquares_of_squarefree {I : IntegralIdeal K} (hi : Squarefree I.val)
    (s : Finset (PrimeIdeal K)) : avoidsSquares s I := by
  intro p _ hd
  rw [nonZeroDivisors_dvd_iff_dvd_coe, sq, Submonoid.coe_mul] at hd
  exact p.prime.not_isUnit (hi _ hd)

theorem exists_prime_square {I : IntegralIdeal K} (hi : ¬ Squarefree I.val) :
    ∃ p : PrimeIdeal K, integralPrime p ^ 2 ∣ I := by
  rw [squarefree_iff_irreducible_sq_not_dvd_of_ne_zero
    (nonZeroDivisors.coe_ne_zero I)] at hi
  push Not at hi
  obtain ⟨P, hp, hd⟩ := hi
  refine ⟨⟨P, Ideal.isPrime_of_prime hp.prime, hp.ne_zero⟩, ?_⟩
  rw [nonZeroDivisors_dvd_iff_dvd_coe, sq, Submonoid.coe_mul]
  exact hd

theorem avoidsSquares_mul {s : Finset (PrimeIdeal K)} {p : PrimeIdeal K} (hp : p ∉ s)
    (I : IntegralIdeal K) :
    avoidsSquares s (I * integralPrime p ^ 2) ↔ avoidsSquares s I := by
  unfold avoidsSquares
  refine forall_congr' fun q => forall_congr' fun hq => not_congr ?_
  have h : q ≠ p := fun he => hp (he ▸ hq)
  rw [nonZeroDivisors_dvd_iff_dvd_coe, nonZeroDivisors_dvd_iff_dvd_coe, Submonoid.coe_mul,
    sq, sq, Submonoid.coe_mul, Submonoid.coe_mul, ← sq, ← sq]
  exact (primeIdeal_coprime h).pow.dvd_mul_right_iff

theorem avoidsSquares_insert (s : Finset (PrimeIdeal K)) (p : PrimeIdeal K)
    (I : IntegralIdeal K) :
    avoidsSquares (insert p s) I ↔ ¬ integralPrime p ^ 2 ∣ I ∧ avoidsSquares s I := by
  simp [avoidsSquares]

noncomputable def sievingPrimes (m : IntegralIdeal K) (B : ℝ) :=
  (primesUpTo K B).filter fun p => IsCoprime p.asIdeal m.val

theorem exists_large_prime_square {m I : IntegralIdeal K} (hi : IsCoprime I.val m.val)
    (hn : ¬ Squarefree I.val) {B : ℝ} (hb : 0 ≤ B)
    (hs : avoidsSquares (sievingPrimes m B) I) :
    ∃ d : IntegralIdeal K, B ≤ idealNorm d ∧ idealNorm d ≤ idealNorm I ∧ d ^ 2 ∣ I := by
  obtain ⟨p, hp⟩ := exists_prime_square hn
  have he : integralPrime p ∣ I := (dvd_pow_self _ (by decide : 2 ≠ 0)).trans hp
  obtain ⟨J, rfl⟩ := he
  refine ⟨integralPrime p, ?_, ?_, hp⟩
  · by_contra! h
    rw [Submonoid.coe_mul] at hi
    exact hs p (mem_filter.mpr ⟨(mem_primesUpTo hb p).mpr h.le, hi.of_mul_left_left⟩) hp
  · rw [idealNorm_mul]
    exact le_mul_of_one_le_right (idealNorm_pos _).le (one_le_idealNorm J)

end B0198.Arithmetic
