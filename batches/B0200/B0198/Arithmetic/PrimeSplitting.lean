module

public import B0198.Arithmetic.PrimeFibers

@[expose] public section

namespace B0198.Arithmetic

open NumberField Finset
open scoped Classical

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
variable [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

theorem primesAbove_card_le (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L] (p : PrimeIdeal K) :
    (primesAbove L p).card ≤ Module.finrank K L := by
  rcases (primesAbove L p).eq_empty_or_nonempty with h | ⟨q, hq⟩
  · simp [h]
  rw [← primeFiber_degree hq]
  exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (Ideal.ramificationIdx_pos (𝓞 K) q.asIdeal)
    (Ideal.inertiaDeg_pos q.asIdeal (𝓞 K)))

theorem primeNorm_of_split {p : PrimeIdeal K} {q : PrimeIdeal L}
    (hs : splitsCompletely L p) (h : q ∈ primesAbove L p) : primeNorm q = primeNorm p := by
  have he := primeFiber_degree h
  rw [primesAbove_card, show (p.asIdeal.primesOver (𝓞 L)).ncard = _ from hs] at he
  have hf := (mul_eq_left₀ (Module.finrank_pos (R := K) (M := L)).ne').mp he
  have hd : q.asIdeal.inertiaDeg (𝓞 K) ∣ 1 := hf ▸
    (dvd_mul_left (q.asIdeal.inertiaDeg (𝓞 K)) (q.asIdeal.ramificationIdx (𝓞 K)))
  rw [← primeNorm_pow h, Nat.eq_one_of_dvd_one hd, pow_one]

noncomputable def ramifiedPrimes (K L : Type*) [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [FiniteDimensional K L] : Finset (PrimeIdeal K) :=
  (Ideal.finite_factors (show differentIdeal (𝓞 K) (𝓞 L) ≠ 0 from
    differentIdeal_ne_bot)).toFinset.image (primeBelow K)

theorem primeNorm_sq_le {p : PrimeIdeal K} {q : PrimeIdeal L}
    (hs : ¬ splitsCompletely L p) (hp : p ∉ ramifiedPrimes K L) (h : q ∈ primesAbove L p) :
    primeNorm p ^ 2 ≤ primeNorm q := by
  have hn : ¬ q.asIdeal ∣ differentIdeal (𝓞 K) (𝓞 L) := by
    intro hd
    apply hp
    refine mem_image.mpr ⟨q, ?_, (mem_primesAbove p q).mp h⟩
    rw [Set.Finite.mem_toFinset]
    exact hd
  have := not_dvd_differentIdeal_iff.mp hn
  have he := primeFiber_degree h
  rw [primesAbove_card, Ideal.ramificationIdx_eq_one q.asIdeal (𝓞 K), one_mul] at he
  have hf : 2 ≤ q.asIdeal.inertiaDeg (𝓞 K) := by
    have hu := Ideal.inertiaDeg_pos q.asIdeal (𝓞 K)
    by_contra! hh
    rw [show q.asIdeal.inertiaDeg (𝓞 K) = 1 by omega, mul_one] at he
    exact hs he
  rw [← primeNorm_pow h]
  exact pow_le_pow_right₀ (one_le_idealNorm (integralPrime p)) hf

end B0198.Arithmetic
