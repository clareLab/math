module

public import B0198.Arithmetic.FiniteSquareClasses
public import B0198.Arithmetic.InfiniteSquareClasses

public section

namespace B0198.Arithmetic

open NumberField InfinitePlace Finset IsDedekindDomain HeightOneSpectrum
open scoped Classical

variable {K : Type*} [Field K] [NumberField K]

theorem dyadicOrder_dvd (p : PrimeIdeal K) :
    p.asIdeal ^ dyadicOrder p ∣ Ideal.span {(2 : 𝓞 K)} := by
  rw [Ideal.dvd_span_singleton, ← p.intValuation_le_pow_iff_mem,
    ← valuation_of_algebraMap (K := K)]
  change p.valuation K (algebraMap (𝓞 K) K 2) ≤ _
  rw [map_ofNat (algebraMap (𝓞 K) K)]
  have he := ord_valuation p (Units.mk0 2 (by simp))
  rw [Units.val_mk0] at he
  rw [he, WithZero.exp_le_exp, dyadicOrder, Int.toNat_of_nonneg (localOrd_two p)]

theorem dyadicOrder_product (S : Finset (PrimeIdeal K)) :
    ∏ p : S, Ideal.absNorm p.val.asIdeal ^ dyadicOrder p.val ≤ 2 ^ Module.finrank ℚ K := by
  have hd : (∏ p : S, p.val.asIdeal ^ dyadicOrder p.val) ∣ Ideal.span {(2 : 𝓞 K)} := by
    refine Fintype.prod_dvd_of_coprime ?_ fun p => dyadicOrder_dvd p.val
    intro p q hpq
    exact (primeIdeal_coprime (mt Subtype.ext hpq)).pow_left.pow_right
  have he := Ideal.absNorm_span_natCast (S := 𝓞 K) 2
  rw [RingOfIntegers.rank, Nat.cast_ofNat] at he
  have hm := map_dvd Ideal.absNorm hd
  rw [he, map_prod] at hm
  simp only [map_pow] at hm
  exact Nat.le_of_dvd (by positivity) hm

theorem finiteClasses_card (S : Finset (PrimeIdeal K)) :
    Nat.card (∀ p : S, SquareClass (p.val.adicCompletion K)) ≤
      4 ^ S.card * 2 ^ Module.finrank ℚ K := by
  have hf (p : S) := finite_squareClass_adic p.val
  rw [Nat.card_pi]
  refine (prod_le_prod (fun p _ => finiteSquareClasses p.val)).trans ?_
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_coe]
  exact Nat.mul_le_mul_left _ (dyadicOrder_product S)

theorem localSquareClassBound (S : Finset (PrimeIdeal K)) :
    Nat.card (LocalClasses S) ≤ (2 ^ (S.card + Fintype.card (InfinitePlace K))) ^ 2 := by
  unfold LocalClasses
  rw [Nat.card_prod]
  refine (Nat.mul_le_mul (finiteClasses_card S) (infiniteClasses_card K)).trans ?_
  rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, ← pow_add, ← pow_add, ← pow_mul]
  have h := card_add_two_mul_card_eq_rank K
  rw [card_eq_nrRealPlaces_add_nrComplexPlaces]
  exact le_of_eq (congrArg (fun n : ℕ => 2 ^ n) (by omega))

end B0198.Arithmetic
