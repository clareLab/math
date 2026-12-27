module

public import B0160.Spectral.Projection
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Finiteness.Cardinality
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

@[expose] public section

namespace B0160

open Polynomial Finset

theorem cyclotomic_dvd_geom_sum_rat {N c : ℕ} (hc : 0 < c) (hcN : c < N) :
    cyclotomic N ℚ ∣ ∑ t ∈ range N, (X ^ c) ^ t := by
  have hN : 0 < N := hc.trans hcN
  have h1 : cyclotomic N ℚ ∣ (∑ t ∈ range N, (X ^ c) ^ t) * (X ^ c - 1) := by
    rw [geom_sum_mul, ← pow_mul, ← prod_cyclotomic_eq_X_pow_sub_one (Nat.mul_pos hc hN)]
    exact dvd_prod_of_mem _ (Nat.mem_divisors.2 ⟨dvd_mul_left N c, (Nat.mul_pos hc hN).ne'⟩)
  have h2 : IsCoprime (cyclotomic N ℚ) (X ^ c - 1) := by
    rw [← prod_cyclotomic_eq_X_pow_sub_one hc]
    exact IsCoprime.prod_right fun d hd =>
      cyclotomic.isCoprime_rat (Nat.ne_of_gt ((Nat.divisor_le hd).trans_lt hcN))
  exact h2.dvd_of_dvd_mul_right h1

theorem cyclotomic_dvd_geom_sum_int {N c : ℕ} (hc : 0 < c) (hcN : c < N) :
    cyclotomic N ℤ ∣ ∑ t ∈ range N, (X ^ c) ^ t := by
  rw [← map_dvd_map (Int.castRingHom ℚ) Int.cast_injective (cyclotomic.monic N ℤ),
    map_cyclotomic_int]
  simpa [Polynomial.map_sum] using cyclotomic_dvd_geom_sum_rat (N := N) hc hcN

variable (S : Type*) [CommRing S] (N : ℕ)

theorem isPrincipalRootOfUnity_root :
    IsPrincipalRootOfUnity (AdjoinRoot.root (cyclotomic N S)) N := by
  refine ⟨?_, fun c hc hcN => ?_⟩
  · rw [← sub_eq_zero, ← AdjoinRoot.mk_X, ← map_pow, ← map_one (AdjoinRoot.mk _), ← map_sub,
      AdjoinRoot.mk_eq_zero]
    exact cyclotomic.dvd_X_pow_sub_one N S
  · have h : cyclotomic N S ∣ ∑ t ∈ range N, (X ^ c) ^ t := by
      rw [← map_cyclotomic_int]
      simpa [Polynomial.map_sum] using
        Polynomial.map_dvd (Int.castRingHom S) (cyclotomic_dvd_geom_sum_int hc hcN)
    simpa [map_sum, map_pow, AdjoinRoot.mk_X] using AdjoinRoot.mk_eq_zero.2 h

theorem free_adjoinRoot_cyclotomic : Module.Free S (AdjoinRoot (cyclotomic N S)) :=
  (cyclotomic.monic N S).free_adjoinRoot

theorem finite_adjoinRoot_cyclotomic : Module.Finite S (AdjoinRoot (cyclotomic N S)) :=
  (cyclotomic.monic N S).finite_adjoinRoot

theorem finite_type_adjoinRoot_cyclotomic [Finite S] : Finite (AdjoinRoot (cyclotomic N S)) :=
  have := finite_adjoinRoot_cyclotomic S N
  Module.finite_of_finite S

theorem nontrivial_adjoinRoot_cyclotomic [Nontrivial S] (hN : 0 < N) :
    Nontrivial (AdjoinRoot (cyclotomic N S)) := by
  have hd : 0 < (cyclotomic N S).natDegree := by
    rw [natDegree_cyclotomic]
    exact Nat.totient_pos.2 hN
  exact nontrivial_of_ne _ _ ((AdjoinRoot.powerBasisAux' (cyclotomic.monic N S)).ne_zero ⟨0, hd⟩)

theorem isUnit_natCast_adjoinRoot {N : ℕ} (hN : IsUnit (N : S)) (g : S[X]) :
    IsUnit (N : AdjoinRoot g) := by
  simpa using hN.map (algebraMap S (AdjoinRoot g))

end B0160
