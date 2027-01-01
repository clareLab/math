module

public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
public import Mathlib.RingTheory.DedekindDomain.Factorization

@[expose] public section

namespace B0200

open IsDedekindDomain HeightOneSpectrum WithZero
open scoped WithZero

variable {R : Type*} [CommRing R] [IsDedekindDomain R] (p : HeightOneSpectrum R)

noncomputable def exponentAt (I : Ideal R) : ℕ :=
  (Associates.mk p.asIdeal).count (Associates.mk I).factors

theorem maxPowDividing_eq (I : Ideal R) : p.maxPowDividing I = p.asIdeal ^ exponentAt p I :=
  rfl

theorem exponentAt_mul {I J : Ideal R} (hI : I ≠ ⊥) (hJ : J ≠ ⊥) :
    exponentAt p (I * J) = exponentAt p I + exponentAt p J := by
  unfold exponentAt
  rw [← Associates.mk_mul_mk, Associates.count_mul (Associates.mk_ne_zero.mpr hI)
    (Associates.mk_ne_zero.mpr hJ) p.associates_irreducible]

theorem exponentAt_pow {I : Ideal R} (hI : I ≠ ⊥) (n : ℕ) :
    exponentAt p (I ^ n) = n * exponentAt p I := by
  unfold exponentAt
  rw [Associates.mk_pow, Associates.count_pow (Associates.mk_ne_zero.mpr hI)
    p.associates_irreducible]

theorem pow_dvd_iff {I : Ideal R} (hI : I ≠ ⊥) (k : ℕ) :
    p.asIdeal ^ k ∣ I ↔ k ≤ exponentAt p I := by
  rw [← Associates.mk_le_mk_iff_dvd, Associates.mk_pow]
  exact Associates.prime_pow_dvd_iff_le (Associates.mk_ne_zero.mpr hI) p.associates_irreducible

theorem exponentAt_eq_zero {I : Ideal R} (hI : I ≠ ⊥) (h : ¬ I ≤ p.asIdeal) :
    exponentAt p I = 0 := by
  by_contra hc
  apply h
  have hd := (pow_dvd_iff p hI 1).mpr (Nat.one_le_iff_ne_zero.mpr hc)
  rw [pow_one] at hd
  exact Ideal.le_of_dvd hd

theorem exponentAt_top : exponentAt p (⊤ : Ideal R) = 0 :=
  exponentAt_eq_zero p (by simp) fun h => p.isPrime.ne_top (top_le_iff.mp h)

theorem intValuation_eq {r : R} (hr : r ≠ 0) :
    p.intValuation r = exp (-(exponentAt p (Ideal.span {r}) : ℤ)) :=
  intValuation_if_neg p hr

theorem exists_mul_mem {F : Type*} [Field F] [Algebra R F] [IsFractionRing R F] {r : F}
    (hr : p.valuation F r ≤ 1) :
    ∃ s : R, s ∉ p.asIdeal ∧ ∃ q : R, algebraMap R F q = algebraMap R F s * r := by
  obtain ⟨α, δ, hδ, rfl⟩ := IsFractionRing.div_surjective (A := R) r
  have hδ0 : δ ≠ 0 := nonZeroDivisors.ne_zero hδ
  by_cases hα : α = 0
  · exact ⟨1, fun h => p.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h), 0, by simp [hα]⟩
  have hsδ : Ideal.span {δ} ≠ ⊥ := by simpa using hδ0
  have hsα : Ideal.span {α} ≠ ⊥ := by simpa using hα
  rw [map_div₀, valuation_of_algebraMap, valuation_of_algebraMap, intValuation_eq p hα,
    intValuation_eq p hδ0, div_le_one₀ (by simp), exp_le_exp, neg_le_neg_iff,
    Nat.cast_le] at hr
  obtain ⟨k, hk⟩ : ∃ k, exponentAt p (Ideal.span {δ}) = k := ⟨_, rfl⟩
  rw [hk] at hr
  obtain ⟨M, hM⟩ := (pow_dvd_iff p hsδ k).mpr hk.ge
  have hMp : ¬ M ≤ p.asIdeal := by
    intro hle
    have hd : p.asIdeal ^ (k + 1) ∣ Ideal.span {δ} := by
      rw [hM, pow_succ]
      exact mul_dvd_mul_left _ (Ideal.dvd_iff_le.mpr hle)
    have := (pow_dvd_iff p hsδ _).mp hd
    omega
  obtain ⟨s, hsM, hsp⟩ := Set.not_subset.mp hMp
  have hαk : α ∈ p.asIdeal ^ k :=
    (Ideal.span_singleton_le_iff_mem _).mp (Ideal.le_of_dvd ((pow_dvd_iff p hsα _).mpr hr))
  have hm : s * α ∈ Ideal.span {δ} := by
    rw [hM, mul_comm]
    exact Ideal.mul_mem_mul hsM hαk
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.mp hm
  refine ⟨s, hsp, q, ?_⟩
  have hδ' : algebraMap R F δ ≠ 0 := by
    simpa using (IsFractionRing.injective R F).ne hδ0
  rw [mul_div_assoc', eq_div_iff hδ', ← map_mul, ← map_mul, hq]

end B0200
