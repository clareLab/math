module

public import B0198.Arithmetic.PrincipalDivisors
public import Mathlib.RingTheory.Ideal.Norm.RelNorm
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Domain

@[expose] public section

noncomputable section

namespace B0199.Moment.Means

open B0198.Arithmetic NumberField

variable {F T : Type} [Field F] [NumberField F] [Field T] [NumberField T] [Algebra F T]

theorem finrank_ringOfIntegers : Module.finrank (𝓞 F) (𝓞 T) = Module.finrank F T := by
  have : IsLocalization (Algebra.algebraMapSubmonoid (𝓞 F) (nonZeroDivisors ℤ)) F :=
    IsIntegralClosure.isLocalization ℤ ℚ F (𝓞 F)
  have h1 := Module.finrank_mul_finrank_of_isFractionRing_isLocalization ℤ (𝓞 F) F (𝓞 T)
  rw [RingOfIntegers.rank, RingOfIntegers.rank, ← Module.finrank_mul_finrank ℚ F T] at h1
  exact Nat.eq_of_mul_eq_mul_left Module.finrank_pos h1

theorem absNorm_map_ringOfIntegers (I : Ideal (𝓞 F)) :
    Ideal.absNorm (I.map (algebraMap (𝓞 F) (𝓞 T))) = Ideal.absNorm I ^ Module.finrank F T := by
  have : Module.Finite (𝓞 F) (𝓞 T) := Module.Finite.of_restrictScalars_finite ℤ (𝓞 F) (𝓞 T)
  rw [Ideal.absNorm_algebraMap, finrank_ringOfIntegers]

omit [Algebra F T] in
theorem prod_dvd_of_le (Z : Finset (PrimeIdeal T)) (e : PrimeIdeal T → ℕ) (J : Ideal (𝓞 T))
    (h : ∀ P ∈ Z, P.asIdeal ^ e P ∣ J) : ∏ P ∈ Z, P.asIdeal ^ e P ∣ J := by
  refine Finset.prod_dvd_of_coprime (fun P _ Q _ hPQ => ?_) h
  show IsCoprime (P.asIdeal ^ e P) (Q.asIdeal ^ e Q)
  have hne : P.asIdeal ≠ Q.asIdeal := fun h' => hPQ (IsDedekindDomain.HeightOneSpectrum.ext h')
  exact (Ideal.isCoprime_iff_sup_eq.mpr
    (Ideal.IsMaximal.coprime_of_ne P.isMaximal Q.isMaximal hne)).pow

omit [Algebra F T] in
theorem pow_ord_dvd (p : ℕ) (hp : p ≠ 0) (P : PrimeIdeal T) :
    P.asIdeal ^ (ord P (Units.mk0 (p : T) (Nat.cast_ne_zero.mpr hp))).toNat ∣
      Ideal.span {(p : 𝓞 T)} := by
  have h2 : (p : 𝓞 T) ≠ 0 := Nat.cast_ne_zero.mpr hp
  have hu : Units.mk0 (p : T) (Nat.cast_ne_zero.mpr hp) =
      Units.mk0 (algebraMap (𝓞 T) T p) (by simpa using h2) := Units.ext (map_natCast _ p).symm
  rw [hu, ord_integral P p h2, Int.toNat_natCast]
  exact pow_multiplicity_dvd _ _

omit [Algebra F T] in
theorem absNorm_le_of_dvd {I J : Ideal (𝓞 T)} (h : I ∣ J) (hJ : J ≠ ⊥) :
    Ideal.absNorm I ≤ Ideal.absNorm J :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero fun h0 => hJ (Ideal.absNorm_eq_zero_iff.mp h0))
    (map_dvd Ideal.absNorm h)

theorem div_pred_le (p o : ℕ) (hp : 2 ≤ p) : p * o / (p - 1) ≤ o * 2 := by
  apply Nat.div_le_of_le_mul
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩
  rw [show q + 2 - 1 = q + 1 by omega]
  nlinarith

omit [Algebra F T] in
theorem modulus_dvd (p : ℕ) (hp : 2 ≤ p) (Z : Finset (PrimeIdeal T)) :
    ∏ w ∈ Z, w.asIdeal ^ (p * (ord w (Units.mk0 (p : T)
      (Nat.cast_ne_zero.mpr (by omega)))).toNat / (p - 1) + 1) ∣
    (∏ w ∈ Z, w.asIdeal ^ (ord w (Units.mk0 (p : T) (Nat.cast_ne_zero.mpr (by omega)))).toNat) ^
      2 * ∏ w ∈ Z, w.asIdeal := by
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun w _ => ?_
  rw [← pow_mul, ← pow_succ]
  refine pow_dvd_pow _ ?_
  have h1 := div_pred_le p (ord w (Units.mk0 (p : T) (Nat.cast_ne_zero.mpr (by omega)))).toNat hp
  omega

open scoped Classical in
variable (F) in
theorem modulus_norm_le (p : ℕ) (hp : 2 ≤ p) (S : Finset (PrimeIdeal F)) :
    ∃ C : ℝ, ∀ (T : Type) [Field T] [NumberField T] [Algebra F T] (q : PrimeIdeal F)
      (Z : Finset (PrimeIdeal T)),
      (∀ P ∈ Z, ∃ q₀ ∈ insert q S, P.asIdeal.LiesOver q₀.asIdeal) →
      (Ideal.absNorm (∏ w ∈ Z, w.asIdeal ^ (p * (ord w (Units.mk0 (p : T)
        (Nat.cast_ne_zero.mpr (by omega)))).toNat / (p - 1) + 1)) : ℝ) ≤
        (C * primeNorm q) ^ Module.finrank F T := by
  refine ⟨(Ideal.absNorm (Ideal.span {(p : 𝓞 F)}) : ℝ) ^ 2 *
    ∏ q₀ ∈ S, (Ideal.absNorm q₀.asIdeal : ℝ), fun T _ _ _ q Z hZ => ?_⟩
  set n := Module.finrank F T
  have hp0 : p ≠ 0 := by omega
  obtain ⟨I₀, hI₀def⟩ : ∃ I : Ideal (𝓞 F), I = q.asIdeal * ∏ q₀ ∈ S, q₀.asIdeal := ⟨_, rfl⟩
  have hI₀ : I₀ ≠ ⊥ := by
    rw [hI₀def]
    exact mul_ne_zero q.ne_bot (Finset.prod_ne_zero_iff.mpr fun q₀ _ => q₀.ne_bot)
  have h2 : Ideal.span {(p : 𝓞 F)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.mpr hp0
  have hmap2 : (Ideal.span {(p : 𝓞 F)}).map (algebraMap (𝓞 F) (𝓞 T)) =
      Ideal.span {(p : 𝓞 T)} := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  have hne : ∀ I : Ideal (𝓞 F), I ≠ ⊥ → I.map (algebraMap (𝓞 F) (𝓞 T)) ≠ ⊥ := by
    intro I hI h0
    have h := absNorm_map_ringOfIntegers (T := T) I
    rw [h0, Ideal.absNorm_bot] at h
    exact hI (Ideal.absNorm_eq_zero_iff.mp (pow_eq_zero_iff'.mp h.symm).1)
  have hA : ∏ P ∈ Z, P.asIdeal ^ (ord P (Units.mk0 (p : T) (Nat.cast_ne_zero.mpr hp0))).toNat ∣
      (Ideal.span {(p : 𝓞 F)}).map (algebraMap (𝓞 F) (𝓞 T)) := by
    rw [hmap2]
    exact prod_dvd_of_le Z _ _ fun P _ => pow_ord_dvd p hp0 P
  have hB : ∏ P ∈ Z, P.asIdeal ^ 1 ∣ I₀.map (algebraMap (𝓞 F) (𝓞 T)) := by
    refine prod_dvd_of_le Z (fun _ => 1) _ fun P hP => ?_
    rw [pow_one, Ideal.dvd_iff_le, Ideal.map_le_iff_le_comap]
    obtain ⟨q₀, hq₀, hl⟩ := hZ P hP
    have hc : P.asIdeal.comap (algebraMap (𝓞 F) (𝓞 T)) = q₀.asIdeal := hl.over.symm
    rw [hc, hI₀def]
    rcases Finset.mem_insert.mp hq₀ with h | hS
    · rw [h]
      exact Ideal.mul_le_inf.trans inf_le_left
    · exact Ideal.mul_le_inf.trans (inf_le_right.trans (Ideal.prod_le_inf.trans (Finset.inf_le hS)))
  simp only [pow_one] at hB
  have hnA := absNorm_le_of_dvd hA (hne _ h2)
  have hnB := absNorm_le_of_dvd hB (hne _ hI₀)
  rw [absNorm_map_ringOfIntegers] at hnA hnB
  have hI₀n : (Ideal.absNorm I₀ : ℝ) = primeNorm q * ∏ q₀ ∈ S, (Ideal.absNorm q₀.asIdeal : ℝ) := by
    rw [hI₀def]
    simp only [map_mul, map_prod, Nat.cast_mul, Nat.cast_prod, primeNorm]
  have hM : (∏ w ∈ Z, w.asIdeal ^ (ord w (Units.mk0 (p : T) (Nat.cast_ne_zero.mpr hp0))).toNat) ^
      2 * ∏ w ∈ Z, w.asIdeal ≠ ⊥ := by
    refine mul_ne_zero (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun w _ =>
      pow_ne_zero _ w.ne_bot)) (Finset.prod_ne_zero_iff.mpr fun w _ => w.ne_bot)
  have hdiv := absNorm_le_of_dvd (modulus_dvd p hp Z) hM
  rw [map_mul, map_pow] at hdiv
  calc (Ideal.absNorm (∏ w ∈ Z, w.asIdeal ^ (p * (ord w (Units.mk0 (p : T)
        (Nat.cast_ne_zero.mpr (by omega)))).toNat / (p - 1) + 1)) : ℝ)
      ≤ (Ideal.absNorm (∏ P ∈ Z, P.asIdeal ^
          (ord P (Units.mk0 (p : T) (Nat.cast_ne_zero.mpr hp0))).toNat) : ℝ) ^ 2 *
        (Ideal.absNorm (∏ P ∈ Z, P.asIdeal) : ℝ) := by
        exact_mod_cast hdiv
    _ ≤ ((Ideal.absNorm (Ideal.span {(p : 𝓞 F)}) ^ n : ℕ) : ℝ) ^ 2 *
          ((Ideal.absNorm I₀ ^ n : ℕ) : ℝ) := by
        gcongr
    _ = _ := by
        rw [Nat.cast_pow, Nat.cast_pow, hI₀n]
        ring

end B0199.Moment.Means
