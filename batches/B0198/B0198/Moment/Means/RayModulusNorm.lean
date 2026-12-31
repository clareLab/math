module

public import B0198.Arithmetic.PrincipalDivisors
public import Mathlib.RingTheory.Ideal.Norm.RelNorm
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Domain

@[expose] public section

noncomputable section

namespace B0198.Moment.Means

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

theorem prod_dvd_of_le (Z : Finset (PrimeIdeal T)) (e : PrimeIdeal T → ℕ) (J : Ideal (𝓞 T))
    (h : ∀ P ∈ Z, P.asIdeal ^ e P ∣ J) : ∏ P ∈ Z, P.asIdeal ^ e P ∣ J := by
  refine Finset.prod_dvd_of_coprime (fun P _ Q _ hPQ => ?_) h
  show IsCoprime (P.asIdeal ^ e P) (Q.asIdeal ^ e Q)
  have hne : P.asIdeal ≠ Q.asIdeal := fun h' => hPQ (IsDedekindDomain.HeightOneSpectrum.ext h')
  exact (Ideal.isCoprime_iff_sup_eq.mpr
    (Ideal.IsMaximal.coprime_of_ne P.isMaximal Q.isMaximal hne)).pow

theorem pow_ord_two_dvd (P : PrimeIdeal T) :
    P.asIdeal ^ (ord P (Units.mk0 2 (by simp))).toNat ∣ Ideal.span {(2 : 𝓞 T)} := by
  have h2 : (2 : 𝓞 T) ≠ 0 := two_ne_zero
  have hu : Units.mk0 (2 : T) (by simp) =
      Units.mk0 (algebraMap (𝓞 T) T 2) (by simp) := Units.ext (map_ofNat _ 2).symm
  rw [hu, ord_integral P 2 h2, Int.toNat_natCast]
  exact pow_multiplicity_dvd _ _

theorem rayModulus_eq (Z : Finset (PrimeIdeal T)) :
    rayModulus Z = (∏ P ∈ Z, P.asIdeal ^ (ord P (Units.mk0 2 (by simp))).toNat) ^ 2 *
      ∏ P ∈ Z, P.asIdeal := by
  rw [rayModulus, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun P _ => ?_
  rw [← pow_mul, pow_succ, mul_comm 2]

theorem absNorm_le_of_dvd {I J : Ideal (𝓞 T)} (h : I ∣ J) (hJ : J ≠ ⊥) :
    Ideal.absNorm I ≤ Ideal.absNorm J :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero fun h0 => hJ (Ideal.absNorm_eq_zero_iff.mp h0))
    (map_dvd Ideal.absNorm h)

open scoped Classical in
variable (F) in
theorem rayModulus_norm_le (S : Finset (PrimeIdeal F)) :
    ∃ C : ℝ, ∀ (T : Type) [Field T] [NumberField T] [Algebra F T] (p : PrimeIdeal F)
      (Z : Finset (PrimeIdeal T)),
      (∀ P ∈ Z, ∃ p₀ ∈ insert p S, P.asIdeal.LiesOver p₀.asIdeal) →
      (Ideal.absNorm (rayModulus Z) : ℝ) ≤ (C * primeNorm p) ^ Module.finrank F T := by
  refine ⟨(Ideal.absNorm (Ideal.span {(2 : 𝓞 F)}) : ℝ) ^ 2 *
    ∏ p₀ ∈ S, (Ideal.absNorm p₀.asIdeal : ℝ), fun T _ _ _ p Z hZ => ?_⟩
  set n := Module.finrank F T
  obtain ⟨I₀, hI₀def⟩ : ∃ I : Ideal (𝓞 F), I = p.asIdeal * ∏ p₀ ∈ S, p₀.asIdeal := ⟨_, rfl⟩
  have hI₀ : I₀ ≠ ⊥ := by
    rw [hI₀def]
    exact mul_ne_zero p.ne_bot (Finset.prod_ne_zero_iff.mpr fun p₀ _ => p₀.ne_bot)
  have h2 : Ideal.span {(2 : 𝓞 F)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact two_ne_zero
  have hmap2 : (Ideal.span {(2 : 𝓞 F)}).map (algebraMap (𝓞 F) (𝓞 T)) =
      Ideal.span {(2 : 𝓞 T)} := by
    rw [Ideal.map_span, Set.image_singleton, map_ofNat]
  have hne : ∀ I : Ideal (𝓞 F), I ≠ ⊥ → I.map (algebraMap (𝓞 F) (𝓞 T)) ≠ ⊥ := by
    intro I hI h0
    have h := absNorm_map_ringOfIntegers (T := T) I
    rw [h0, Ideal.absNorm_bot] at h
    exact hI (Ideal.absNorm_eq_zero_iff.mp (pow_eq_zero_iff'.mp h.symm).1)
  have hA : ∏ P ∈ Z, P.asIdeal ^ (ord P (Units.mk0 2 (by simp))).toNat ∣
      (Ideal.span {(2 : 𝓞 F)}).map (algebraMap (𝓞 F) (𝓞 T)) := by
    rw [hmap2]
    exact prod_dvd_of_le Z _ _ fun P _ => pow_ord_two_dvd P
  have hB : ∏ P ∈ Z, P.asIdeal ^ 1 ∣ I₀.map (algebraMap (𝓞 F) (𝓞 T)) := by
    refine prod_dvd_of_le Z (fun _ => 1) _ fun P hP => ?_
    rw [pow_one, Ideal.dvd_iff_le, Ideal.map_le_iff_le_comap]
    obtain ⟨p₀, hp₀, hl⟩ := hZ P hP
    have hc : P.asIdeal.comap (algebraMap (𝓞 F) (𝓞 T)) = p₀.asIdeal := hl.over.symm
    rw [hc, hI₀def]
    rcases Finset.mem_insert.mp hp₀ with h | hS
    · rw [h]
      exact Ideal.mul_le_inf.trans inf_le_left
    · exact Ideal.mul_le_inf.trans (inf_le_right.trans (Ideal.prod_le_inf.trans (Finset.inf_le hS)))
  simp only [pow_one] at hB
  have hnA := absNorm_le_of_dvd hA (hne _ h2)
  have hnB := absNorm_le_of_dvd hB (hne _ hI₀)
  rw [absNorm_map_ringOfIntegers] at hnA hnB
  have hI₀n : (Ideal.absNorm I₀ : ℝ) = primeNorm p * ∏ p₀ ∈ S, (Ideal.absNorm p₀.asIdeal : ℝ) := by
    rw [hI₀def]
    simp only [map_mul, map_prod, Nat.cast_mul, Nat.cast_prod, primeNorm]
  rw [rayModulus_eq, map_mul, map_pow, Nat.cast_mul, Nat.cast_pow]
  calc (Ideal.absNorm (∏ P ∈ Z, P.asIdeal ^ (ord P (Units.mk0 2 (by simp))).toNat) : ℝ) ^ 2 *
        (Ideal.absNorm (∏ P ∈ Z, P.asIdeal) : ℝ)
      ≤ ((Ideal.absNorm (Ideal.span {(2 : 𝓞 F)}) ^ n : ℕ) : ℝ) ^ 2 *
          ((Ideal.absNorm I₀ ^ n : ℕ) : ℝ) := by
        gcongr
    _ = _ := by
        rw [Nat.cast_pow, Nat.cast_pow, hI₀n]
        ring

end B0198.Moment.Means
