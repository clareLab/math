module

public import B0199.Moment.Means.ModulusNorm
public import B0199.Moment.Arith.Conditions
public import B0198.RamifiedCharacters.Arithmetic.UnramifiedCohomologyBound

@[expose] public section

noncomputable section

namespace B0199.Moment.Means

open B0198.Arithmetic NumberField

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem one_le_primeNorm (q : PrimeIdeal F) : 1 ≤ primeNorm q := by
  unfold primeNorm
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr fun h => q.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)

variable (E) in
def primesOver (U : Finset (PrimeIdeal F)) : Finset (PrimeIdeal E) :=
  (B0198.RamifiedCharacters.finite_primes_above (E := E) U).toFinset

theorem mem_primesOver {U : Finset (PrimeIdeal F)} {P : PrimeIdeal E} :
    P ∈ primesOver E U ↔ ∃ q ∈ U, P.asIdeal.LiesOver q.asIdeal := by
  unfold primesOver
  rw [Set.Finite.mem_toFinset]
  rfl

def primeUnder (P : PrimeIdeal E) : PrimeIdeal F :=
  ⟨P.asIdeal.under (𝓞 F), inferInstance, Ideal.IsIntegral.under_ne_bot _ P.ne_bot⟩

theorem liesOver_primeUnder (P : PrimeIdeal E) :
    P.asIdeal.LiesOver (primeUnder (F := F) P).asIdeal := ⟨rfl⟩

theorem eq_primeUnder {P : PrimeIdeal E} {q : PrimeIdeal F} (h : P.asIdeal.LiesOver q.asIdeal) :
    q = primeUnder P :=
  IsDedekindDomain.HeightOneSpectrum.ext h.over

theorem primeUnder_not_mem {U : Finset (PrimeIdeal F)} {P : PrimeIdeal E}
    (hP : P ∉ primesOver E U) : primeUnder (F := F) P ∉ U :=
  fun h => hP (mem_primesOver.mpr ⟨_, h, liesOver_primeUnder P⟩)

theorem natCast_mem_primeUnder {P : PrimeIdeal E} {p : ℕ} (h : (p : 𝓞 E) ∈ P.asIdeal) :
    (p : 𝓞 F) ∈ (primeUnder (F := F) P).asIdeal := by
  change (p : 𝓞 F) ∈ P.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E))
  rw [Ideal.mem_comap, map_natCast]
  exact h

open scoped Classical in
theorem modulus_norm_le_set (p : ℕ) [Fact p.Prime] (U : Finset (PrimeIdeal F))
    (Z : Finset (PrimeIdeal E)) (hZ : ∀ P ∈ Z, ∃ q₀ ∈ U, P.asIdeal.LiesOver q₀.asIdeal) :
    (Ideal.absNorm (Arith.rayModulusP p Z) : ℝ) ≤
      ((Ideal.absNorm (Ideal.span {(p : 𝓞 F)}) : ℝ) ^ 2 *
        ∏ q₀ ∈ U, (Ideal.absNorm q₀.asIdeal : ℝ)) ^ Module.finrank F E := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  set n := Module.finrank F E
  have hp0 : p ≠ 0 := by omega
  obtain ⟨I₀, hI₀def⟩ : ∃ I : Ideal (𝓞 F), I = ∏ q₀ ∈ U, q₀.asIdeal := ⟨_, rfl⟩
  have hI₀ : I₀ ≠ ⊥ := by
    rw [hI₀def]
    exact Finset.prod_ne_zero_iff.mpr fun q₀ _ => q₀.ne_bot
  have h2 : Ideal.span {(p : 𝓞 F)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.mpr hp0
  have hmap2 : (Ideal.span {(p : 𝓞 F)}).map (algebraMap (𝓞 F) (𝓞 E)) =
      Ideal.span {(p : 𝓞 E)} := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  have hne : ∀ I : Ideal (𝓞 F), I ≠ ⊥ → I.map (algebraMap (𝓞 F) (𝓞 E)) ≠ ⊥ := by
    intro I hI h0
    have h := absNorm_map_ringOfIntegers (T := E) I
    rw [h0, Ideal.absNorm_bot] at h
    exact hI (Ideal.absNorm_eq_zero_iff.mp (pow_eq_zero_iff'.mp h.symm).1)
  have hA : ∏ P ∈ Z, P.asIdeal ^ (ord P (Units.mk0 (p : E) (Nat.cast_ne_zero.mpr hp0))).toNat ∣
      (Ideal.span {(p : 𝓞 F)}).map (algebraMap (𝓞 F) (𝓞 E)) := by
    rw [hmap2]
    exact prod_dvd_of_le Z _ _ fun P _ => pow_ord_dvd p hp0 P
  have hB : ∏ P ∈ Z, P.asIdeal ^ 1 ∣ I₀.map (algebraMap (𝓞 F) (𝓞 E)) := by
    refine prod_dvd_of_le Z (fun _ => 1) _ fun P hP => ?_
    rw [pow_one, Ideal.dvd_iff_le, Ideal.map_le_iff_le_comap]
    obtain ⟨q₀, hq₀, hl⟩ := hZ P hP
    have hc : P.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)) = q₀.asIdeal := hl.over.symm
    rw [hc, hI₀def]
    exact Ideal.prod_le_inf.trans (Finset.inf_le hq₀)
  simp only [pow_one] at hB
  have hnA := absNorm_le_of_dvd hA (hne _ h2)
  have hnB := absNorm_le_of_dvd hB (hne _ hI₀)
  rw [absNorm_map_ringOfIntegers] at hnA hnB
  have hI₀n : (Ideal.absNorm I₀ : ℝ) = ∏ q₀ ∈ U, (Ideal.absNorm q₀.asIdeal : ℝ) := by
    rw [hI₀def]
    simp only [map_prod, Nat.cast_prod]
  have hM : (∏ w ∈ Z, w.asIdeal ^ (ord w (Units.mk0 (p : E) (Nat.cast_ne_zero.mpr hp0))).toNat) ^
      2 * ∏ w ∈ Z, w.asIdeal ≠ ⊥ := by
    refine mul_ne_zero (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun w _ =>
      pow_ne_zero _ w.ne_bot)) (Finset.prod_ne_zero_iff.mpr fun w _ => w.ne_bot)
  have hdiv := absNorm_le_of_dvd (modulus_dvd p hp Z) hM
  rw [map_mul, map_pow] at hdiv
  calc (Ideal.absNorm (Arith.rayModulusP p Z) : ℝ)
      ≤ (Ideal.absNorm (∏ P ∈ Z, P.asIdeal ^
          (ord P (Units.mk0 (p : E) (Nat.cast_ne_zero.mpr hp0))).toNat) : ℝ) ^ 2 *
        (Ideal.absNorm (∏ P ∈ Z, P.asIdeal) : ℝ) := by
        exact_mod_cast hdiv
    _ ≤ ((Ideal.absNorm (Ideal.span {(p : 𝓞 F)}) ^ n : ℕ) : ℝ) ^ 2 *
          ((Ideal.absNorm I₀ ^ n : ℕ) : ℝ) := by
        gcongr
    _ = _ := by
        rw [Nat.cast_pow, Nat.cast_pow, hI₀n]
        ring

open scoped Classical in
theorem rowModulus_le (p : ℕ) [Fact p.Prime] (S M : Finset (PrimeIdeal F))
    (Z : Finset (PrimeIdeal E)) (hZ : ∀ P ∈ Z, ∃ q₀ ∈ S ∪ M, P.asIdeal.LiesOver q₀.asIdeal)
    {A : ℝ} (hA : 2 ≤ A)
    (hS : (Ideal.absNorm (Ideal.span {(p : 𝓞 F)}) : ℝ) ^ 2 * ∏ q ∈ S, primeNorm q ≤ A)
    (hM : ∀ q ∈ M, primeNorm q ≤ 2 * A) {k n : ℕ} (hk : M.card ≤ k)
    (hn : Module.finrank F E ≤ n) :
    (Ideal.absNorm (Arith.rayModulusP p Z) : ℝ) ≤ A ^ ((n * (1 + 2 * k) : ℕ) : ℝ) := by
  refine (modulus_norm_le_set p (S ∪ M) Z hZ).trans ?_
  have h1 : ∀ q : PrimeIdeal F, 1 ≤ primeNorm q := one_le_primeNorm
  have hprod : ∏ q ∈ S ∪ M, primeNorm q ≤ (∏ q ∈ S, primeNorm q) * ∏ q ∈ M, primeNorm q := by
    rw [← Finset.prod_union_inter]
    exact le_mul_of_one_le_right (Finset.prod_nonneg fun q _ => zero_le_one.trans (h1 q))
      (Finset.one_le_prod₀ fun q _ => h1 q)
  have hMp : ∏ q ∈ M, primeNorm q ≤ A ^ (2 * k) := by
    calc ∏ q ∈ M, primeNorm q ≤ (2 * A) ^ M.card := by
          rw [← Finset.prod_const]
          exact Finset.prod_le_prod₀ (fun q _ => zero_le_one.trans (h1 q)) hM
      _ ≤ (2 * A) ^ k := pow_le_pow_right₀ (by linarith) hk
      _ ≤ (A ^ 2) ^ k := pow_le_pow_left₀ (by linarith) (by nlinarith) k
      _ = A ^ (2 * k) := by rw [← pow_mul]
  have h2n : (0 : ℝ) ≤ (Ideal.absNorm (Ideal.span {(p : 𝓞 F)}) : ℝ) ^ 2 := by positivity
  have hbase : (Ideal.absNorm (Ideal.span {(p : 𝓞 F)}) : ℝ) ^ 2 *
      ∏ q₀ ∈ S ∪ M, (Ideal.absNorm q₀.asIdeal : ℝ) ≤ A ^ (1 + 2 * k) := by
    change _ * ∏ q₀ ∈ S ∪ M, primeNorm q₀ ≤ _
    calc _ ≤ (Ideal.absNorm (Ideal.span {(p : 𝓞 F)}) : ℝ) ^ 2 *
          ((∏ q ∈ S, primeNorm q) * ∏ q ∈ M, primeNorm q) := mul_le_mul_of_nonneg_left hprod h2n
      _ = ((Ideal.absNorm (Ideal.span {(p : 𝓞 F)}) : ℝ) ^ 2 * ∏ q ∈ S, primeNorm q) *
          ∏ q ∈ M, primeNorm q := by ring
      _ ≤ A * A ^ (2 * k) := mul_le_mul hS hMp
          (Finset.prod_nonneg fun q _ => zero_le_one.trans (h1 q)) (by linarith)
      _ = A ^ (1 + 2 * k) := by rw [pow_add, pow_one]
  have hb0 : 0 ≤ (Ideal.absNorm (Ideal.span {(p : 𝓞 F)}) : ℝ) ^ 2 *
      ∏ q₀ ∈ S ∪ M, (Ideal.absNorm q₀.asIdeal : ℝ) := by positivity
  have hA1 : 1 ≤ A ^ (1 + 2 * k) := one_le_pow₀ (by linarith)
  rw [Real.rpow_natCast]
  calc _ ≤ (A ^ (1 + 2 * k)) ^ Module.finrank F E := pow_le_pow_left₀ hb0 hbase _
    _ ≤ (A ^ (1 + 2 * k)) ^ n := pow_le_pow_right₀ hA1 hn
    _ = A ^ (n * (1 + 2 * k)) := by rw [← pow_mul, mul_comm]

end B0199.Moment.Means
