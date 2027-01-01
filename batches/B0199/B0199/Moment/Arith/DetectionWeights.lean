module

public import B0199.Moment.Arith.BoundaryWeights
public import B0199.Moment.Arith.PowerCharacters
public import B0198.Moment.Arith.SplitPrimes

@[expose] public section

noncomputable section

namespace B0199.Moment.Arith

open B0198.Arithmetic B0198.Twists B0199.Cyclic NumberField Finset
open scoped Classical

section Weights

variable (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [NumberField F]

theorem weight_small_part_le (S t : Finset (PrimeIdeal F)) (Q : Set (PrimeIdeal F)) {H Z : ℝ}
    (hH : 0 ≤ H) :
    ∑ᶠ h ∈ {h : Finset (PrimeIdeal F) | setNorm h ≤ H ∧
        (h.filter fun q => primeNorm q ≤ Z) = t ∧ ∀ q ∈ h, q ∉ Q}, supportWeight p S h ≤
      supportWeight p S t * ∑ᶠ h ∈ {h : Finset (PrimeIdeal F) | setNorm h ≤ H / setNorm t ∧
        (h.filter (· ∈ Q)).card < 1}, supportWeight p S h := by
  have ht0 := setNorm_pos t
  have hH' : 0 ≤ H / setNorm t := div_nonneg hH ht0.le
  rw [finsum_eq_sum_filter (fun h => supportWeight p S h) (fun h => setNorm h ≤ H ∧
      (h.filter fun q => primeNorm q ≤ Z) = t ∧ ∀ q ∈ h, q ∉ Q) hH (fun h hh => hh.1),
    finsum_eq_sum_filter (fun h => supportWeight p S h) (fun h => setNorm h ≤ H / setNorm t ∧
      (h.filter (· ∈ Q)).card < 1) hH' (fun h hh => hh.1)]
  set A := (primesUpTo F H).powerset.filter fun h => setNorm h ≤ H ∧
    (h.filter fun q => primeNorm q ≤ Z) = t ∧ ∀ q ∈ h, q ∉ Q with hA
  set B := (primesUpTo F (H / setNorm t)).powerset.filter fun h => setNorm h ≤ H / setNorm t ∧
    (h.filter (· ∈ Q)).card < 1 with hB
  have hsub : ∀ h ∈ A, t ⊆ h := fun h hh => by
    rw [← (mem_filter.mp hh).2.2.1]
    exact filter_subset _ _
  have hinj : Set.InjOn (fun h => h \ t) (↑A : Set (Finset (PrimeIdeal F))) := by
    intro h₁ h₁A h₂ h₂A he
    have e1 := Finset.sdiff_union_of_subset (hsub h₁ h₁A)
    have e2 := Finset.sdiff_union_of_subset (hsub h₂ h₂A)
    rw [← e1, ← e2]
    exact congrArg (· ∪ t) he
  have hnorm : ∀ h ∈ A, setNorm h = setNorm (h \ t) * setNorm t := fun h hh => by
    unfold setNorm
    rw [Finset.prod_sdiff (hsub h hh)]
  have hw : ∀ h ∈ A, supportWeight p S h = supportWeight p S t * supportWeight p S (h \ t) := by
    intro h hh
    rw [supportWeight_eq_prod, supportWeight_eq_prod, supportWeight_eq_prod,
      ← Finset.prod_sdiff (hsub h hh), mul_comm]
  have himg : A.image (fun h => h \ t) ⊆ B := by
    intro h' hh'
    obtain ⟨h, hA', rfl⟩ := mem_image.mp hh'
    obtain ⟨-, hN, -, hQ⟩ := mem_filter.mp hA'
    have hN' : setNorm (h \ t) ≤ H / setNorm t := by
      rw [le_div_iff₀ ht0, ← hnorm h hA']
      exact hN
    refine mem_filter.mpr ⟨mem_powerset.mpr fun q hq => ?_, hN', ?_⟩
    · exact (mem_primesUpTo hH' q).mpr ((primeNorm_le_setNorm hq).trans hN')
    · have he : (h \ t).filter (· ∈ Q) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro q hq
        exact hQ q (mem_sdiff.mp hq).1
      rw [he, card_empty]
      exact Nat.zero_lt_one
  calc ∑ h ∈ A, supportWeight p S h
      = ∑ h ∈ A, supportWeight p S t * supportWeight p S (h \ t) := sum_congr rfl hw
    _ = supportWeight p S t * ∑ h' ∈ A.image (fun h => h \ t), supportWeight p S h' := by
        rw [sum_image hinj, mul_sum]
    _ ≤ supportWeight p S t * ∑ h' ∈ B, supportWeight p S h' :=
        mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg himg
          fun h _ _ => supportWeight_nonneg p S h) (supportWeight_nonneg p S t)

theorem sum_smallParts_le (S P : Finset (PrimeIdeal F)) (D : ℕ) :
    ∑ t ∈ P.powerset, (D : ℝ) ^ (1 + t.card) * (supportWeight p S t / setNorm t) ≤
      D * (∏ q ∈ P, (1 + allowedWeight p S q / primeNorm q)) ^ D := by
  have hnn : ∀ q, 0 ≤ allowedWeight p S q / primeNorm q := fun q =>
    div_nonneg (allowedWeight_nonneg p S q) (primeNorm_pos q).le
  have e : ∑ t ∈ P.powerset, (D : ℝ) ^ (1 + t.card) * (supportWeight p S t / setNorm t) =
      D * ∏ q ∈ P, (1 + D * (allowedWeight p S q / primeNorm q)) := by
    rw [Finset.prod_one_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [supportWeight_eq_prod, setNorm, ← Finset.prod_div_distrib, Finset.prod_mul_distrib,
      Finset.prod_const, pow_add, pow_one]
    ring
  rw [e]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg D)
  rw [← Finset.prod_pow]
  exact Finset.prod_le_prod₀ (fun q _ => by have := hnn q; positivity)
    (fun q _ => one_add_mul_le_pow (by linarith [hnn q]) D)

theorem finsum_primes_eq_sum (Q : Set (PrimeIdeal F)) (f : PrimeIdeal F → ℝ) {Y : ℝ}
    (hY : 0 ≤ Y) :
    ∑ᶠ q ∈ {q | q ∈ Q ∧ primeNorm q ≤ Y}, f q = ∑ q ∈ (primesUpTo F Y).filter (· ∈ Q), f q := by
  have e : {q | q ∈ Q ∧ primeNorm q ≤ Y} =
      (↑((primesUpTo F Y).filter (· ∈ Q)) : Set (PrimeIdeal F)) := by
    ext q
    rw [Finset.mem_coe, Finset.mem_filter, mem_primesUpTo hY]
    exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
  rw [e, finsum_mem_coe_finset]

end Weights

section Modulus

variable {p : ℕ} [Fact p.Prime] {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L]

theorem ord_natCast_eq_zero {T : Type} [Field T] [NumberField T] (w : PrimeIdeal T)
    (hw : (p : 𝓞 T) ∉ w.asIdeal) :
    ord w (Units.mk0 (p : T) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) = 0 := by
  have he := ord_valuation w (Units.mk0 (p : T) (Nat.cast_ne_zero.mpr
    (Fact.out : p.Prime).ne_zero))
  have h1 : w.valuation T (algebraMap (𝓞 T) T (p : 𝓞 T)) = 1 :=
    (IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem (K := T) w).mpr hw
  rw [map_natCast] at h1
  rw [Units.val_mk0, h1, ← WithZero.exp_zero, WithZero.exp_inj] at he
  omega

theorem absNorm_rayModulusP_of_coprime {T : Type} [Field T] [NumberField T]
    (A : Finset (PrimeIdeal T)) (hA : ∀ w ∈ A, (p : 𝓞 T) ∉ w.asIdeal) :
    Ideal.absNorm (rayModulusP p A) = ∏ w ∈ A, Ideal.absNorm w.asIdeal := by
  unfold rayModulusP
  rw [map_prod]
  refine Finset.prod_congr rfl fun w hw => ?_
  rw [ord_natCast_eq_zero w (hA w hw)]
  simp

theorem log_absNorm_rayModulusP_le (K : IntermediateField F L) [NumberField K] [IsGalois F K]
    (S t : Finset (PrimeIdeal F)) (hS : ∀ q : PrimeIdeal F, (p : 𝓞 F) ∈ q.asIdeal → q ∈ S)
    (hd : ∀ q ∈ t, q ∉ S) (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ q ∈ t, Real.log (primeNorm q) ≤ B) :
    Real.log (Ideal.absNorm (rayModulusP p (B0198.Moment.Arith.primesAbove K (S ∪ t))) : ℝ) ≤
      Real.log (Ideal.absNorm (rayModulusP p (B0198.Moment.Arith.primesAbove K S)) : ℝ) +
        ((Module.finrank F K * t.card : ℕ) : ℝ) * (Module.finrank F K * B) := by
  have hdisj : Disjoint (B0198.Moment.Arith.primesAbove K S)
      (B0198.Moment.Arith.primesAbove K t) := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    rw [B0198.Moment.Arith.mem_primesAbove] at h1 h2
    exact hd _ h2 h1
  have hcop : ∀ w ∈ B0198.Moment.Arith.primesAbove K t, (p : 𝓞 K) ∉ w.asIdeal := by
    intro w hw hpw
    rw [B0198.Moment.Arith.mem_primesAbove] at hw
    apply hd _ hw
    apply hS
    change (p : 𝓞 F) ∈ w.asIdeal.under (𝓞 F)
    rw [Ideal.under_def, Ideal.mem_comap, map_natCast]
    exact hpw
  have hne : ∀ A : Finset (PrimeIdeal K), (Ideal.absNorm (rayModulusP p A) : ℝ) ≠ 0 := fun A => by
    rw [Nat.cast_ne_zero, Ne, Ideal.absNorm_eq_zero_iff]
    exact rayModulusP_ne_zero A
  have hqne : ∀ w ∈ B0198.Moment.Arith.primesAbove K t,
      (Ideal.absNorm w.asIdeal : ℝ) ≠ 0 := fun w _ => by
    rw [Nat.cast_ne_zero, Ne, Ideal.absNorm_eq_zero_iff]
    exact w.ne_bot
  have hunion : rayModulusP p (B0198.Moment.Arith.primesAbove K (S ∪ t)) =
      rayModulusP p (B0198.Moment.Arith.primesAbove K S) *
        rayModulusP p (B0198.Moment.Arith.primesAbove K t) := by
    rw [B0198.Moment.Arith.primesAbove_union]
    unfold rayModulusP
    exact Finset.prod_union hdisj
  rw [hunion, map_mul, Nat.cast_mul, Real.log_mul (hne _) (hne _),
    absNorm_rayModulusP_of_coprime _ hcop, Nat.cast_prod, Real.log_prod hqne]
  have hterm : ∀ w ∈ B0198.Moment.Arith.primesAbove K t,
      Real.log (Ideal.absNorm w.asIdeal : ℝ) ≤ Module.finrank F K * B := by
    intro w hw
    rw [B0198.Moment.Arith.mem_primesAbove] at hw
    have hp1 : (1 : ℝ) ≤ primeNorm (B0198.Moment.Arith.primeBelow K w) :=
      le_trans (by norm_num) (primeNorm_two_le _)
    have hlog0 : 0 ≤ Real.log (primeNorm (B0198.Moment.Arith.primeBelow K w)) :=
      Real.log_nonneg hp1
    rw [B0198.Moment.Arith.absNorm_eq_pow_inertiaDeg K w, Nat.cast_pow, Real.log_pow]
    change (w.asIdeal.inertiaDeg (𝓞 F) : ℝ) *
      Real.log (primeNorm (B0198.Moment.Arith.primeBelow K w)) ≤ _
    calc _ ≤ (Module.finrank F K : ℝ) *
          Real.log (primeNorm (B0198.Moment.Arith.primeBelow K w)) :=
          mul_le_mul_of_nonneg_right
            (by exact_mod_cast B0198.Moment.Arith.inertiaDeg_le_finrank K w) hlog0
      _ ≤ _ := mul_le_mul_of_nonneg_left (hB _ hw) (Nat.cast_nonneg _)
  have hsum := Finset.sum_le_card_nsmul _ _ _ hterm
  rw [nsmul_eq_mul] at hsum
  have hcard : ((B0198.Moment.Arith.primesAbove K t).card : ℝ) ≤
      ((Module.finrank F K * t.card : ℕ) : ℝ) := by
    exact_mod_cast B0198.Moment.Arith.card_primesAbove_le K t
  have hdB : 0 ≤ (Module.finrank F K : ℝ) * B := mul_nonneg (Nat.cast_nonneg _) hB0
  have := mul_le_mul_of_nonneg_right hcard hdB
  linarith

end Modulus

end B0199.Moment.Arith
