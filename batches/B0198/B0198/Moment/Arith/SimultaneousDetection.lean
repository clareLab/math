module

public import B0198.Moment.Arith.Detection
public import B0198.Moment.Arith.Supports
public import B0198.Moment.Arith.Grid
public import B0198.RamifiedCharacters.Arithmetic.PowerClassBound
public import B0198.Arithmetic.SimultaneousDetection
public import B0198.Arithmetic.Valuations

@[expose] public section

namespace B0198.Moment.Arith

open B0198.Arithmetic B0198.Twists NumberField IntermediateField Filter Topology
open scoped Classical

theorem rayModulus_union {T : Type} [Field T] [NumberField T] (A B : Finset (PrimeIdeal T))
    (h : Disjoint A B) : rayModulus (A ∪ B) = rayModulus A * rayModulus B := by
  unfold rayModulus
  exact Finset.prod_union h

theorem absNorm_rayModulus_of_odd {T : Type} [Field T] [NumberField T]
    (A : Finset (PrimeIdeal T)) (hA : ∀ q ∈ A, (2 : 𝓞 T) ∉ q.asIdeal) :
    Ideal.absNorm (rayModulus A) = ∏ q ∈ A, Ideal.absNorm q.asIdeal := by
  unfold rayModulus
  rw [map_prod]
  refine Finset.prod_congr rfl fun q hq => ?_
  rw [ord_two_at_odd q (hA q hq)]
  simp

theorem log_absNorm_rayModulus_le {F L : Type} [Field F] [NumberField F] [Field L]
    [Algebra F L] (K : IntermediateField F L) [NumberField K] [IsGalois F K]
    (S t : Finset (PrimeIdeal F)) (hS : ∀ p : PrimeIdeal F, (2 : 𝓞 F) ∈ p.asIdeal → p ∈ S)
    (hd : ∀ p ∈ t, p ∉ S) (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ p ∈ t, Real.log (primeNorm p) ≤ B) :
    Real.log (Ideal.absNorm (rayModulus (primesAbove K (S ∪ t))) : ℝ) ≤
      Real.log (Ideal.absNorm (rayModulus (primesAbove K S)) : ℝ) +
        ((Module.finrank F K * t.card : ℕ) : ℝ) * (Module.finrank F K * B) := by
  have hdisj : Disjoint (primesAbove K S) (primesAbove K t) := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    rw [mem_primesAbove] at h1 h2
    exact hd _ h2 h1
  have hodd : ∀ q ∈ primesAbove K t, (2 : 𝓞 K) ∉ q.asIdeal := by
    intro q hq h2
    rw [mem_primesAbove] at hq
    apply hd _ hq
    apply hS
    change (2 : 𝓞 F) ∈ q.asIdeal.under (𝓞 F)
    rw [Ideal.under_def, Ideal.mem_comap, map_ofNat]
    exact h2
  have hne : ∀ A : Finset (PrimeIdeal K), (Ideal.absNorm (rayModulus A) : ℝ) ≠ 0 := fun A => by
    rw [Nat.cast_ne_zero, Ne, Ideal.absNorm_eq_zero_iff]
    exact rayModulus_ne_zero A
  have hqne : ∀ q ∈ primesAbove K t, (Ideal.absNorm q.asIdeal : ℝ) ≠ 0 := fun q _ => by
    rw [Nat.cast_ne_zero, Ne, Ideal.absNorm_eq_zero_iff]
    exact q.ne_bot
  rw [primesAbove_union, rayModulus_union _ _ hdisj, map_mul, Nat.cast_mul,
    Real.log_mul (hne _) (hne _), absNorm_rayModulus_of_odd _ hodd, Nat.cast_prod,
    Real.log_prod hqne]
  have hterm : ∀ q ∈ primesAbove K t,
      Real.log (Ideal.absNorm q.asIdeal : ℝ) ≤ Module.finrank F K * B := by
    intro q hq
    rw [mem_primesAbove] at hq
    have hp1 : (1 : ℝ) ≤ primeNorm (primeBelow K q) :=
      le_trans (by norm_num) (primeNorm_two_le _)
    have hlog0 : 0 ≤ Real.log (primeNorm (primeBelow K q)) := Real.log_nonneg hp1
    rw [absNorm_eq_pow_inertiaDeg K q, Nat.cast_pow, Real.log_pow]
    change (q.asIdeal.inertiaDeg (𝓞 F) : ℝ) * Real.log (primeNorm (primeBelow K q)) ≤ _
    calc _ ≤ (Module.finrank F K : ℝ) * Real.log (primeNorm (primeBelow K q)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast inertiaDeg_le_finrank K q) hlog0
      _ ≤ _ := mul_le_mul_of_nonneg_left (hB _ hq) (Nat.cast_nonneg _)
  have hsum := Finset.sum_le_card_nsmul _ _ _ hterm
  rw [nsmul_eq_mul] at hsum
  have hcard : ((primesAbove K t).card : ℝ) ≤ ((Module.finrank F K * t.card : ℕ) : ℝ) := by
    exact_mod_cast card_primesAbove_le K t
  have hdB : 0 ≤ (Module.finrank F K : ℝ) * B := mul_nonneg (Nat.cast_nonneg _) hB0
  have := mul_le_mul_of_nonneg_right hcard hdB
  linarith

theorem primeNorm_le_prod {F : Type} [Field F] [NumberField F] (s : Finset (PrimeIdeal F))
    (p : PrimeIdeal F) (hp : p ∈ s) : primeNorm p ≤ ∏ q ∈ s, primeNorm q := by
  rw [← Finset.mul_prod_erase s _ hp]
  have h1 : 1 ≤ ∏ q ∈ s.erase p, primeNorm q :=
    Finset.one_le_prod₀ fun q _ => le_trans (by norm_num) (primeNorm_two_le q)
  have h2 : 0 ≤ primeNorm p := le_trans (by norm_num) (primeNorm_two_le p)
  nlinarith

theorem frobeniusDetection : FrobeniusDetection := by
  intro F L _ _ _ _ _ S hS K hKf hKg U _ _ _ _ _ hUK hUI φ hφ
  have : NumberField K := NumberField.of_module_finite F K
  set d := Module.finrank F K with hd
  obtain ⟨C', hC'⟩ := oddPrimes_fibre_bound S
  have hfin : ∀ Z : Finset (PrimeIdeal K), Finite (B0198.RamifiedCharacters.powerClasses K 2 Z) :=
    fun Z => (B0198.RamifiedCharacters.power_class_bound K 2 two_pos Z Z subset_rfl).1
  set S₀ := primesAbove K S with hS₀
  set N₀ : ℕ := Nat.card (B0198.RamifiedCharacters.powerClasses K 2 S₀) with hN₀def
  have hN₀ : 1 ≤ N₀ := by
    have := hfin S₀
    have : Nonempty (B0198.RamifiedCharacters.powerClasses K 2 S₀) :=
      ⟨⟨QuotientGroup.mk 1, 1, rfl, fun p _ => by simp [ord]⟩⟩
    exact Nat.card_pos
  set M₀ : ℝ := Real.log (Ideal.absNorm (rayModulus S₀) : ℝ) with hM₀def
  have hM₀ : 0 ≤ M₀ := by
    apply Real.log_nonneg
    have h0 : Ideal.absNorm (rayModulus S₀) ≠ 0 := by
      rw [Ne, Ideal.absNorm_eq_zero_iff]
      exact rayModulus_ne_zero S₀
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
  set D : ℝ := N₀ * 2 ^ d + M₀ + d * d with hD
  have hN₀2 : (1 : ℝ) ≤ N₀ * 2 ^ d :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast hN₀) (one_le_pow₀ (by norm_num))
  have hD1 : 1 ≤ D := by
    have : (0 : ℝ) ≤ d * d := by positivity
    linarith
  obtain ⟨c, C, hc, hC, hev⟩ := supportSieve F K D hD1
  refine ⟨c, (C' + 1) * C, hc, by positivity, ?_⟩
  have hb : ∀ᶠ X : ℕ in atTop, 1 ≤ Real.log (Real.log (X : ℝ)) :=
    ((Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hev, hb] with X hXev hb1
  dsimp only at hXev ⊢
  set b := Real.log (Real.log (X : ℝ)) with hbdef
  have hsel : ∀ (Z : Finset (PrimeIdeal K)) (c : B0198.RamifiedCharacters.powerClasses K 2 Z),
      ∃ χ : RayCharacter K, (∀ p : PrimeIdeal K, (2 : 𝓞 K) ∈ p.asIdeal → p ∈ Z) →
        c.val ≠ 1 → χ.Nonprincipal ∧ χ.Quadratic ∧ χ.modulus.val = rayModulus Z ∧
          ∀ x : Kˣ, QuotientGroup.mk x = c.val → ∀ p : PrimeIdeal K, p ∉ Z →
            χ.value p.asIdeal =
              if IsSquare (algebraMap K (p.adicCompletion K) x) then 1 else -1 := by
    intro Z c
    by_cases h : (∀ p : PrimeIdeal K, (2 : 𝓞 K) ∈ p.asIdeal → p ∈ Z) ∧ c.val ≠ 1
    · obtain ⟨χ, hχ⟩ := exists_classCharacter Z h.1 c h.2
      exact ⟨χ, fun _ _ => hχ⟩
    · exact ⟨principalRayCharacter (rayIdeal Z), fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose χsel hχsel using hsel
  let Zt : Finset (PrimeIdeal F) → Finset (PrimeIdeal K) := fun t => primesAbove K (S ∪ t)
  have hdyZ : ∀ t, ∀ q : PrimeIdeal K, (2 : 𝓞 K) ∈ q.asIdeal → q ∈ Zt t := by
    intro t q h2
    change q ∈ primesAbove K (S ∪ t)
    rw [mem_primesAbove, Finset.mem_union]
    left
    apply hS
    change (2 : 𝓞 F) ∈ q.asIdeal.under (𝓞 F)
    rw [Ideal.under_def, Ideal.mem_comap, map_ofNat]
    exact h2
  let H : Finset (PrimeIdeal F) → Finset (RayCharacter K) := fun t =>
    if Real.log (Ideal.absNorm (rayModulus (Zt t)) : ℝ) ≤ D * b ^ 9 then
      ((@Finset.univ _ (@Fintype.ofFinite _ (hfin (Zt t)))).filter
        (fun c => c.val ≠ 1)).image (χsel (Zt t))
    else ∅
  have hH : ∀ t, ((H t).card : ℝ) ≤ D ^ (1 + t.card) ∧ ∀ χ ∈ H t, χ.Nonprincipal ∧
      χ.Quadratic ∧ Real.log (idealNorm χ.modulus) ≤ D * b ^ 9 := by
    intro t
    have hpow : ((2 ^ d) ^ t.card * N₀ : ℝ) ≤ D ^ (1 + t.card) := by
      have hND : (N₀ * 2 ^ d : ℝ) ≤ D := by
        have : (0 : ℝ) ≤ d * d := by positivity
        linarith
      have e : ((N₀ : ℝ) * 2 ^ d) ^ (1 + t.card) =
          ((2 ^ d) ^ t.card * N₀) * (2 ^ d * (N₀ : ℝ) ^ t.card) := by ring
      have h1 : (1 : ℝ) ≤ 2 ^ d * (N₀ : ℝ) ^ t.card :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
          (one_le_pow₀ (by exact_mod_cast hN₀))
      have h0 : (0 : ℝ) ≤ (2 ^ d) ^ t.card * N₀ := by positivity
      calc ((2 ^ d) ^ t.card * N₀ : ℝ) ≤
            ((2 ^ d) ^ t.card * N₀) * (2 ^ d * (N₀ : ℝ) ^ t.card) := le_mul_of_one_le_right h0 h1
        _ = (N₀ * 2 ^ d) ^ (1 + t.card) := e.symm
        _ ≤ D ^ (1 + t.card) := pow_le_pow_left₀ (by positivity) hND _
    by_cases hbd : Real.log (Ideal.absNorm (rayModulus (Zt t)) : ℝ) ≤ D * b ^ 9
    · have hHt : H t = ((@Finset.univ _ (@Fintype.ofFinite _ (hfin (Zt t)))).filter
          (fun c => c.val ≠ 1)).image (χsel (Zt t)) := ite_eq_left hbd
      rw [hHt]
      refine ⟨?_, ?_⟩
      · have hcard : (((@Finset.univ _ (@Fintype.ofFinite _ (hfin (Zt t)))).filter
            (fun c => c.val ≠ 1)).image (χsel (Zt t))).card ≤
              Nat.card (B0198.RamifiedCharacters.powerClasses K 2 (Zt t)) := by
          refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ?_)
          have := hfin (Zt t)
          rw [@Finset.card_univ _ (Fintype.ofFinite _),
            @Fintype.card_eq_nat_card _ (Fintype.ofFinite _)]
        have hpc := (B0198.RamifiedCharacters.power_class_bound K 2 two_pos S₀ (Zt t)
          (primesAbove_mono K Finset.subset_union_left)).2
        have hdiff : (Zt t \ S₀).card ≤ d * t.card := by
          refine (Finset.card_le_card fun q hq => ?_).trans (card_primesAbove_le K t)
          rw [Finset.mem_sdiff] at hq
          change q ∈ primesAbove K (S ∪ t) ∧ q ∉ primesAbove K S at hq
          rw [mem_primesAbove, mem_primesAbove, Finset.mem_union] at hq
          rw [mem_primesAbove]
          exact hq.1.resolve_left hq.2
        have h2 : (2 : ℝ) ^ (Zt t \ S₀).card ≤ (2 ^ d) ^ t.card := by
          rw [← pow_mul]
          exact pow_le_pow_right₀ (by norm_num) hdiff
        calc ((((@Finset.univ _ (@Fintype.ofFinite _ (hfin (Zt t)))).filter
              (fun c => c.val ≠ 1)).image (χsel (Zt t))).card : ℝ) ≤
              Nat.card (B0198.RamifiedCharacters.powerClasses K 2 (Zt t)) := by
              exact_mod_cast hcard
          _ ≤ 2 ^ (Zt t \ S₀).card * N₀ := by exact_mod_cast hpc
          _ ≤ (2 ^ d) ^ t.card * N₀ :=
              mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)
          _ ≤ _ := hpow
      · intro χ hχ
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hχ
        have hspec := hχsel (Zt t) c (hdyZ t) (Finset.mem_filter.mp hc).2
        refine ⟨hspec.1, hspec.2.1, ?_⟩
        rw [idealNorm, hspec.2.2.1]
        exact hbd
    · have hHt : H t = ∅ := ite_eq_right hbd
      rw [hHt, Finset.card_empty, Nat.cast_zero]
      exact ⟨by positivity, fun χ hχ => absurd hχ (Finset.notMem_empty χ)⟩
  obtain ⟨Filt, hFilt, hcount⟩ : ∃ Filt : Finset (Finset (PrimeIdeal F)),
      (∀ s, s ∈ Filt ↔ s ∈ (primesUpTo F X).powerset ∧ (∏ p ∈ s, primeNorm p) ≤ X ∧
        ((smallPart b s).card : ℝ) ≤ b ^ (1 / 10 : ℝ) ∧
          ∃ χ ∈ H (smallPart b s), missesPrime b s χ) ∧
      (Filt.card : ℝ) ≤ C * X * Real.exp (-c * b) :=
    ⟨_, fun s => Finset.mem_filter, hXev H hH⟩
  have hsub : {a | a ∈ sample (Set.univ : Set (SquareClass F)) X ∧
      ((({p | p ∉ S ∧ ¬ Even (ord p (Quotient.out a)) ∧ primeNorm p ≤ Real.exp (b ^ 8)}
        : Set (PrimeIdeal F)).ncard : ℕ) : ℝ) ≤ b ^ (1 / 10 : ℝ) ∧
      ∃ z : Gal(L/F) → U, IsLocallyConstant z ∧ (∀ g h, z (g * h) = z g + g • z h) ∧
        (∃ g ∈ K.fixingSubgroup, z g ≠ 0) ∧
        (∀ p : PrimeIdeal F, p ∉ S →
          (Even (ord p (Quotient.out a)) ∨ Real.exp (b ^ 8) < primeNorm p) →
          ∀ g ∈ (primeAbove L p).inertia Gal(L/F), z g = 0) ∧
        ∀ p : PrimeIdeal F, p ∉ S → ¬ Even (ord p (Quotient.out a)) →
          Real.exp (b ^ 8) < primeNorm p →
          (∀ g ∈ decomposition L (.inl p), g ∈ K.fixingSubgroup) → z (φ p) = 0} ⊆
      ↑(Filt.biUnion fun s => (hC' ↑s).1.toFinset) := by
    rintro a ⟨⟨-, hdisc⟩, hsmall, z, hzl, hz, hz0, hzI, hzφ⟩
    obtain ⟨-, hfinite, hprod⟩ := oddPrimes_discriminant S hS a
    set s := hfinite.toFinset with hsdef
    have hs : ∀ p, p ∈ s ↔ p ∉ S ∧ ¬ Even (ord p (Quotient.out a)) := fun p => by
      rw [hsdef, Set.Finite.mem_toFinset]
      rfl
    have hos : oddPrimes S a = ↑s := by
      rw [hsdef, Set.Finite.coe_toFinset]
    rw [Finset.coe_biUnion]
    refine Set.mem_iUnion₂.mpr ⟨s, ?_, ?_⟩
    swap
    · rw [Finset.mem_coe, Set.Finite.mem_toFinset]
      exact hos
    have hprod' : (∏ p ∈ s, primeNorm p) ≤ X := by
      rw [hos, finprod_mem_coe_finset] at hprod
      rw [← hprod]
      have hlw := localWeight_le_one S (localize S a)
      have hlw0 := (localWeight_pos S (localize S a)).le
      have hX : (discriminantNorm a : ℝ) ≤ X := by exact_mod_cast hdisc
      nlinarith [(Nat.cast_nonneg (discriminantNorm a) : (0 : ℝ) ≤ _)]
    set t := smallPart b s with htdef
    have hmt : ∀ p, p ∈ t ↔ p ∈ s ∧ primeNorm p ≤ Real.exp (b ^ 8) := fun p => by
      rw [htdef, smallPart, Finset.mem_filter]
    have hsmall' : (t.card : ℝ) ≤ b ^ (1 / 10 : ℝ) := by
      have he : ({p | p ∉ S ∧ ¬ Even (ord p (Quotient.out a)) ∧
          primeNorm p ≤ Real.exp (b ^ 8)} : Set (PrimeIdeal F)) = ↑t := by
        ext p
        rw [Finset.mem_coe, hmt, hs, Set.mem_ofPred_eq, and_assoc]
      rw [he, Set.ncard_coe_finset] at hsmall
      exact hsmall
    let W : Set (PrimeIdeal F) := {p | p ∈ s ∧ Real.exp (b ^ 8) < primeNorm p}
    have hzI' : ∀ p : PrimeIdeal F, p ∉ S → p ∉ t →
        ∀ g ∈ (primeAbove L p).inertia Gal(L/F), z g = 0 := by
      intro p hpS hpt
      refine hzI p hpS ?_
      by_cases hev : Even (ord p (Quotient.out a))
      · exact Or.inl hev
      · right
        have hps : p ∈ s := (hs p).mpr ⟨hpS, hev⟩
        by_contra hle
        exact hpt ((hmt p).mpr ⟨hps, not_lt.mp hle⟩)
    have hzφ' : ∀ p ∈ W, (∀ g ∈ decomposition L (.inl p), g ∈ K.fixingSubgroup) →
        z (φ p) = 0 := by
      rintro p ⟨hps, hlarge⟩ hdec
      obtain ⟨hpS, hodd⟩ := (hs p).mp hps
      exact hzφ p hpS hodd hlarge hdec
    obtain ⟨cl, hcl1, hclsq⟩ := exists_powerClass_of_crossed K S hS hUK hUI φ hφ t W z hzl hz
      hz0 hzI' hzφ'
    have hbd : Real.log (Ideal.absNorm (rayModulus (Zt t)) : ℝ) ≤ D * b ^ 9 := by
      have hdt : ∀ p ∈ t, p ∉ S := fun p hp => ((hs p).mp ((hmt p).mp hp).1).1
      have hb8 : (0 : ℝ) ≤ b ^ 8 := by positivity
      have hlog : ∀ p ∈ t, Real.log (primeNorm p) ≤ b ^ 8 := by
        intro p hp
        have hpos : 0 < primeNorm p := lt_of_lt_of_le (by norm_num) (primeNorm_two_le p)
        rw [Real.log_le_iff_le_exp hpos]
        exact ((hmt p).mp hp).2
      have h1 := log_absNorm_rayModulus_le K S t hS hdt (b ^ 8) hb8 hlog
      have htb : (t.card : ℝ) ≤ b := by
        refine hsmall'.trans ?_
        calc b ^ (1 / 10 : ℝ) ≤ b ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hb1 (by norm_num)
          _ = b := Real.rpow_one b
      have hb9 : (1 : ℝ) ≤ b ^ 9 := one_le_pow₀ hb1
      have hdd : ((d * t.card : ℕ) : ℝ) * (d * b ^ 8) ≤ d * d * b ^ 9 := by
        push_cast
        have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
        have : (t.card : ℝ) * b ^ 8 ≤ b ^ 9 := by
          rw [show b ^ 9 = b * b ^ 8 by ring]
          exact mul_le_mul_of_nonneg_right htb hb8
        nlinarith [mul_nonneg hd0 hd0]
      have hND : (0 : ℝ) ≤ N₀ * 2 ^ d * b ^ 9 := by positivity
      change Real.log (Ideal.absNorm (rayModulus (primesAbove K (S ∪ t))) : ℝ) ≤ D * b ^ 9
      rw [hD]
      nlinarith
    refine (hFilt s).mpr ⟨?_, hprod', hsmall', χsel (Zt t) cl, ?_, ?_⟩
    · rw [Finset.mem_powerset]
      intro p hp
      have hX0 : (0 : ℝ) ≤ X := Nat.cast_nonneg X
      rw [mem_primesUpTo hX0]
      exact (primeNorm_le_prod s p hp).trans hprod'
    · have hHt : H t = ((@Finset.univ _ (@Fintype.ofFinite _ (hfin (Zt t)))).filter
          (fun c => c.val ≠ 1)).image (χsel (Zt t)) := ite_eq_left hbd
      rw [hHt]
      exact Finset.mem_image.mpr ⟨cl, Finset.mem_filter.mpr
        ⟨@Finset.mem_univ _ (@Fintype.ofFinite _ (hfin (Zt t))) _, hcl1⟩, rfl⟩
    · intro p hps hlarge hdet
      obtain ⟨hsp, q, hq, hχq⟩ := hdet
      have := hq.2
      have hpq : primeBelow K q = p := primeBelow_eq_of_liesOver K q p
      obtain ⟨hpS, -⟩ := (hs p).mp hps
      have hpt : p ∉ t := fun h => absurd ((hmt p).mp h).2 (not_le.mpr hlarge)
      have hqZ : q ∉ Zt t := by
        change q ∉ primesAbove K (S ∪ t)
        rw [mem_primesAbove, hpq, Finset.mem_union, not_or]
        exact ⟨hpS, hpt⟩
      obtain ⟨x, hx, -⟩ := cl.2
      have hspec := (hχsel (Zt t) cl (hdyZ t) hcl1).2.2.2 x hx q hqZ
      have hsq := hclsq x hx q (hpq ▸ hpS) (hpq ▸ hpt) (hpq ▸ ⟨hps, hlarge⟩) (hpq ▸ hsp)
      rw [hspec, ite_eq_left hsq] at hχq
      norm_num at hχq
  have hfib : ∀ s ∈ Filt, ((hC' ↑s).1.toFinset).card ≤ C' := fun s _ => by
    rw [← Set.ncard_eq_toFinset_card _ (hC' ↑s).1]
    exact (hC' ↑s).2
  have hle := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at hle
  have hbu := (Finset.card_biUnion_le).trans (Finset.sum_le_card_nsmul _ _ _ hfib)
  rw [smul_eq_mul] at hbu
  have hfinal : ((Filt.card * C' : ℕ) : ℝ) ≤ C' * (C * X * Real.exp (-c * b)) := by
    push_cast
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hcount (Nat.cast_nonneg _)
  have hrhs : (C' : ℝ) * (C * X * Real.exp (-c * b)) ≤ (C' + 1) * C * X * Real.exp (-c * b) := by
    have : (0 : ℝ) ≤ C * X * Real.exp (-c * b) := by positivity
    nlinarith
  calc _ ≤ ((Filt.biUnion fun s => (hC' ↑s).1.toFinset).card : ℝ) := by exact_mod_cast hle
    _ ≤ ((Filt.card * C' : ℕ) : ℝ) := by exact_mod_cast hbu
    _ ≤ _ := hfinal.trans hrhs

end B0198.Moment.Arith
