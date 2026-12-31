module

public import B0198.Arithmetic.Valuations
public import B0198.Arithmetic.LocalQuadraticSplitting
public import B0198.Arithmetic.PowerClasses
public import B0198.Statements.Main
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.FreeModule.IdealQuotient

@[expose] public section

namespace B0198.Moment.Arith

open B0198.Arithmetic B0198.Twists NumberField IsDedekindDomain HeightOneSpectrum WithZero

variable {T : Type} [Field T] [NumberField T]

theorem isSquare_mul_sq_iff {k : Type*} [Field k] (x y : k) (hy : y ≠ 0) :
    IsSquare (x * y ^ 2) ↔ IsSquare x := by
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨r / y, ?_⟩
    rw [div_mul_div_comm, ← hr, eq_div_iff (mul_ne_zero hy hy)]
    ring
  · rintro ⟨r, rfl⟩
    exact ⟨r * y, by ring⟩

theorem finite_quotient (p : PrimeIdeal T) : Finite (𝓞 T ⧸ p.asIdeal) :=
  Ideal.finiteQuotientOfFreeOfNeBot _ p.ne_bot

theorem residue_two_ne_zero (p : PrimeIdeal T) (hp : (2 : 𝓞 T) ∉ p.asIdeal) :
    (2 : 𝓞 T ⧸ p.asIdeal) ≠ 0 := by
  intro h
  apply hp
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  exact_mod_cast h

theorem odd_card_residue (p : PrimeIdeal T) (hp : (2 : 𝓞 T) ∉ p.asIdeal) :
    Nat.card (𝓞 T ⧸ p.asIdeal) % 2 = 1 := by
  have := p.isMaximal
  let := Ideal.Quotient.field p.asIdeal
  have := finite_quotient p
  let := Fintype.ofFinite (𝓞 T ⧸ p.asIdeal)
  have hF : ringChar (𝓞 T ⧸ p.asIdeal) ≠ 2 := by
    intro h
    apply residue_two_ne_zero p hp
    have := ringChar.Nat.cast_ringChar (R := 𝓞 T ⧸ p.asIdeal)
    rw [h] at this
    exact_mod_cast this
  rw [Nat.card_eq_fintype_card]
  exact FiniteField.odd_card_of_char_ne_two hF

theorem residue_isSquare_iff (p : PrimeIdeal T) (hp : (2 : 𝓞 T) ∉ p.asIdeal) (s : 𝓞 T)
    (hs : s ∉ p.asIdeal) :
    IsSquare (algebraMap T (p.adicCompletion T) (algebraMap (𝓞 T) T s)) ↔
      s ^ (Nat.card (𝓞 T ⧸ p.asIdeal) / 2) - 1 ∈ p.asIdeal := by
  have := p.isMaximal
  let := Ideal.Quotient.field p.asIdeal
  have := finite_quotient p
  let := Fintype.ofFinite (𝓞 T ⧸ p.asIdeal)
  set q : 𝓞 T →+* 𝓞 T ⧸ p.asIdeal := Ideal.Quotient.mk p.asIdeal with hq
  have hmem : ∀ x, x ∈ p.asIdeal ↔ q x = 0 := fun x => (Ideal.Quotient.eq_zero_iff_mem).symm
  have hF : ringChar (𝓞 T ⧸ p.asIdeal) ≠ 2 := by
    intro h
    apply residue_two_ne_zero p hp
    have := ringChar.Nat.cast_ringChar (R := 𝓞 T ⧸ p.asIdeal)
    rw [h] at this
    exact_mod_cast this
  have hs0 : q s ≠ 0 := fun h => hs ((hmem s).mpr h)
  have he : s ^ (Nat.card (𝓞 T ⧸ p.asIdeal) / 2) - 1 ∈ p.asIdeal ↔ IsSquare (q s) := by
    rw [FiniteField.isSquare_iff hF hs0, hmem, map_sub, map_pow, map_one, sub_eq_zero,
      Nat.card_eq_fintype_card]
  rw [he]
  have hv1 : ∀ x : 𝓞 T, x ∉ p.asIdeal → p.valuation T (algebraMap (𝓞 T) T x) = 1 :=
    fun x hx => (valuation_eq_one_iff_notMem (K := T) p).mpr hx
  constructor
  · intro hsq
    have hsu : algebraMap (𝓞 T) T s ≠ 0 := by
      intro h0
      rw [map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective _ _)] at h0
      exact hs (h0 ▸ p.asIdeal.zero_mem)
    have hsq' := (square_approximation p (Units.mk0 _ hsu)).mp hsq
    obtain ⟨x, hx⟩ := hsq'
    simp only [Units.val_mk0] at hx
    have h4 : p.valuation T (2 ^ 2 * algebraMap (𝓞 T) T s) = 1 := by
      rw [map_mul, hv1 s hs, mul_one, map_pow]
      have h2 := hv1 2 hp
      rw [map_ofNat] at h2
      rw [h2, one_pow]
    rw [h4] at hx
    have hxs : p.valuation T (x ^ 2) = 1 := by
      have : x ^ 2 = algebraMap (𝓞 T) T s + (x ^ 2 - algebraMap (𝓞 T) T s) := by ring
      rw [this, Valuation.map_add_eq_of_lt_left _ (by rw [hv1 s hs]; exact hx), hv1 s hs]
    have hx1 : p.valuation T x ≤ 1 := by
      rw [map_pow] at hxs
      exact (pow_le_one_iff two_ne_zero).mp hxs.le
    obtain ⟨n, ⟨d, hd⟩, hnd⟩ := exists_primeCompl_mul_eq_of_integer p x hx1
    have hdp : d ∉ p.asIdeal := hd
    have hnd' : x * algebraMap (𝓞 T) T d = algebraMap (𝓞 T) T n := hnd
    have hdiff : n ^ 2 - s * d ^ 2 ∈ p.asIdeal := by
      rw [← valuation_lt_one_iff_mem (K := T)]
      change p.valuation T (algebraMap (𝓞 T) T (n ^ 2 - s * d ^ 2)) < 1
      have : algebraMap (𝓞 T) T (n ^ 2 - s * d ^ 2) =
          (algebraMap (𝓞 T) T d) ^ 2 * (x ^ 2 - algebraMap (𝓞 T) T s) := by
        rw [map_sub, map_mul, map_pow, map_pow, ← hnd']
        ring
      rw [this, map_mul, map_pow, hv1 d hdp, one_pow, one_mul]
      exact hx
    have hd0 : q d ≠ 0 := fun h => hdp ((hmem d).mpr h)
    rw [hmem, map_sub, map_mul, map_pow, map_pow, sub_eq_zero] at hdiff
    have hqs : q s = q n ^ 2 / q d ^ 2 := by
      rw [eq_div_iff (pow_ne_zero 2 hd0)]
      exact hdiff.symm
    refine ⟨q n / q d, ?_⟩
    rw [hqs]
    ring
  · rintro ⟨r, hr⟩
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective r
    have hy0 : q y ≠ 0 := by
      intro h
      apply hs0
      rw [hr]
      change q y * q y = 0
      rw [h, zero_mul]
    obtain ⟨y', hy'⟩ := Ideal.Quotient.mk_surjective (q y)⁻¹
    have hyy : q y * q y' = 1 := by
      change q y * Ideal.Quotient.mk p.asIdeal y' = 1
      rw [hy', mul_inv_cancel₀ hy0]
    have hy'0 : y' ∉ p.asIdeal := by
      intro h
      rw [hmem] at h
      rw [h, mul_zero] at hyy
      exact zero_ne_one hyy
    have hx : s * y' ^ 2 - 1 ∈ p.asIdeal ^ (2 * (ord p (Units.mk0 2 (by simp))).toNat + 1) := by
      rw [ord_two_at_odd p hp, Int.toNat_zero, mul_zero, zero_add, pow_one, hmem, map_sub,
        map_mul, map_pow, map_one]
      change Ideal.Quotient.mk p.asIdeal s * q y' ^ 2 - 1 = 0
      rw [hr]
      change q y * q y * q y' ^ 2 - 1 = 0
      linear_combination (q y * q y' + 1) * hyy
    have hsq := localSquareCriterion T p (s * y' ^ 2) hx
    have hy'T : algebraMap T (p.adicCompletion T) (algebraMap (𝓞 T) T y') ≠ 0 := by
      rw [map_ne_zero, map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective _ _)]
      exact fun h => hy'0 (h ▸ p.asIdeal.zero_mem)
    rw [← isSquare_mul_sq_iff _ _ hy'T]
    have e : algebraMap T (p.adicCompletion T) (algebraMap (𝓞 T) T s) *
        algebraMap T (p.adicCompletion T) (algebraMap (𝓞 T) T y') ^ 2 =
          algebraMap T (p.adicCompletion T) (algebraMap (𝓞 T) T (s * y' ^ 2)) := by
      rw [map_mul, map_pow, map_mul, map_pow]
    rw [e]
    exact hsq

omit [NumberField T] in
theorem coe_galois_smul {L : Type} [Field L] [Algebra T L] (φ : Gal(L/T)) (w : 𝓞 L) :
    ((φ • w : 𝓞 L) : L) = φ (w : L) := rfl

omit [NumberField T] in
theorem coe_algebraMap_integers {L : Type} [Field L] [Algebra T L] (s : 𝓞 T) :
    ((algebraMap (𝓞 T) (𝓞 L) s : 𝓞 L) : L) = algebraMap T L (algebraMap (𝓞 T) T s) := by
  change algebraMap (𝓞 L) L (algebraMap (𝓞 T) (𝓞 L) s) = _
  rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply (𝓞 T) T L]

theorem frobenius_fixes_iff {L : Type} [Field L] [Algebra T L] (p : PrimeIdeal T)
    (hp : (2 : 𝓞 T) ∉ p.asIdeal) (P : Ideal (𝓞 L)) [P.IsPrime] [P.LiesOver p.asIdeal]
    (φ : Gal(L/T)) (hφ : IsFrobenius L p P φ) (s : 𝓞 T) (hs : s ∉ p.asIdeal) (w : 𝓞 L)
    (hw : w ^ 2 = algebraMap (𝓞 T) (𝓞 L) s) :
    φ • w = w ↔ s ^ (Nat.card (𝓞 T ⧸ p.asIdeal) / 2) - 1 ∈ p.asIdeal := by
  have hover : ∀ x : 𝓞 T, x ∈ p.asIdeal ↔ algebraMap (𝓞 T) (𝓞 L) x ∈ P := by
    intro x
    rw [Ideal.over_def P p.asIdeal]
    rfl
  have hodd := odd_card_residue p hp
  have hfrob := hφ w
  set N := Nat.card (𝓞 T ⧸ p.asIdeal) with hN
  have hfix : φ • algebraMap (𝓞 T) (𝓞 L) s = algebraMap (𝓞 T) (𝓞 L) s := by
    apply RingOfIntegers.ext
    rw [coe_galois_smul, coe_algebraMap_integers, AlgEquiv.commutes]
  have hsq : (φ • w) ^ 2 = w ^ 2 := by
    rw [← smul_pow', hw, hfix]
  have hpm : φ • w = w ∨ φ • w = -w := sq_eq_sq_iff_eq_or_eq_neg.mp hsq
  have hwP : w ∉ P := by
    intro h
    have h2 : w ^ 2 ∈ P := Ideal.pow_mem_of_mem P h 2 two_pos
    rw [hw, ← hover] at h2
    exact hs h2
  have hpow : w ^ N = w * algebraMap (𝓞 T) (𝓞 L) (s ^ (N / 2)) := by
    rw [map_pow, ← hw, ← pow_mul, ← pow_succ']
    congr 1
    omega
  constructor
  · intro h
    rw [h, hpow] at hfrob
    have h1 : w * algebraMap (𝓞 T) (𝓞 L) (1 - s ^ (N / 2)) ∈ P := by
      rw [map_sub, map_one, mul_sub, mul_one]
      exact hfrob
    rcases Ideal.IsPrime.mem_or_mem ‹P.IsPrime› h1 with h2 | h2
    · exact absurd h2 hwP
    · rw [← hover] at h2
      have h3 := p.asIdeal.neg_mem h2
      rwa [neg_sub] at h3
  · intro he
    rcases hpm with h | h
    · exact h
    · exfalso
      rw [h, hpow] at hfrob
      have h1 : w * algebraMap (𝓞 T) (𝓞 L) (1 + s ^ (N / 2)) ∈ P := by
        have h3 := P.neg_mem hfrob
        rw [map_add, map_one, mul_add, mul_one]
        convert h3 using 1
        ring
      rcases Ideal.IsPrime.mem_or_mem ‹P.IsPrime› h1 with h2 | h2
      · exact hwP h2
      · rw [← hover] at h2
        apply hp
        have h3 := p.asIdeal.sub_mem h2 he
        convert h3 using 1
        ring

theorem ord_mul (p : PrimeIdeal T) (x y : Tˣ) : ord p (x * y) = ord p x + ord p y := by
  simp only [ord, map_mul, toAdd_mul, neg_add]

theorem frobenius_fixes_sqrt_iff {L : Type} [Field L] [Algebra T L] (p : PrimeIdeal T)
    (hp : (2 : 𝓞 T) ∉ p.asIdeal) (P : Ideal (𝓞 L)) [P.IsPrime] [P.LiesOver p.asIdeal]
    (φ : Gal(L/T)) (hφ : IsFrobenius L p P φ) (a : Tˣ) (ha : Even (ord p a)) (z : L)
    (hz : z ^ 2 = algebraMap T L a) :
    φ z = z ↔ IsSquare (algebraMap T (p.adicCompletion T) a) := by
  obtain ⟨m, hm⟩ := ha
  obtain ⟨π, hπ'⟩ := valuation_exists_uniformizer' (K := T) p
  have hπ : p.valuation T (algebraMap (𝓞 T) T π) = exp (-1) := hπ'
  have hπ0 : algebraMap (𝓞 T) T π ≠ 0 := by
    intro h
    rw [h, map_zero] at hπ
    exact WithZero.exp_ne_zero hπ.symm
  set πu : Tˣ := Units.mk0 _ hπ0
  have hordπ : ord p πu = 1 := by
    have h := ord_valuation p πu
    have h' : (πu : T) = algebraMap (𝓞 T) T π := rfl
    rw [h', hπ, exp_inj] at h
    omega
  set u : Tˣ := πu ^ (-m) with hu
  set b : Tˣ := a * u ^ 2 with hb
  have hordb : ord p b = 0 := by
    rw [hb, ord_mul, ← zpow_natCast, ord_zpow, hu, ord_zpow, hordπ, hm]
    push_cast
    ring
  have hvb : p.valuation T b.val = 1 := by
    rw [ord_valuation, hordb, neg_zero, exp_zero]
  obtain ⟨n, ⟨d, hd⟩, hnd⟩ := exists_primeCompl_mul_eq_of_integer p b.val hvb.le
  have hdp : d ∉ p.asIdeal := hd
  have hnd' : b.val * algebraMap (𝓞 T) T d = algebraMap (𝓞 T) T n := hnd
  have hv1 : ∀ x : 𝓞 T, x ∉ p.asIdeal → p.valuation T (algebraMap (𝓞 T) T x) = 1 :=
    fun x hx => (valuation_eq_one_iff_notMem (K := T) p).mpr hx
  have hd0 : algebraMap (𝓞 T) T d ≠ 0 := by
    intro h
    have := hv1 d hdp
    rw [h, map_zero] at this
    exact zero_ne_one this
  set s : 𝓞 T := n * d with hs
  have hsT : algebraMap (𝓞 T) T s = a.val * (u.val * algebraMap (𝓞 T) T d) ^ 2 := by
    rw [hs, map_mul, ← hnd', hb, Units.val_mul, Units.val_pow_eq_pow_val]
    ring
  have hsp : s ∉ p.asIdeal := by
    rw [← valuation_eq_one_iff_notMem (K := T) p, hs, map_mul, ← hnd']
    simp only [map_mul, hvb, hv1 d hdp, mul_one]
  have hw2 : (z * algebraMap T L u.val * algebraMap T L (algebraMap (𝓞 T) T d)) ^ 2 =
      algebraMap T L (algebraMap (𝓞 T) T s) := by
    rw [hsT, map_mul, map_pow, map_mul, ← hz]
    ring
  have hint : IsIntegral ℤ (z * algebraMap T L u.val * algebraMap T L (algebraMap (𝓞 T) T d)) := by
    refine IsIntegral.of_pow two_pos ?_
    rw [hw2]
    exact (RingOfIntegers.isIntegral_coe s).map (IsScalarTower.toAlgHom ℤ T L)
  let w : 𝓞 L := ⟨_, hint⟩
  have hw : w ^ 2 = algebraMap (𝓞 T) (𝓞 L) s := by
    apply RingOfIntegers.ext
    rw [coe_algebraMap_integers, ← hw2]
    rfl
  have hk : algebraMap T L u.val * algebraMap T L (algebraMap (𝓞 T) T d) ≠ 0 :=
    mul_ne_zero ((map_ne_zero _).mpr u.ne_zero) ((map_ne_zero _).mpr hd0)
  have hfixw : φ • w = w ↔ φ z = z := by
    rw [← RingOfIntegers.coe_injective.eq_iff]
    change φ (z * algebraMap T L u.val * algebraMap T L (algebraMap (𝓞 T) T d)) =
      z * algebraMap T L u.val * algebraMap T L (algebraMap (𝓞 T) T d) ↔ _
    rw [map_mul, map_mul, AlgEquiv.commutes, AlgEquiv.commutes, mul_assoc, mul_assoc]
    exact mul_left_inj' hk
  have hsqs : IsSquare (algebraMap T (p.adicCompletion T) (algebraMap (𝓞 T) T s)) ↔
      IsSquare (algebraMap T (p.adicCompletion T) a) := by
    rw [hsT, map_mul, map_pow]
    refine isSquare_mul_sq_iff _ _ ?_
    rw [map_ne_zero]
    exact mul_ne_zero u.ne_zero hd0
  rw [← hfixw, frobenius_fixes_iff p hp P φ hφ s hsp w hw, ← residue_isSquare_iff p hp s hsp, hsqs]

end B0198.Moment.Arith
