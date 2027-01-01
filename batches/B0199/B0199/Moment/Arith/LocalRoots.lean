module

public import B0199.Moment.Arith.PowerReciprocity
public import Mathlib.RingTheory.RootsOfUnity.CyclotomicUnits
public import Mathlib.Data.Nat.Choose.Dvd

@[expose] public section

noncomputable section

namespace B0199.Moment.Arith

open B0198.Arithmetic B0198.Twists B0199.Cyclic NumberField Polynomial Finset
  IsDedekindDomain.HeightOneSpectrum
open scoped Pointwise

theorem X_pow_sub_C_eq_prod_range {R : Type} [CommRing R] [IsDomain R] {n : ℕ} {ζ : R}
    (hζ : IsPrimitiveRoot ζ n) (hn : 0 < n) {α a : R} (e : α ^ n = a) :
    (X ^ n - C a : R[X]) = ∏ i ∈ range n, (X - C (ζ ^ i * α)) := by
  have hm : (X ^ n - C a : R[X]).Monic := monic_X_pow_sub_C a hn.ne'
  have hc : Multiset.card (X ^ n - C a : R[X]).roots = (X ^ n - C a : R[X]).natDegree := by
    rw [natDegree_X_pow_sub_C]
    change Multiset.card (nthRoots n a) = n
    rw [hζ.nthRoots_eq e, Multiset.card_map, Multiset.card_range]
  rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm hc]
  change ((nthRoots n a).map fun r => X - C r).prod = _
  rw [hζ.nthRoots_eq e, Multiset.map_map]
  rfl

theorem natCast_eq_prod {R : Type} [CommRing R] [IsDomain R] {n : ℕ} {ζ : R}
    (hζ : IsPrimitiveRoot ζ n) (hn : 0 < n) :
    (n : R) = ∏ i ∈ range (n - 1), (1 - ζ ^ (i + 1)) := by
  have h1 := X_pow_sub_C_eq_prod_range hζ hn (one_pow n)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [prod_range_succ', pow_zero, one_mul, map_one, ← mul_geom_sum] at h1
  simp only [mul_one] at h1
  have hX : (X - 1 : R[X]) ≠ 0 := by simpa using X_sub_C_ne_zero (1 : R)
  have h2 : ∑ i ∈ range (m + 1), (X : R[X]) ^ i = ∏ i ∈ range m, (X - C (ζ ^ (i + 1))) := by
    apply mul_left_cancel₀ hX
    rw [h1, mul_comm]
  have h3 := congrArg (eval 1) h2
  simp only [eval_finsetSum, eval_pow, eval_X, one_pow, sum_const, card_range, eval_prod,
    eval_sub, eval_C, nsmul_eq_mul, mul_one] at h3
  simpa using h3

theorem isIntegral_scaled_root {L : Type} [Field L] {p : ℕ} (hp : Odd p) {c s t x r : L}
    (hc : c ≠ 0) (d : ℕ → L) (hd : ∀ k, IsIntegral ℤ (d k))
    (hdc : ∀ k ∈ Ico 1 p, d k * c ^ (p - k) = (p.choose k : L))
    (hs : IsIntegral ℤ s) (ht : IsIntegral ℤ t) (hst : s ^ p * (1 - x) = c ^ p * t)
    (hr : r ^ p = x) : IsIntegral ℤ (s * (1 - r) / c) := by
  have hpos := hp.pos
  have hcβ : c * (s * (1 - r) / c) = s * (1 - r) := by field_simp
  have hbin : (1 - r) ^ p = 1 - x +
      ∑ k ∈ Ico 1 p, (-1) ^ k * (p.choose k : L) * (1 - r) ^ k := by
    have e := add_pow (-(1 - r)) 1 p
    rw [show -(1 - r) + 1 = r by ring, hr, sum_range_succ, range_eq_Ico,
      sum_eq_sum_Ico_succ_bot hpos, zero_add] at e
    have hsum : ∑ k ∈ Ico 1 p, (-(1 - r)) ^ k * 1 ^ (p - k) * (p.choose k : L) =
        ∑ k ∈ Ico 1 p, (-1) ^ k * (p.choose k : L) * (1 - r) ^ k :=
      sum_congr rfl fun k _ => by rw [one_pow, neg_pow]; ring
    rw [hsum] at e
    simp only [pow_zero, one_pow, Nat.choose_zero_right, Nat.choose_self, Nat.cast_one,
      mul_one, hp.neg_pow] at e
    linear_combination e
  let f : ℕ → L := fun k => if k = 0 then t else (-1) ^ k * d k * s ^ (p - k)
  have hid : (s * (1 - r) / c) ^ p = ∑ k ∈ range p, f k * (s * (1 - r) / c) ^ k := by
    apply mul_left_cancel₀ (pow_ne_zero p hc)
    rw [← mul_pow, hcβ, mul_pow, hbin, range_eq_Ico, sum_eq_sum_Ico_succ_bot hpos, zero_add]
    have h0 : c ^ p * (f 0 * (s * (1 - r) / c) ^ 0) = s ^ p * (1 - x) := by
      simp [f, hst]
    have hk : ∀ k ∈ Ico 1 p, c ^ p * (f k * (s * (1 - r) / c) ^ k) =
        s ^ p * ((-1) ^ k * (p.choose k : L) * (1 - r) ^ k) := by
      intro k hk
      obtain ⟨hk1, hk2⟩ := mem_Ico.mp hk
      have hk0 : k ≠ 0 := by omega
      simp only [f, hk0, ↓reduceIte]
      rw [← hdc k hk]
      have ec : c ^ p = c ^ (p - k) * c ^ k := by rw [← pow_add, Nat.sub_add_cancel hk2.le]
      have es : s ^ p = s ^ (p - k) * s ^ k := by rw [← pow_add, Nat.sub_add_cancel hk2.le]
      have e2 : (c * (s * (1 - r) / c)) ^ k = (s * (1 - r)) ^ k := by rw [hcβ]
      rw [mul_pow, mul_pow] at e2
      rw [ec, es]
      linear_combination ((-1) ^ k * d k * s ^ (p - k) * c ^ (p - k)) * e2
    rw [mul_add, mul_add, h0, mul_sum, mul_sum, add_left_cancel_iff]
    exact (sum_congr rfl hk).symm
  have hfi : ∀ k, IsIntegral ℤ (f k) := fun k => by
    by_cases hk : k = 0
    · simp only [f, hk, ↓reduceIte]
      exact ht
    · simp only [f, hk, ↓reduceIte]
      exact ((isIntegral_one.neg.pow k).mul (hd k)).mul (hs.pow _)
  let g : ℕ → integralClosure ℤ L := fun k => ⟨f k, hfi k⟩
  have hA : IsIntegral (integralClosure ℤ L) (s * (1 - r) / c) := by
    refine ⟨X ^ p - ∑ i : Fin p, C (g i) * X ^ (i : ℕ),
      monic_X_pow_sub (degree_sum_fin_lt fun i : Fin p => g i), ?_⟩
    rw [eval₂_sub, eval₂_X_pow, eval₂_finsetSum]
    simp only [eval₂_mul, eval₂_C, eval₂_X_pow]
    rw [Fin.sum_univ_eq_sum_range (fun i => algebraMap (integralClosure ℤ L) L (g i) *
      (s * (1 - r) / c) ^ i) p, sub_eq_zero]
    exact hid
  exact isIntegral_trans _ hA

variable {p : ℕ} [Fact p.Prime] {T L : Type} [Field T] [NumberField T] [Field L] [Algebra T L]
  [IsAlgClosure T L]

theorem exists_fixed_root (hp2 : p ≠ 2) {ζ : T} (hζ : IsPrimitiveRoot ζ p) (w : PrimeIdeal T)
    (x : 𝓞 T) (hx : x - 1 ∈ w.asIdeal ^ (p * (ord w (Units.mk0 (p : T)
      (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))).toNat / (p - 1) + 1)) :
    ∃ r : L, r ^ p = algebraMap T L (algebraMap (𝓞 T) T x) ∧ r ≠ 0 ∧
      ∀ g ∈ decomposition L (.inl w), g r = r := by
  classical
  have hp := (Fact.out : p.Prime)
  have hpos := hp.pos
  have h2 := hp.two_le
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed T
  have : NeZero p := ⟨hp.ne_zero⟩
  have hwp := w.isPrime
  obtain ⟨hP, hlies⟩ := B0198.RamifiedCharacters.primeAbove_spec (L := L) w
  let ι : 𝓞 T →+* L := (algebraMap T L).comp (algebraMap (𝓞 T) T)
  have hι : Function.Injective ι :=
    (algebraMap T L).injective.comp (FaithfulSMul.algebraMap_injective (𝓞 T) T)
  have hcoe : ∀ a : 𝓞 T, ((algebraMap (𝓞 T) (𝓞 L) a : 𝓞 L) : L) = ι a := fun a => by
    change algebraMap (𝓞 L) L (algebraMap (𝓞 T) (𝓞 L) a) = _
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply (𝓞 T) T L]
    rfl
  have hfix : ∀ (g : Gal(L/T)) (a : 𝓞 T), g (ι a) = ι a := fun g a => g.commutes _
  have hmemP : ∀ a : 𝓞 T, algebraMap (𝓞 T) (𝓞 L) a ∈ primeAbove L w ↔ a ∈ w.asIdeal :=
    fun a => (Ideal.mem_of_liesOver (primeAbove L w) w.asIdeal a).symm
  let ζO : 𝓞 T := ⟨ζ, hζ.isIntegral hpos⟩
  have hζO : IsPrimitiveRoot ζO p := IsPrimitiveRoot.of_map_of_injective
    (f := algebraMap (𝓞 T) T) (ζ := ζO) hζ (FaithfulSMul.algebraMap_injective _ _)
  let c : 𝓞 T := 1 - ζO
  have hc0 : c ≠ 0 := sub_ne_zero.mpr (hζO.ne_one hp.one_lt).symm
  let G : ℕ → 𝓞 T := fun k => ∑ i ∈ range k, ζO ^ i
  have hG : ∀ k, 1 - ζO ^ k = c * G k := fun k => (mul_neg_geom_sum ζO k).symm
  have hGu : ∀ k, 0 < k → k < p → IsUnit (G k) := fun k hk0 hkp =>
    hζO.geom_sum_isUnit h2 ((Nat.Prime.coprime_iff_not_dvd hp).mpr
      (Nat.not_dvd_of_pos_of_lt hk0 hkp)).symm
  let μ : 𝓞 T := ∏ i ∈ range (p - 1), G (i + 1)
  have hμw : μ ∉ w.asIdeal := by
    intro h
    obtain ⟨i, hi, hGi⟩ := Ideal.IsPrime.prod_mem_iff.mp h
    rw [mem_range] at hi
    exact hwp.ne_top (Ideal.eq_top_of_isUnit_mem _ hGi (hGu (i + 1) (by omega) (by omega)))
  have hpc : (p : 𝓞 T) = c ^ (p - 1) * μ := by
    rw [natCast_eq_prod hζO hpos]
    simp_rw [hG]
    rw [prod_mul_distrib, prod_const, card_range]
  have hcT : algebraMap (𝓞 T) T c ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective _ _)).mpr hc0
  have hμT : algebraMap (𝓞 T) T μ ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective _ _)).mpr
      (fun h => hμw (h ▸ w.asIdeal.zero_mem))
  have hpu : Units.mk0 (p : T) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) =
      Units.mk0 _ hcT ^ ((p - 1 : ℕ) : ℤ) * Units.mk0 _ hμT := by
    ext
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, zpow_natCast, Units.val_mk0]
    rw [← map_pow, ← map_mul, ← hpc, map_natCast]
  have hordμ : ord w (Units.mk0 _ hμT) = 0 := by
    have e := ord_valuation w (Units.mk0 _ hμT)
    rw [Units.val_mk0, (valuation_eq_one_iff_notMem (K := T) w).mpr hμw,
      ← WithZero.exp_zero, WithZero.exp_inj] at e
    omega
  have hale : 0 ≤ ord w (Units.mk0 _ hcT) := by
    have hle : w.valuation T ((Units.mk0 _ hcT : Tˣ) : T) ≤ 1 := w.valuation_le_one (K := T) c
    rw [ord_valuation, ← WithZero.exp_zero, WithZero.exp_le_exp] at hle
    omega
  obtain ⟨A, hA⟩ := Int.eq_ofNat_of_zero_le hale
  have he : ord w (Units.mk0 (p : T) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) =
      (((p - 1) * A : ℕ) : ℤ) := by
    rw [hpu, ord_mul', ord_zpow', hordμ, add_zero, hA]
    push_cast
    ring
  have hexp : p * (ord w (Units.mk0 (p : T)
      (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))).toNat / (p - 1) + 1 =
      p * A + 1 := by
    rw [he, Int.toNat_natCast, mul_left_comm, Nat.mul_div_cancel_left _ (by omega)]
  rw [hexp] at hx
  by_cases hx1 : x = 1
  · refine ⟨1, by simp [hx1], one_ne_zero, fun g _ => map_one g⟩
  have hxw : x ∉ w.asIdeal := by
    intro h
    have h1 : x - 1 ∈ w.asIdeal := Ideal.pow_le_self (by omega) hx
    exact hwp.ne_top ((Ideal.eq_top_iff_one _).mpr (by simpa using Ideal.sub_mem _ h h1))
  have hyT : algebraMap (𝓞 T) T (1 - x) ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective _ _)).mpr
      (sub_ne_zero.mpr (Ne.symm hx1))
  have hordy : ((p * A + 1 : ℕ) : ℤ) ≤ ord w (Units.mk0 _ hyT) := by
    have hm : 1 - x ∈ w.asIdeal ^ (p * A + 1) := by
      rw [← neg_sub]
      exact neg_mem hx
    have h1 := (w.intValuation_le_pow_iff_mem (1 - x) (p * A + 1)).mpr hm
    rw [← valuation_of_algebraMap (K := T)] at h1
    change w.valuation T ((Units.mk0 _ hyT : Tˣ) : T) ≤ _ at h1
    rw [ord_valuation, WithZero.exp_le_exp] at h1
    omega
  let y0 : Tˣ := Units.mk0 _ hyT * Units.mk0 _ hcT ^ (-(p : ℤ))
  have hordy0 : 1 ≤ ord w y0 := by
    have e := ord_mul' w (Units.mk0 _ hyT) (Units.mk0 _ hcT ^ (-(p : ℤ)))
    rw [ord_zpow', hA] at e
    change 1 ≤ ord w (Units.mk0 _ hyT * Units.mk0 _ hcT ^ (-(p : ℤ)))
    rw [e]
    have h' := hordy
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_one] at h'
    linarith
  have hv0 : w.valuation T (y0 : T) ≤ WithZero.exp (-1) := by
    rw [ord_valuation, WithZero.exp_le_exp]
    omega
  have hexp1 : (WithZero.exp (-1) : WithZero (Multiplicative ℤ)) < 1 := by
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
    omega
  obtain ⟨n, d, hnd⟩ := w.exists_primeCompl_mul_eq_of_integer (y0 : T) (hv0.trans hexp1.le)
  have hnw : n ∈ w.asIdeal := by
    rw [← w.valuation_lt_one_iff_mem (K := T)]
    change w.valuation T (algebraMap (𝓞 T) T n) < 1
    rw [← hnd, map_mul,
      (valuation_eq_one_iff_notMem (K := T) w).mpr d.property, mul_one]
    exact hv0.trans_lt hexp1
  let s : 𝓞 T := d
  have hsw : s ∉ w.asIdeal := d.property
  let t : 𝓞 T := n * s ^ (p - 1)
  have htw : t ∈ w.asIdeal := Ideal.mul_mem_right _ _ hnw
  have hstT : algebraMap (𝓞 T) T s ^ p * algebraMap (𝓞 T) T (1 - x) =
      algebraMap (𝓞 T) T c ^ p * algebraMap (𝓞 T) T t := by
    have e := hnd
    simp only [y0, Units.val_mul, Units.val_mk0, zpow_neg, zpow_natCast,
      Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val] at e
    have hcp : algebraMap (𝓞 T) T c ^ p ≠ 0 := pow_ne_zero _ hcT
    have e2 : algebraMap (𝓞 T) T (1 - x) * algebraMap (𝓞 T) T s =
        algebraMap (𝓞 T) T c ^ p * algebraMap (𝓞 T) T n := by
      rw [← e]
      field_simp
      rfl
    simp only [t, map_mul, map_pow]
    rw [← pow_sub_one_mul hp.ne_zero (algebraMap (𝓞 T) T s)]
    linear_combination (algebraMap (𝓞 T) T s ^ (p - 1)) * e2
  have hst : ι s ^ p * (1 - ι x) = ι c ^ p * ι t := by
    have e := congrArg (algebraMap T L) hstT
    simp only [map_mul, map_pow, map_sub, map_one] at e
    simpa [ι] using e
  have hιc : ι c ≠ 0 := (map_ne_zero_iff _ hι).mpr hc0
  have hxint : IsIntegral ℤ (ι x) := by
    rw [← hcoe]
    exact RingOfIntegers.isIntegral_coe _
  have hx0 : ι x ≠ 0 := (map_ne_zero_iff _ hι).mpr (fun h => hxw (h ▸ w.asIdeal.zero_mem))
  let dk : ℕ → 𝓞 T := fun k => ((p.choose k / p : ℕ) : 𝓞 T) * c ^ (k - 1) * μ
  have hdk : ∀ k ∈ Ico 1 p, ι (dk k) * ι c ^ (p - k) = (p.choose k : L) := by
    intro k hk
    obtain ⟨hk1, hk2⟩ := mem_Ico.mp hk
    have hdiv : p ∣ p.choose k := Nat.Prime.dvd_choose_self hp (by omega) hk2
    have e : dk k * c ^ (p - k) = (p.choose k : 𝓞 T) := by
      calc dk k * c ^ (p - k) = ((p.choose k / p : ℕ) : 𝓞 T) * (c ^ (p - 1) * μ) := by
            rw [show p - 1 = (k - 1) + (p - k) by omega, pow_add]
            ring
        _ = (p.choose k : 𝓞 T) := by rw [← hpc, ← Nat.cast_mul, Nat.div_mul_cancel hdiv]
    rw [← map_pow, ← map_mul, e, map_natCast]
  have hint : ∀ r : L, r ^ p = ι x → IsIntegral ℤ (ι s * (1 - r) / ι c) := fun r hr =>
    isIntegral_scaled_root hodd hιc (fun k => ι (dk k))
      (fun k => by rw [← hcoe]; exact RingOfIntegers.isIntegral_coe _) hdk
      (by rw [← hcoe]; exact RingOfIntegers.isIntegral_coe _)
      (by rw [← hcoe]; exact RingOfIntegers.isIntegral_coe _) hst hr
  have hrint : ∀ r : L, r ^ p = ι x → IsIntegral ℤ r := fun r hr =>
    IsIntegral.of_pow hpos (hr ▸ hxint)
  have hrP : ∀ (r : L) (hr : r ^ p = ι x), (⟨r, hrint r hr⟩ : 𝓞 L) ∉ primeAbove L w := by
    intro r hr h
    have h' : (⟨r, hrint r hr⟩ : 𝓞 L) ^ p ∈ primeAbove L w := Ideal.pow_mem_of_mem _ h _ hpos
    have e : (⟨r, hrint r hr⟩ : 𝓞 L) ^ p = algebraMap (𝓞 T) (𝓞 L) x :=
      RingOfIntegers.ext (by rw [hcoe]; exact hr)
    have h'' : algebraMap (𝓞 T) (𝓞 L) x ∈ primeAbove L w := by
      rw [← e]
      exact h'
    exact hxw ((hmemP x).mp h'')
  obtain ⟨r₀, hr₀⟩ := IsAlgClosed.exists_pow_nat_eq (ι x) hpos
  let ζL : L := ι ζO
  have hζL : IsPrimitiveRoot ζL p := hζO.map_of_injective hι
  have hroot : ∀ i : ℕ, (ζL ^ i * r₀) ^ p = ι x := fun i => by
    rw [mul_pow, ← pow_mul, mul_comm i p, pow_mul, hζL.pow_eq_one, one_pow, one_mul, hr₀]
  let β : ∀ i : ℕ, 𝓞 L := fun i => ⟨ι s * (1 - ζL ^ i * r₀) / ι c, hint _ (hroot i)⟩
  have hprodr : ∏ i ∈ range p, (1 - ζL ^ i * r₀) = 1 - ι x := by
    have e := congrArg (eval 1) (X_pow_sub_C_eq_prod_range hζL hpos hr₀)
    simp only [eval_sub, eval_pow, eval_X, one_pow, eval_C, eval_prod] at e
    exact e.symm
  have hprodβ : ∏ i ∈ range p, β i = algebraMap (𝓞 T) (𝓞 L) t := by
    apply RingOfIntegers.ext
    change algebraMap (𝓞 L) L (∏ i ∈ range p, β i) = _
    rw [map_prod, hcoe]
    change ∏ i ∈ range p, (ι s * (1 - ζL ^ i * r₀) / ι c) = ι t
    rw [prod_div_distrib, prod_mul_distrib, prod_const, prod_const, card_range, hprodr,
      div_eq_iff (pow_ne_zero _ hιc), hst, mul_comm]
  have hβP : ∏ i ∈ range p, β i ∈ primeAbove L w := by
    rw [hprodβ, hmemP]
    exact htw
  obtain ⟨i, -, hi⟩ := Ideal.IsPrime.prod_mem_iff.mp hβP
  refine ⟨ζL ^ i * r₀, hroot i, fun h => hx0 (by rw [← hroot i, h, zero_pow hp.ne_zero]),
    fun g hg => ?_⟩
  set r := ζL ^ i * r₀ with hrdef
  have hr : r ^ p = ι x := hroot i
  have hgP : g • primeAbove L w = primeAbove L w := MulAction.mem_stabilizer_iff.mp hg
  have hr0 : r ≠ 0 := fun h => hx0 (by rw [← hr, h, zero_pow hp.ne_zero])
  have hgr : (g r / r) ^ p = 1 := by
    rw [div_pow, ← map_pow, hr, hfix, div_self hx0]
  obtain ⟨k, hkp, hk⟩ := hζL.eq_pow_of_pow_eq_one hgr
  have hgr' : g r = ζL ^ k * r := by rw [hk, div_mul_cancel₀ _ hr0]
  by_cases hk0 : k = 0
  · rw [hgr', hk0, pow_zero, one_mul]
  exfalso
  have hr' : (ζL ^ k * r) ^ p = ι x := by
    rw [mul_pow, ← pow_mul, mul_comm k p, pow_mul, hζL.pow_eq_one, one_pow, one_mul, hr]
  let β' : 𝓞 L := ⟨ι s * (1 - ζL ^ k * r) / ι c, hint _ hr'⟩
  have hgβ : g • β i = β' := by
    apply RingOfIntegers.ext
    change g (ι s * (1 - r) / ι c) = ι s * (1 - ζL ^ k * r) / ι c
    rw [map_div₀, map_mul, map_sub, map_one, hfix, hfix, hgr']
  have hβ'P : β' ∈ primeAbove L w := by
    rw [← hgβ, ← hgP]
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_smul_smul]
    exact hi
  have hdiff : β' - β i = algebraMap (𝓞 T) (𝓞 L) s * ⟨r, hrint r hr⟩ *
      algebraMap (𝓞 T) (𝓞 L) (G k) := by
    apply RingOfIntegers.ext
    change ι s * (1 - ζL ^ k * r) / ι c - ι s * (1 - r) / ι c =
      ((algebraMap (𝓞 T) (𝓞 L) s : 𝓞 L) : L) * r * ((algebraMap (𝓞 T) (𝓞 L) (G k) : 𝓞 L) : L)
    rw [hcoe, hcoe]
    have e : 1 - ζL ^ k = ι c * ι (G k) := by
      rw [← map_mul, ← hG, map_sub, map_one, map_pow]
    field_simp
    linear_combination (ι s * r) * e
  have hmem : algebraMap (𝓞 T) (𝓞 L) s * ⟨r, hrint r hr⟩ * algebraMap (𝓞 T) (𝓞 L) (G k) ∈
      primeAbove L w := by
    rw [← hdiff]
    exact Ideal.sub_mem _ hβ'P hi
  rcases hP.mem_or_mem hmem with h | h
  · rcases hP.mem_or_mem h with h | h
    · exact hsw ((hmemP s).mp h)
    · exact hrP r hr h
  · exact hP.ne_top (Ideal.eq_top_of_isUnit_mem _ h
      ((hGu k (Nat.pos_of_ne_zero hk0) hkp).map _))

end B0199.Moment.Arith
