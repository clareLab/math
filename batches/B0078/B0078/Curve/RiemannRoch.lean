module

public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Data.Finsupp.Pointwise
public import B0078.Curve.Degree

@[expose] public section

open Polynomial Module UniqueFactorizationMonoid
open scoped nonZeroDivisors WithZero

namespace B0078

noncomputable section

namespace Curve

open IsDedekindDomain

lemma finrank_span_singleton_le' {V : Type*} [AddCommGroup V] [Module ℂ V] (v : V) :
    finrank ℂ (Submodule.span ℂ {v}) ≤ 1 := by
  by_cases hv : v = 0
  · subst hv; rw [Submodule.span_zero_singleton, finrank_bot]; exact zero_le_one
  · rw [finrank_span_singleton hv]

lemma le_exp_of_lt_exp_add_one {x : ℤᵐ⁰} {n : ℤ} (h : x < WithZero.exp (n + 1)) :
    x ≤ WithZero.exp n := by
  rw [WithZero.exp_add] at h
  exact (WithZero.lt_mul_exp_iff_le WithZero.exp_ne_zero).mp h

abbrev Divisor : Type := Place →₀ ℤ

def deg : Divisor →+ ℤ := Finsupp.liftAddHom fun _ => AddMonoidHom.id ℤ

lemma deg_apply' (D : Divisor) : deg D = D.sum fun _ n => n := rfl

lemma deg_apply (D : Divisor) : deg D = ∑ q ∈ D.support, D q := by
  rw [deg_apply', Finsupp.sum]

@[simp] lemma deg_single (q : Place) (n : ℤ) : deg (Finsupp.single q n) = n := by
  simp [deg]

lemma deg_nonneg {D : Divisor} (h : 0 ≤ D) : 0 ≤ deg D := by
  rw [deg_apply]
  exact Finset.sum_nonneg fun q _ => by simpa using Finsupp.le_def.mp h q

lemma eq_zero_of_nonneg_of_deg_eq_zero {D : Divisor} (h : 0 ≤ D) (hd : deg D = 0) : D = 0 := by
  rw [deg_apply] at hd
  ext q
  by_contra hq
  have h0 : ∀ i ∈ D.support, 0 ≤ D i := fun i _ => by simpa using Finsupp.le_def.mp h i
  have hpos : 0 < D q := lt_of_le_of_ne (by simpa using Finsupp.le_def.mp h q) (Ne.symm hq)
  have := Finset.sum_pos' h0 ⟨q, Finsupp.mem_support_iff.mpr hq, hpos⟩
  simp only [Finsupp.coe_zero, Pi.zero_apply] at hq
  omega

lemma exists_pos_of_nonneg_of_deg_pos {D : Divisor} (h : 0 ≤ D) (hd : 0 < deg D) :
    ∃ q, 0 < D q := by
  by_contra hc
  push Not at hc
  have : D = 0 := by
    ext q; exact le_antisymm (hc q) (by simpa using Finsupp.le_def.mp h q)
  rw [this, map_zero] at hd
  exact lt_irrefl _ hd

def ord (q : Place) (f : K) : ℤ := -WithZero.log (val q f)

lemma val_eq_exp_ord (q : Place) {f : K} (hf : f ≠ 0) : val q f = WithZero.exp (-ord q f) := by
  rw [ord, neg_neg, WithZero.exp_log ((Valuation.ne_zero_iff _).mpr hf)]

lemma ord_mul (q : Place) {f g : K} (hf : f ≠ 0) (hg : g ≠ 0) :
    ord q (f * g) = ord q f + ord q g := by
  rw [ord, ord, ord, Valuation.map_mul,
    WithZero.log_mul ((Valuation.ne_zero_iff _).mpr hf) ((Valuation.ne_zero_iff _).mpr hg)]
  ring

lemma ord_inv (q : Place) (f : K) : ord q f⁻¹ = -ord q f := by
  rw [ord, ord, map_inv₀, WithZero.log_inv, neg_neg]

lemma val_le_exp_iff (q : Place) {f : K} (hf : f ≠ 0) (n : ℤ) :
    val q f ≤ WithZero.exp n ↔ -ord q f ≤ n := by
  rw [val_eq_exp_ord q hf, WithZero.exp_le_exp]

def divOf (f : K) : Divisor :=
  Finsupp.ofSupportFinite (fun q => ord q f) (by
    by_cases hf : f = 0
    · subst hf
      convert Set.finite_empty
      ext q
      simp [ord]
    · apply (finite_val_ne_one hf).subset
      intro q hq
      simp only [Function.mem_support, ne_eq] at hq
      simp only [Set.mem_ofPred_eq]
      intro h1
      apply hq
      rw [ord, h1, WithZero.log_one, neg_zero])

@[simp] lemma divOf_apply (f : K) (q : Place) : divOf f q = ord q f := rfl

lemma divOf_mul {f g : K} (hf : f ≠ 0) (hg : g ≠ 0) : divOf (f * g) = divOf f + divOf g := by
  ext q; simp [ord_mul q hf hg]

lemma divOf_inv (f : K) : divOf f⁻¹ = -divOf f := by
  ext q; simp [ord_inv]

abbrev oD : Divisor := Finsupp.single none 1

def L (D : Divisor) : Submodule ℂ K where
  carrier := {f | ∀ q, val q f ≤ WithZero.exp (D q)}
  zero_mem' q := by simp
  add_mem' {f g} hf hg q := (Valuation.map_add _ f g).trans (max_le (hf q) (hg q))
  smul_mem' c f hf q := (val_smul q c f).trans (hf q)

lemma mem_L {D : Divisor} {f : K} : f ∈ L D ↔ ∀ q, val q f ≤ WithZero.exp (D q) := Iff.rfl

lemma mem_L_iff {D : Divisor} {f : K} (hf : f ≠ 0) : f ∈ L D ↔ 0 ≤ divOf f + D := by
  rw [mem_L, Finsupp.le_def]
  refine forall_congr' fun q => ?_
  rw [val_le_exp_iff q hf]
  simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_add, Pi.add_apply, divOf_apply]
  omega

lemma L_mono {D D' : Divisor} (h : D ≤ D') : L D ≤ L D' := fun _f hf q =>
  (hf q).trans (WithZero.exp_le_exp.mpr (Finsupp.le_def.mp h q))

lemma mul_mem_L {D E : Divisor} {f g : K} (hf : f ∈ L D) (hg : g ∈ L E) : f * g ∈ L (D + E) :=
  fun q => by
    rw [Valuation.map_mul, Finsupp.coe_add, Pi.add_apply, WithZero.exp_add]
    exact mul_le_mul' (hf q) (hg q)

lemma self_mem_L_neg_divOf {h : K} (hh : h ≠ 0) : h ∈ L (-divOf h) := fun q => by
  rw [val_eq_exp_ord q hh]; simp

lemma algebraMap_C_mem_L {D : Divisor} (hD : 0 ≤ D) (c : ℂ) : algebraMap ℂ K c ∈ L D := fun q =>
  (val_algebraMap_C_le_one q c).trans (by
    rw [← WithZero.exp_zero, WithZero.exp_le_exp]; simpa using Finsupp.le_def.mp hD q)

def mulEquiv {h : K} (hh : h ≠ 0) (D : Divisor) : L D ≃ₗ[ℂ] L (D - divOf h) where
  toFun f := ⟨h * f.1, by
    have := mul_mem_L (self_mem_L_neg_divOf hh) f.2
    rwa [neg_add_eq_sub] at this⟩
  invFun g := ⟨h⁻¹ * g.1, by
    have := mul_mem_L (self_mem_L_neg_divOf (inv_ne_zero hh)) g.2
    rwa [divOf_inv, neg_neg, add_sub_cancel] at this⟩
  map_add' f g := by ext; simp [mul_add]
  map_smul' c f := by ext; simp
  left_inv f := by ext; simp [inv_mul_cancel_left₀ hh]
  right_inv g := by ext; simp [mul_inv_cancel_left₀ hh]

lemma ord_some_algebraMap {a : R} (ha : a ≠ 0) (v : HeightOneSpectrum R) :
    ord (some v) (algebraMap R K a) =
      Multiset.count v.asIdeal (normalizedFactors (Ideal.span {a} : Ideal R)) := by
  have hspan : (Ideal.span {a} : Ideal R) ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact ha
  rw [ord, val_some, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_def, ite_eq_right ha, WithZero.log_exp, neg_neg,
    Ideal.count_associates_factors_eq hspan v.isPrime v.ne_bot]

lemma ord_none_algebraMap {a : R} (ha : a ≠ 0) : ord none (algebraMap R K a) = -(degN a : ℤ) := by
  rw [ord, val_none, vInf_algebraMap, vR_apply ha, WithZero.log_exp]

lemma sum_affine_ord {a : R} (ha : a ≠ 0) :
    ((divOf (algebraMap R K a)).some.sum fun _ n => n) = (degN a : ℤ) := by
  classical
  have hspan : (Ideal.span {a} : Ideal R) ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact ha
  set M := normalizedFactors (Ideal.span {a} : Ideal R)
  have hval (v : HeightOneSpectrum R) :
      (divOf (algebraMap R K a)).some v = (Multiset.count v.asIdeal M : ℤ) := by
    rw [Finsupp.some_apply, divOf_apply, ord_some_algebraMap ha]
  rw [Finsupp.sum, ← finrank_quotient_span ha, finrank_quotient hspan,
      ← Multiset.toFinset_sum_count_eq,
    Nat.cast_sum]
  refine Finset.sum_nbij (fun v => v.asIdeal) ?_ ?_ ?_ ?_
  · intro v hv
    rw [Finsupp.mem_support_iff, hval] at hv
    rw [Multiset.mem_toFinset]
    exact Multiset.count_ne_zero.mp (by exact_mod_cast hv)
  · intro v _ w _ h
    exact HeightOneSpectrum.ext h
  · intro P hP
    rw [Finset.mem_coe, Multiset.mem_toFinset] at hP
    have hprime := prime_of_normalized_factor P hP
    refine ⟨⟨P, Ideal.isPrime_of_prime hprime, hprime.ne_zero⟩, ?_, rfl⟩
    rw [Finset.mem_coe, Finsupp.mem_support_iff, hval]
    exact_mod_cast Multiset.count_ne_zero.mpr hP
  · intro v _
    rw [hval]

lemma deg_divOf_algebraMap {a : R} (ha : a ≠ 0) : deg (divOf (algebraMap R K a)) = 0 := by
  rw [deg_apply', Finsupp.sum_option_index _ (fun _ n => n) (fun _ => rfl) (fun _ _ _ => rfl),
    sum_affine_ord ha, divOf_apply, ord_none_algebraMap ha]
  ring

theorem deg_divOf {f : K} (hf : f ≠ 0) : deg (divOf f) = 0 := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) f
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have ha0 : a ≠ 0 := by rintro rfl; simp at hf
  have haK : algebraMap R K a ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr ha0
  have hbK : algebraMap R K b ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hb0
  rw [div_eq_mul_inv, divOf_mul haK (inv_ne_zero hbK), divOf_inv, map_add, map_neg,
    deg_divOf_algebraMap ha0, deg_divOf_algebraMap hb0, neg_zero, add_zero]

lemma mem_L_single_none_iff (n : ℕ) (f : K) :
    f ∈ L (Finsupp.single none (n : ℤ)) ↔ ∃ r ∈ Rle n, algebraMap R K r = f := by
  constructor
  · intro hf
    obtain ⟨r, rfl⟩ := mem_range_of_val_le_one fun v => by
      simpa [Finsupp.single_apply] using hf (some v)
    refine ⟨r, ?_, rfl⟩
    have h := hf none
    rw [val_none, vInf_algebraMap, Finsupp.single_eq_same] at h
    rw [mem_Rle_iff]
    by_cases hr : r = 0
    · rw [hr, degN_zero]; exact Nat.zero_le _
    · rw [vR_apply hr, WithZero.exp_le_exp] at h; exact_mod_cast h
  · rintro ⟨r, hr, rfl⟩ q
    cases q with
    | none =>
      rw [val_none, vInf_algebraMap, Finsupp.single_eq_same]
      by_cases hr0 : r = 0
      · simp [hr0]
      · rw [vR_apply hr0, WithZero.exp_le_exp]; exact_mod_cast (mem_Rle_iff r n).mp hr
    | some v =>
      rw [Finsupp.single_eq_of_ne (Option.some_ne_none v), WithZero.exp_zero]
      exact val_some_algebraMap_le_one v r

def toK : R →ₗ[ℂ] K := (IsScalarTower.toAlgHom ℂ R K).toLinearMap

lemma toK_apply (r : R) : toK r = algebraMap R K r := rfl

lemma toK_injective : Function.Injective toK := IsFractionRing.injective R K

lemma L_single_none (n : ℕ) : L (Finsupp.single none (n : ℤ)) = (Rle n).map toK := by
  ext f
  rw [mem_L_single_none_iff, Submodule.mem_map]
  rfl

lemma finrank_L_single_none (n : ℕ) :
    finrank ℂ (L (Finsupp.single none (n : ℤ))) = finrank ℂ (Rle n) := by
  rw [L_single_none]
  exact (Submodule.equivMapOfInjective toK toK_injective (Rle n)).finrank_eq.symm

instance (n : ℕ) : FiniteDimensional ℂ (L (Finsupp.single none (n : ℤ))) := by
  rw [L_single_none]; infer_instance

lemma exists_sub_divOf_le (D : Divisor) :
    ∃ (h : K) (n : ℕ), h ≠ 0 ∧ D - divOf h ≤ Finsupp.single none (n : ℤ) := by
  classical
  let S : Finset (HeightOneSpectrum R) := D.some.support
  let J : Ideal R := ∏ v ∈ S, v.asIdeal ^ (D (some v)).toNat
  have hJ : J ≠ ⊥ := by
    rw [← Ideal.zero_eq_bot]
    exact Finset.prod_ne_zero_iff.mpr fun v _ => pow_ne_zero _ v.ne_bot
  obtain ⟨a, haJ, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ
  have haK : algebraMap R K a ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr ha0
  refine ⟨algebraMap R K a, (D none + degN a).toNat, haK, ?_⟩
  rw [Finsupp.le_def]
  intro q
  simp only [Finsupp.coe_sub, Pi.sub_apply, divOf_apply]
  cases q with
  | none =>
    rw [Finsupp.single_eq_same, ord_none_algebraMap ha0]
    omega
  | some w =>
    rw [Finsupp.single_eq_of_ne (Option.some_ne_none w)]
    by_cases hw : w ∈ S
    · have hmem : a ∈ w.asIdeal ^ (D (some w)).toNat :=
        (Ideal.prod_le_inf.trans (Finset.inf_le hw)) haJ
      have hv := (w.intValuation_le_pow_iff_mem a _).mpr hmem
      rw [← HeightOneSpectrum.valuation_of_algebraMap (K := K), ← val_some,
        val_eq_exp_ord _ haK, WithZero.exp_le_exp] at hv
      omega
    · have hD : D (some w) = 0 := by
        simpa [S, Finsupp.mem_support_iff, Finsupp.some_apply] using hw
      have hv := val_some_algebraMap_le_one w a
      rw [val_eq_exp_ord _ haK, ← WithZero.exp_zero, WithZero.exp_le_exp] at hv
      omega

instance (D : Divisor) : FiniteDimensional ℂ (L D) := by
  obtain ⟨h, n, hh, hle⟩ := exists_sub_divOf_le D
  have : FiniteDimensional ℂ (L (D - divOf h)) :=
    Submodule.finiteDimensional_of_le (L_mono hle)
  exact LinearEquiv.finiteDimensional (mulEquiv hh D).symm

lemma finrank_L_sub_divOf (D : Divisor) {h : K} (hh : h ≠ 0) :
    finrank ℂ (L (D - divOf h)) = finrank ℂ (L D) :=
  (mulEquiv hh D).finrank_eq.symm

lemma eq_exp_of_mem_add_single {D : Divisor} {q : Place} {f : K}
    (hf : f ∈ L (D + Finsupp.single q 1)) (hfD : f ∉ L D) : val q f = WithZero.exp (D q + 1) := by
  have hf0 : f ≠ 0 := fun h => hfD (h ▸ Submodule.zero_mem _)
  have hq : ¬ val q f ≤ WithZero.exp (D q) := by
    intro hle
    apply hfD
    intro q'
    by_cases hq' : q' = q
    · exact hq' ▸ hle
    · have := hf q'
      rwa [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_of_ne hq', add_zero] at this
  have h1 := hf q
  rw [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same] at h1
  rw [val_eq_exp_ord q hf0, WithZero.exp_le_exp] at h1 hq
  rw [val_eq_exp_ord q hf0, WithZero.exp_inj]
  omega

lemma L_add_single_le (D : Divisor) (q : Place) :
    ∃ g : K, L (D + Finsupp.single q 1) ≤ L D ⊔ Submodule.span ℂ {g} := by
  by_cases hsub : L (D + Finsupp.single q 1) ≤ L D
  · exact ⟨0, hsub.trans le_sup_left⟩
  obtain ⟨g, hg, hgD⟩ := Set.not_subset.mp hsub
  refine ⟨g, fun f hf => ?_⟩
  by_cases hfD : f ∈ L D
  · exact Submodule.mem_sup_left hfD
  have hg0 : g ≠ 0 := fun h => hgD (h ▸ Submodule.zero_mem _)
  have hvf := eq_exp_of_mem_add_single hf hfD
  have hvg := eq_exp_of_mem_add_single hg hgD
  have hvgne : val q g ≠ 0 := by rw [hvg]; exact WithZero.exp_ne_zero
  have hu : val q (f / g) ≤ 1 := by rw [map_div₀, hvf, hvg, div_self WithZero.exp_ne_zero]
  obtain ⟨c, hc⟩ := exists_val_sub_lt q hu
  have hmem : f - c • g ∈ L D := by
    intro q'
    by_cases hq' : q' = q
    · subst hq'
      have hfg : f - c • g = (f / g - algebraMap ℂ K c) * g := by
        rw [Algebra.smul_def, sub_mul, div_mul_cancel₀ f hg0]
      have hlt : val q' (f - c • g) < WithZero.exp (D q' + 1) := by
        rw [hfg, Valuation.map_mul, ← hvg]
        exact mul_lt_of_lt_one_left (zero_lt_iff.mpr hvgne) hc
      exact le_exp_of_lt_exp_add_one hlt
    · have h1 := hf q'
      have h2 := hg q'
      rw [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_of_ne hq', add_zero] at h1 h2
      exact (Valuation.map_sub _ _ _).trans (max_le h1 ((val_smul q' c g).trans h2))
  have : f = (f - c • g) + c • g := by abel
  rw [this]
  exact Submodule.add_mem_sup hmem (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self g))

lemma finrank_L_add_single_le (D : Divisor) (q : Place) :
    finrank ℂ (L (D + Finsupp.single q 1)) ≤ finrank ℂ (L D) + 1 := by
  obtain ⟨g, hg⟩ := L_add_single_le D q
  calc finrank ℂ (L (D + Finsupp.single q 1)) ≤ finrank ℂ ↥(L D ⊔ Submodule.span ℂ {g}) :=
        Submodule.finrank_mono hg
    _ ≤ finrank ℂ (L D) + finrank ℂ (Submodule.span ℂ {g}) :=
        Submodule.finrank_add_le_finrank_add_finrank _ _
    _ ≤ finrank ℂ (L D) + 1 := by
        gcongr; exact finrank_span_singleton_le' g

def rr (D : Divisor) : ℤ := deg D + 1 - finrank ℂ (L D)

lemma rr_le_rr_add_single (D : Divisor) (q : Place) : rr D ≤ rr (D + Finsupp.single q 1) := by
  have := finrank_L_add_single_le D q
  unfold rr; rw [map_add, deg_single]; omega

lemma rr_mono {D D' : Divisor} (h : D ≤ D') : rr D ≤ rr D' := by
  suffices key : ∀ n : ℕ, ∀ E : Divisor, 0 ≤ E → deg E = n → ∀ D, rr D ≤ rr (D + E) by
    have hE : 0 ≤ D' - D := by rw [Finsupp.le_def] at h ⊢; intro q; simpa using h q
    have := key (deg (D' - D)).toNat (D' - D) hE (Int.toNat_of_nonneg (deg_nonneg hE)).symm D
    rwa [add_sub_cancel] at this
  intro n
  induction n with
  | zero =>
    intro E hE hd D
    rw [eq_zero_of_nonneg_of_deg_eq_zero hE (by exact_mod_cast hd), add_zero]
  | succ n ih =>
    intro E hE hd D
    obtain ⟨q, hq⟩ := exists_pos_of_nonneg_of_deg_pos hE (by rw [hd]; positivity)
    have hE' : 0 ≤ E - Finsupp.single q 1 := by
      rw [Finsupp.le_def]; intro q'
      by_cases hq' : q' = q
      · subst hq'; simp; omega
      · simpa [Finsupp.single_eq_of_ne hq'] using Finsupp.le_def.mp hE q'
    have hd' : deg (E - Finsupp.single q 1) = n := by
      rw [map_sub, deg_single, hd]; push_cast; ring
    calc rr D ≤ rr (D + (E - Finsupp.single q 1)) := ih _ hE' hd' D
      _ ≤ rr (D + (E - Finsupp.single q 1) + Finsupp.single q 1) := rr_le_rr_add_single _ q
      _ = rr (D + E) := by rw [add_assoc, sub_add_cancel]

lemma rr_sub_divOf (D : Divisor) {h : K} (hh : h ≠ 0) : rr (D - divOf h) = rr D := by
  unfold rr; rw [finrank_L_sub_divOf D hh, map_sub, deg_divOf hh, sub_zero]

lemma rr_single_none_le (n : ℕ) : rr (Finsupp.single none (n : ℤ)) ≤ 1 := by
  unfold rr
  rw [deg_single, finrank_L_single_none]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [finrank_Rle_zero]; norm_num
  · rw [finrank_Rle_of_pos hn]; omega

lemma deg_le_finrank_L (D : Divisor) : deg D ≤ finrank ℂ (L D) := by
  obtain ⟨h, n, hh, hle⟩ := exists_sub_divOf_le D
  have h1 := (rr_mono hle).trans (rr_single_none_le n)
  rw [rr_sub_divOf D hh] at h1
  unfold rr at h1; omega

lemma L_single_none_one_le : L (Finsupp.single none 1) ≤ Submodule.span ℂ {1} := by
  intro f hf
  rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, mem_L_single_none_iff] at hf
  obtain ⟨r, hr, rfl⟩ := hf
  obtain ⟨c, rfl⟩ := eq_algebraMap_of_degN_le_one ((mem_Rle_iff r 1).mp hr)
  refine Submodule.mem_span_singleton.mpr ⟨c, ?_⟩
  rw [Algebra.smul_def, mul_one, ← IsScalarTower.algebraMap_apply]

lemma one_mem_L {D : Divisor} (hD : 0 ≤ D) : (1 : K) ∈ L D := by
  simpa using algebraMap_C_mem_L hD 1

lemma single_nonneg (q : Place) : (0 : Divisor) ≤ Finsupp.single q 1 := by
  rw [Finsupp.le_def]; intro q'; by_cases h : q' = q <;> simp [h]

lemma L_single_le (q : Place) : L (Finsupp.single q 1) ≤ Submodule.span ℂ {1} := by
  cases q with
  | none => exact L_single_none_one_le
  | some v =>
    intro f hf
    have hfo : val none f ≤ 1 := by
      simpa [Finsupp.single_apply] using hf none
    obtain ⟨c, hc⟩ := exists_val_sub_lt none hfo
    set g := f - algebraMap ℂ K c with hg_def
    suffices hg : g = 0 by
      rw [sub_eq_zero] at hg
      rw [hg]
      exact Submodule.mem_span_singleton.mpr ⟨c, by rw [Algebra.smul_def, mul_one]⟩
    by_contra hg0
    have hgL : g ∈ L (Finsupp.single (some v) 1) :=
      Submodule.sub_mem _ hf (algebraMap_C_mem_L (single_nonneg _) c)
    have hgE : g ∈ L (Finsupp.single (some v) 1 - Finsupp.single none 1) := by
      intro q
      cases q with
      | none =>
        have h1 : val none g < WithZero.exp 0 := by rw [WithZero.exp_zero]; exact hc
        simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (Option.some_ne_none v).symm, zero_sub]
        rw [val_eq_exp_ord _ hg0, WithZero.exp_lt_exp] at h1
        rw [val_eq_exp_ord _ hg0, WithZero.exp_le_exp]
        omega
      | some w =>
        simpa [Finsupp.single_apply] using hgL (some w)
    have hdeg : deg (Finsupp.single (some v) 1 - Finsupp.single none 1) = 0 := by
      simp
    have hdiv : divOf g + (Finsupp.single (some v) 1 - Finsupp.single none 1) = 0 :=
      eq_zero_of_nonneg_of_deg_eq_zero ((mem_L_iff hg0).mp hgE)
        (by rw [map_add, deg_divOf hg0, hdeg, add_zero])
    have hinv : g⁻¹ ∈ L (Finsupp.single none 1) := by
      rw [mem_L_iff (inv_ne_zero hg0), divOf_inv]
      have : -divOf g = Finsupp.single (some v) 1 - Finsupp.single none 1 :=
        neg_eq_of_add_eq_zero_right hdiv
      rw [this, sub_add_cancel]
      exact single_nonneg _
    obtain ⟨c', hc'⟩ := Submodule.mem_span_singleton.mp (L_single_none_one_le hinv)
    have hc'0 : c' ≠ 0 := by
      rintro rfl; rw [zero_smul] at hc'; exact inv_ne_zero hg0 hc'.symm
    have : val none g = 1 := by
      have h0 : g⁻¹ = algebraMap ℂ K c' := by rw [← hc', Algebra.smul_def, mul_one]
      have h1 : g = algebraMap ℂ K c'⁻¹ := by rw [map_inv₀, ← h0, inv_inv]
      rw [h1]; exact val_algebraMap_C none (inv_ne_zero hc'0)
    rw [this] at hc
    exact lt_irrefl _ hc

lemma finrank_L_single (q : Place) : finrank ℂ (L (Finsupp.single q 1)) = 1 := by
  apply le_antisymm
  · calc finrank ℂ (L (Finsupp.single q 1)) ≤ finrank ℂ (Submodule.span ℂ {(1 : K)}) :=
          Submodule.finrank_mono (L_single_le q)
      _ ≤ 1 := finrank_span_singleton_le' 1
  · rw [Nat.one_le_iff_ne_zero, Ne, Submodule.finrank_eq_zero]
    intro h
    have := one_mem_L (single_nonneg q)
    rw [h, Submodule.mem_bot] at this
    exact one_ne_zero this

theorem L_eq_bot_of_deg_neg {D : Divisor} (hD : deg D < 0) : L D = ⊥ := by
  rw [eq_bot_iff]
  intro f hf
  rw [Submodule.mem_bot]
  by_contra hf0
  have := deg_nonneg ((mem_L_iff hf0).mp hf)
  rw [map_add, deg_divOf hf0, zero_add] at this
  omega

theorem finrank_L {D : Divisor} (hD : 1 ≤ deg D) : (finrank ℂ (L D) : ℤ) = deg D := by
  have hlow := deg_le_finrank_L D
  apply le_antisymm _ hlow
  have hpos : L D ≠ ⊥ := by
    intro h; rw [h, finrank_bot] at hlow; push_cast at hlow; omega
  obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hpos
  have hD' := (mem_L_iff hf0).mp hf
  have hdeg' : deg (divOf f + D) = deg D := by rw [map_add, deg_divOf hf0, zero_add]
  obtain ⟨q, hq⟩ := exists_pos_of_nonneg_of_deg_pos hD' (by omega)
  have hle : Finsupp.single q 1 ≤ divOf f + D := by
    rw [Finsupp.le_def]; intro q'
    by_cases h : q' = q
    · subst h; simp only [Finsupp.single_eq_same]; omega
    · simpa [Finsupp.single_eq_of_ne h] using Finsupp.le_def.mp hD' q'
  have h1 := rr_mono hle
  have h2 : rr (divOf f + D) = rr D := by
    have := rr_sub_divOf D (inv_ne_zero hf0)
    rwa [divOf_inv, sub_neg_eq_add, add_comm] at this
  have h3 : rr (Finsupp.single q 1) = 1 := by
    unfold rr; rw [deg_single, finrank_L_single]; norm_num
  rw [h2, h3] at h1
  unfold rr at h1; omega

theorem L_sub_single_lt {D : Divisor} (hD : 2 ≤ deg D) (q : Place) :
    L (D - Finsupp.single q 1) < L D := by
  have hle : L (D - Finsupp.single q 1) ≤ L D := L_mono (by
    rw [Finsupp.le_def]; intro q'
    simp only [Finsupp.coe_sub, Pi.sub_apply]
    have := Finsupp.le_def.mp (single_nonneg q) q'
    simp only [Finsupp.coe_zero, Pi.zero_apply] at this
    omega)
  refine lt_of_le_of_ne hle fun h => ?_
  have h1 := finrank_L (D := D - Finsupp.single q 1) (by rw [map_sub, deg_single]; omega)
  have h2 := finrank_L (D := D) (by omega)
  rw [h] at h1
  rw [h1, map_sub, deg_single] at h2
  omega

end Curve

end

end B0078
