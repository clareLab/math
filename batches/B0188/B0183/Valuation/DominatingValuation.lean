module

public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.Localization.Submodule

public import Mathlib.RingTheory.Valuation.LocalSubring

@[expose] public section

noncomputable section

namespace B0183

universe u

open IsLocalRing

section Length

variable {T : Type u} [CommRing T] [IsDomain T]

theorem length_quotient_span_pow {x : T} (hx : x ≠ 0) (n : ℕ) :
    Module.length T (T ⧸ Ideal.span {x ^ n}) = n * Module.length T (T ⧸ Ideal.span {x}) := by
  induction n with
  | zero =>
    have : Subsingleton (T ⧸ Ideal.span {x ^ 0}) :=
      Ideal.Quotient.subsingleton_iff.mpr (by rw [pow_zero, Ideal.span_singleton_one])
    rw [Module.length_eq_zero, Nat.cast_zero, zero_mul]
  | succ n ih =>
    let f : T ⧸ Ideal.span {x ^ n} →ₗ[T] T ⧸ Ideal.span {x ^ (n + 1)} :=
      Submodule.mapQ _ _ (LinearMap.mulLeft T x) fun y hy => by
        rw [Submodule.mem_comap, LinearMap.mulLeft_apply, Ideal.mem_span_singleton, pow_succ']
        exact mul_dvd_mul_left x (Ideal.mem_span_singleton.mp hy)
    let g : T ⧸ Ideal.span {x ^ (n + 1)} →ₗ[T] T ⧸ Ideal.span {x} :=
      Submodule.mapQ _ _ LinearMap.id fun y hy => by
        rw [Submodule.mem_comap, LinearMap.id_apply, Ideal.mem_span_singleton]
        exact (dvd_pow_self x n.succ_ne_zero).trans (Ideal.mem_span_singleton.mp hy)
    have hf : Function.Injective f := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro z hz
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      rw [LinearMap.mem_ker, Submodule.mapQ_apply, LinearMap.mulLeft_apply,
        Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton, pow_succ'] at hz
      rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton]
      exact (mul_dvd_mul_iff_left hx).mp hz
    have hg : Function.Surjective g := by
      intro z
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      exact ⟨Submodule.Quotient.mk y, by rw [Submodule.mapQ_apply, LinearMap.id_apply]⟩
    have hfg : Function.Exact f g := by
      intro z
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      rw [Submodule.mapQ_apply, LinearMap.id_apply, Submodule.Quotient.mk_eq_zero,
        Ideal.mem_span_singleton]
      constructor
      · rintro ⟨c, rfl⟩
        exact ⟨Submodule.Quotient.mk c, by rw [Submodule.mapQ_apply, LinearMap.mulLeft_apply]⟩
      · rintro ⟨w, hw⟩
        obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ w
        rw [Submodule.mapQ_apply, LinearMap.mulLeft_apply, Submodule.Quotient.eq,
          Ideal.mem_span_singleton] at hw
        have h := (dvd_mul_right x c).sub ((dvd_pow_self x n.succ_ne_zero).trans hw)
        rwa [sub_sub_cancel] at h
    rw [Module.length_eq_add_of_exact f g hf hg hfg, ih]
    push_cast
    ring

omit [IsDomain T] in
theorem card_le_length {M : Type*} [AddCommGroup M] [Module T M] {ι : Type*} [LinearOrder ι]
    (S : Finset ι) (I : ι → Submodule T M) (hmono : ∀ s ∈ S, ∀ s' ∈ S, s < s' → I s < I s')
    (hpos : ∀ s ∈ S, ⊥ < I s) : (S.card : ℕ∞) ≤ Module.length T M := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  have key : ∀ S' : Finset ι, S' ⊆ S → ∀ s₀ ∈ S', (∀ s ∈ S', s ≤ s₀) →
      (S'.card : ℕ∞) ≤ Order.height (I s₀) := by
    intro S'
    refine Finset.induction_on_max S' (fun _ s₀ hs₀ => by simp at hs₀) ?_
    intro a S' ha ih hsub s₀ hs₀ hmax
    have hs₀a : s₀ = a := by
      rcases Finset.mem_insert.mp hs₀ with h | h
      · exact h
      · exact absurd (hmax a (Finset.mem_insert_self _ _)) (not_le.mpr (ha s₀ h))
    rw [hs₀a]
    have hnot : a ∉ S' := fun h => lt_irrefl _ (ha a h)
    rw [Finset.card_insert_of_notMem hnot]
    rcases S'.eq_empty_or_nonempty with rfl | hne
    · have := Order.height_add_one_le (hpos a (hsub (Finset.mem_insert_self _ _)))
      simpa using this
    · have ha' : S'.max' hne ∈ S' := S'.max'_mem hne
      have h1 := ih (fun s hs => hsub (Finset.mem_insert_of_mem hs)) _ ha'
        (fun s hs => S'.le_max' s hs)
      have h2 := Order.height_add_one_le (hmono _ (hsub (Finset.mem_insert_of_mem ha')) a
        (hsub (Finset.mem_insert_self _ _)) (ha _ ha'))
      push_cast
      exact (add_le_add h1 le_rfl).trans h2
  rw [Module.length_eq_height]
  exact (key S le_rfl _ (S.max'_mem hS) (fun s hs => S.le_max' s hs)).trans
    (Order.height_mono le_top)

end Length

section DimensionOne

variable {T : Type u} [CommRing T] [IsDomain T] [IsNoetherianRing T] [IsLocalRing T]

theorem exists_pow_mem_span_of_mem_minimalPrimes {x : T}
    (hmin : maximalIdeal T ∈ (Ideal.span {x}).minimalPrimes) {a : T} (ha : a ≠ 0) :
    ∃ k : ℕ, x ^ k ∈ Ideal.span {a} := by
  have : (Ideal.span {x}).IsPrincipal := ⟨⟨x, rfl⟩⟩
  have hht := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes_of_isLocalRing _ hmin
  have hx : x ∈ (Ideal.span {a}).radical := by
    rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
    rintro Q ⟨hQa, hQ⟩
    by_contra hxQ
    have hlt : Q < maximalIdeal T := lt_of_le_of_ne (le_maximalIdeal hQ.ne_top) fun h => by
      rw [← h] at hmin
      exact hxQ (hmin.1.2 (Ideal.mem_span_singleton_self x))
    have hbot : (⊥ : Ideal T) < Q := bot_lt_iff_ne_bot.mpr fun h => by
      rw [h] at hQa
      exact ha ((Submodule.mem_bot T).mp (hQa (Ideal.mem_span_singleton_self a)))
    have h1 := Ideal.height_add_one_le_of_lt_of_isPrime hbot
    have h2 := Ideal.height_add_one_le_of_lt_of_isPrime hlt
    rw [Ideal.height_bot, zero_add] at h1
    have h3 : (1 : ℕ∞) + 1 ≤ 1 := (add_le_add h1 le_rfl).trans (h2.trans hht)
    norm_num at h3
  exact hx

omit [IsDomain T] in
theorem length_quotient_ne_top {x : T}
    (hmin : maximalIdeal T ∈ (Ideal.span {x}).minimalPrimes) :
    Module.length T (T ⧸ Ideal.span {x}) ≠ ⊤ := by
  have := IsLocalRing.quotient_artinian_of_mem_minimalPrimes_of_isLocalRing _ hmin
  rw [Module.length_eq_of_surjective (R := T ⧸ Ideal.span {x}) Ideal.Quotient.mk_surjective]
  exact Module.length_ne_top

end DimensionOne

section Valuation

variable {T : Type u} [CommRing T] [IsDomain T] {K : Type u} [Field K] [Algebra T K]
  [IsFractionRing T K] (W : ValuationSubring K) (hW : ∀ t : T, algebraMap T K t ∈ W)

omit [IsDomain T] [IsFractionRing T K] in
include hW in
theorem valuation_algebraMap_le_one (t : T) : W.valuation (algebraMap T K t) ≤ 1 :=
  (W.valuation_le_one_iff _).mpr (hW t)

def valuationIdeal (s : W.ValueGroup) : Ideal T where
  carrier := {t | W.valuation (algebraMap T K t) ≤ s}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    rw [Set.mem_ofPred_eq, map_add]
    exact W.valuation.map_add_le ha hb
  smul_mem' c a ha := by
    rw [Set.mem_ofPred_eq, smul_eq_mul, map_mul, map_mul]
    exact (mul_le_of_le_one_left' (valuation_algebraMap_le_one W hW c)).trans ha

omit [IsFractionRing T K] in
include hW in
theorem card_le_mul_length {x : T} (hx : x ≠ 0) (n : ℕ) (S : Finset W.ValueGroup)
    (hS : ∀ s ∈ S, W.valuation (algebraMap T K x) ^ n < s ∧
      ∃ t : T, W.valuation (algebraMap T K t) = s) :
    (S.card : ℕ∞) ≤ n * Module.length T (T ⧸ Ideal.span {x}) := by
  rw [← length_quotient_span_pow hx n]
  set J := Ideal.span {x ^ n}
  have hJ : ∀ s ∈ S, J ≤ valuationIdeal W hW s := by
    intro s hs y hy
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hy
    show W.valuation (algebraMap T K (c * x ^ n)) ≤ s
    rw [map_mul, map_pow, map_mul, map_pow]
    exact (mul_le_of_le_one_left' (valuation_algebraMap_le_one W hW c)).trans (hS s hs).1.le
  refine card_le_length S (fun s => Submodule.map J.mkQ (valuationIdeal W hW s)) ?_ ?_
  · intro s hs s' hs' hlt
    have hle : valuationIdeal W hW s ≤ valuationIdeal W hW s' := fun t ht =>
      show W.valuation (algebraMap T K t) ≤ s' from
        (show W.valuation (algebraMap T K t) ≤ s from ht).trans hlt.le
    refine lt_of_le_of_ne (Submodule.map_mono hle) fun he => ?_
    have he' := congrArg (Submodule.comap J.mkQ) he
    rw [Submodule.comap_map_mkQ, Submodule.comap_map_mkQ, sup_eq_right.mpr (hJ s hs),
      sup_eq_right.mpr (hJ s' hs')] at he'
    obtain ⟨t, ht⟩ := (hS s' hs').2
    have hmem : t ∈ valuationIdeal W hW s' :=
      show W.valuation (algebraMap T K t) ≤ s' from ht.le
    rw [← he'] at hmem
    exact absurd (show W.valuation (algebraMap T K t) ≤ s from hmem) (not_le.mpr (ht ▸ hlt))
  · intro s hs
    obtain ⟨t, ht⟩ := (hS s hs).2
    refine bot_lt_iff_ne_bot.mpr fun h => ?_
    have hmem : J.mkQ t ∈ Submodule.map J.mkQ (valuationIdeal W hW s) :=
      Submodule.mem_map_of_mem (show W.valuation (algebraMap T K t) ≤ s from ht.le)
    rw [h, Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hmem
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hmem
    have h1 := (hS s hs).1
    rw [← ht, map_mul, map_mul, map_pow, map_pow] at h1
    exact absurd h1 (not_lt.mpr (mul_le_of_le_one_left' (valuation_algebraMap_le_one W hW c)))

variable [IsNoetherianRing T] [IsLocalRing T] {x : T}
  (hmin : maximalIdeal T ∈ (Ideal.span {x}).minimalPrimes) (hx : x ≠ 0)
  (hξ : W.valuation (algebraMap T K x) < 1)

omit [IsFractionRing T K] in
include hW hmin in
theorem exists_pow_le_valuation {a : T} (ha : a ≠ 0) :
    ∃ k : ℕ, W.valuation (algebraMap T K x) ^ k ≤ W.valuation (algebraMap T K a) := by
  obtain ⟨k, hk⟩ := exists_pow_mem_span_of_mem_minimalPrimes hmin ha
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hk
  refine ⟨k, ?_⟩
  rw [← map_pow, ← map_pow, ← hc, map_mul, map_mul]
  exact mul_le_of_le_one_left' (valuation_algebraMap_le_one W hW c)

omit [IsDomain T] [IsNoetherianRing T] [IsLocalRing T] in
include hx in
theorem valuation_pos : 0 < W.valuation (algebraMap T K x) :=
  zero_lt_iff.mpr ((W.valuation.ne_zero_iff).mpr
    ((map_ne_zero_iff _ (IsFractionRing.injective T K)).mpr hx))

include hW hmin hx hξ in
theorem card_le_of_pairwise (Fs : Finset T) (hne : ∀ a ∈ Fs, a ≠ 0)
    (hpair : ∀ a ∈ Fs, ∀ b ∈ Fs, ∀ i j : ℕ,
      W.valuation (algebraMap T K a) * W.valuation (algebraMap T K x) ^ i =
        W.valuation (algebraMap T K b) * W.valuation (algebraMap T K x) ^ j → a = b) :
    Fs.card ≤ (Module.length T (T ⧸ Ideal.span {x})).toNat := by
  classical
  set ξ := W.valuation (algebraMap T K x)
  have hξ0 : 0 < ξ := valuation_pos W hx
  have hk : ∀ a ∈ Fs, ∃ k : ℕ, ξ ^ k ≤ W.valuation (algebraMap T K a) := fun a ha =>
    exists_pow_le_valuation W hW hmin (hne a ha)
  choose! k hk using hk
  set b := Fs.sup k + 1
  have hb : ∀ a ∈ Fs, ξ ^ b < W.valuation (algebraMap T K a) := fun a ha =>
    (pow_lt_pow_right_of_lt_one₀ hξ0 hξ (Nat.lt_succ_of_le (Finset.le_sup ha))).trans_le
      (hk a ha)
  set l := (Module.length T (T ⧸ Ideal.span {x})).toNat
  have hl : Module.length T (T ⧸ Ideal.span {x}) = l :=
    (ENat.natCast_toNat (length_quotient_ne_top hmin)).symm
  set m := b * l + 1 with hm
  set S := (Fs ×ˢ Finset.range m).image fun q => W.valuation (algebraMap T K q.1) * ξ ^ q.2
  have hcard : S.card = Fs.card * m := by
    rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_range]
    rintro ⟨a, i⟩ hai ⟨a', j⟩ haj he
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hai haj
    have h1 := hpair a hai.1 a' haj.1 i j he
    subst h1
    have hva : W.valuation (algebraMap T K a) ≠ 0 := (valuation_pos W (hne a hai.1)).ne'
    have h2 : ξ ^ i = ξ ^ j := mul_left_cancel₀ hva he
    exact Prod.ext rfl ((pow_right_strictAnti₀ hξ0 hξ).injective h2)
  have hbound := card_le_mul_length W hW hx (b + m) S fun s hs => by
    obtain ⟨⟨a, j⟩, hq, rfl⟩ := Finset.mem_image.mp hs
    simp only [Finset.mem_product, Finset.mem_range] at hq
    refine ⟨?_, a * x ^ j, by rw [map_mul, map_mul, map_pow, map_pow]⟩
    calc ξ ^ (b + m) ≤ ξ ^ (b + j) := (pow_le_pow_iff_right_of_lt_one₀ hξ0 hξ).mpr (by omega)
      _ = ξ ^ b * ξ ^ j := pow_add _ _ _
      _ < W.valuation (algebraMap T K a) * ξ ^ j :=
        mul_lt_mul_of_pos_right (hb a hq.1) (pow_pos hξ0 j)
  rw [hcard, hl] at hbound
  have h3 : Fs.card * m ≤ (b + m) * l := by exact_mod_cast hbound
  by_contra hc
  have h4 : (l + 1) * m ≤ Fs.card * m := Nat.mul_le_mul_right _ (not_le.mp hc)
  have h5 := h4.trans h3
  rw [hm] at h5
  nlinarith

include hW hmin hx hξ in
theorem exists_valuation_representatives :
    ∃ Rep : Finset T, (∀ r ∈ Rep, r ≠ 0) ∧ ∀ a : T, a ≠ 0 → ∃ r ∈ Rep, ∃ i j : ℕ,
      W.valuation (algebraMap T K a) * W.valuation (algebraMap T K x) ^ i =
        W.valuation (algebraMap T K r) * W.valuation (algebraMap T K x) ^ j := by
  classical
  set ξ := W.valuation (algebraMap T K x)
  set l := (Module.length T (T ⧸ Ideal.span {x})).toNat
  let P : ℕ → Prop := fun N => ∃ Fs : Finset T, (∀ a ∈ Fs, a ≠ 0) ∧
    (∀ a ∈ Fs, ∀ b ∈ Fs, ∀ i j : ℕ,
      W.valuation (algebraMap T K a) * ξ ^ i = W.valuation (algebraMap T K b) * ξ ^ j → a = b) ∧
    Fs.card = N
  have hP0 : P 0 := ⟨∅, by simp, by simp, rfl⟩
  obtain ⟨Fs, hne, hpair, hcard⟩ := Nat.findGreatest_spec (Nat.zero_le l) hP0
  refine ⟨Fs, hne, fun a ha => ?_⟩
  by_contra hcon
  simp only [not_exists, not_and] at hcon
  have haF : a ∉ Fs := fun h => hcon a h 0 0 rfl
  have hne' : ∀ b ∈ insert a Fs, b ≠ 0 := by
    intro b hb
    rcases Finset.mem_insert.mp hb with hba | hb'
    · exact hba ▸ ha
    · exact hne b hb'
  have hpair' : ∀ b ∈ insert a Fs, ∀ c ∈ insert a Fs, ∀ i j : ℕ,
      W.valuation (algebraMap T K b) * ξ ^ i = W.valuation (algebraMap T K c) * ξ ^ j →
        b = c := by
    intro b hb c hc i j he
    rcases Finset.mem_insert.mp hb with hba | hb' <;>
      rcases Finset.mem_insert.mp hc with hca | hc'
    · rw [hba, hca]
    · rw [hba] at he
      exact absurd he (hcon c hc' i j)
    · rw [hca] at he
      exact absurd he.symm (hcon b hb' j i)
    · exact hpair b hb' c hc' i j he
  have hle : Nat.findGreatest P l + 1 ≤ l := by
    rw [← hcard, ← Finset.card_insert_of_notMem haF]
    exact card_le_of_pairwise W hW hmin hx hξ _ hne' hpair'
  have hP : P (Nat.findGreatest P l + 1) :=
    ⟨insert a Fs, hne', hpair', by rw [Finset.card_insert_of_notMem haF, hcard]⟩
  have := Nat.le_findGreatest hle hP
  omega

include hmin hx in
theorem exists_valuation_mul_pow_eq {Rep : Finset T}
    (hRep : ∀ a : T, a ≠ 0 → ∃ r ∈ Rep, ∃ i j : ℕ,
      W.valuation (algebraMap T K a) * W.valuation (algebraMap T K x) ^ i =
        W.valuation (algebraMap T K r) * W.valuation (algebraMap T K x) ^ j)
    {y : K} (hy : y ≠ 0) : ∃ r ∈ Rep, ∃ i j : ℕ,
      W.valuation y * W.valuation (algebraMap T K x) ^ i =
        W.valuation (algebraMap T K r) * W.valuation (algebraMap T K x) ^ j := by
  obtain ⟨a, c, hc, rfl⟩ := IsFractionRing.div_surjective T y
  have hc0 : c ≠ 0 := nonZeroDivisors.ne_zero hc
  have hφc : algebraMap T K c ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective T K)).mpr hc0
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_div] at hy
    exact hy rfl
  obtain ⟨k, hk⟩ := exists_pow_mem_span_of_mem_minimalPrimes hmin hc0
  obtain ⟨e, he⟩ := Ideal.mem_span_singleton'.mp hk
  have he0 : e ≠ 0 := by
    rintro rfl
    rw [zero_mul] at he
    exact hx (pow_eq_zero_iff'.mp he.symm).1
  obtain ⟨r, hr, i, j, hij⟩ := hRep (a * e) (mul_ne_zero ha0 he0)
  refine ⟨r, hr, k + i, j, ?_⟩
  have key : algebraMap T K a / algebraMap T K c * algebraMap T K x ^ k =
      algebraMap T K (a * e) := by
    rw [← map_pow, ← he]
    simp only [map_mul]
    field_simp
  have h2 : W.valuation (algebraMap T K a / algebraMap T K c) *
      W.valuation (algebraMap T K x) ^ k = W.valuation (algebraMap T K (a * e)) := by
    rw [← key, map_mul, map_pow]
  rw [pow_add, ← mul_assoc, h2]
  exact hij

include hW hmin hx hξ in
theorem isPrincipalIdealRing_of_dominates : IsPrincipalIdealRing W := by
  classical
  set ξ := W.valuation (algebraMap T K x) with hξdef
  have hξ0 : 0 < ξ := valuation_pos W hx
  obtain ⟨Rep, hRne, hRep⟩ := exists_valuation_representatives W hW hmin hx hξ
  have hlow : ∀ a : T, a ≠ 0 → ∃ k : ℕ, ξ ^ k ≤ W.valuation (algebraMap T K a) := fun a ha =>
    exists_pow_le_valuation W hW hmin ha
  choose! k hk using hlow
  set C := Rep.sup k
  refine ⟨fun J => ?_⟩
  by_cases hJ : J = ⊥
  · rw [hJ]
    infer_instance
  obtain ⟨z, hzJ, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ
  have hz0' : (z : K) ≠ 0 := fun h => hz0 (Subtype.ext h)
  obtain ⟨a, c, hc, hac⟩ := IsFractionRing.div_surjective T (z : K)
  have hφc : algebraMap T K c ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective T K)).mpr (nonZeroDivisors.ne_zero hc)
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_div] at hac
    exact hz0' hac.symm
  set B := k a
  have hB : ξ ^ B ≤ W.valuation (z : K) := by
    calc ξ ^ B ≤ W.valuation (algebraMap T K a) := hk a ha0
      _ = W.valuation (z : K) * W.valuation (algebraMap T K c) := by
        rw [← map_mul, ← hac, div_mul_cancel₀ _ hφc]
      _ ≤ W.valuation (z : K) :=
        mul_le_of_le_one_right' (valuation_algebraMap_le_one W hW c)
  set Cand := ((Rep ×ˢ Finset.range (B + 1)) ×ˢ Finset.range (C + 1)).image
    fun q => W.valuation (algebraMap T K q.1.1) * ξ ^ q.1.2 / ξ ^ q.2
  have hcover : ∀ y : K, y ≠ 0 → W.valuation (z : K) ≤ W.valuation y →
      W.valuation y ≤ 1 → W.valuation y ∈ Cand := by
    intro y hy hzy hy1
    obtain ⟨r, hr, i, j, hij⟩ := exists_valuation_mul_pow_eq W hmin hx hRep hy
    rw [← hξdef] at hij
    obtain ⟨i', j', hij', h0⟩ : ∃ i' j' : ℕ,
        W.valuation y * ξ ^ i' = W.valuation (algebraMap T K r) * ξ ^ j' ∧
          (i' = 0 ∨ j' = 0) := by
      rcases le_total i j with h | h
      · refine ⟨0, j - i, ?_, Or.inl rfl⟩
        have h1 : W.valuation y * ξ ^ i = W.valuation (algebraMap T K r) * ξ ^ (j - i) * ξ ^ i := by
          rw [hij, mul_assoc, ← pow_add, Nat.sub_add_cancel h]
        rw [pow_zero, mul_one]
        exact mul_right_cancel₀ (pow_ne_zero _ hξ0.ne') h1
      · refine ⟨i - j, 0, ?_, Or.inr rfl⟩
        have h1 : W.valuation y * ξ ^ (i - j) * ξ ^ j = W.valuation (algebraMap T K r) * ξ ^ j := by
          rw [mul_assoc, ← pow_add, Nat.sub_add_cancel h, hij]
        rw [pow_zero, mul_one]
        exact mul_right_cancel₀ (pow_ne_zero _ hξ0.ne') h1
    have hval : W.valuation y = W.valuation (algebraMap T K r) * ξ ^ j' / ξ ^ i' := by
      rw [eq_div_iff (pow_ne_zero _ hξ0.ne'), hij']
    rw [hval]
    refine Finset.mem_image.mpr ⟨((r, j'), i'), ?_, rfl⟩
    simp only [Finset.mem_product, Finset.mem_range]
    refine ⟨⟨hr, ?_⟩, ?_⟩
    · rcases h0 with rfl | rfl
      · rw [pow_zero, mul_one] at hij'
        have h1 : ξ ^ B ≤ ξ ^ j' := hB.trans (hzy.trans (by
          rw [hij']
          exact mul_le_of_le_one_left' (valuation_algebraMap_le_one W hW r)))
        rw [pow_le_pow_iff_right_of_lt_one₀ hξ0 hξ] at h1
        omega
      · omega
    · rcases h0 with rfl | rfl
      · omega
      · rw [pow_zero, mul_one] at hij'
        have h1 : ξ ^ C ≤ ξ ^ i' :=
          calc ξ ^ C ≤ ξ ^ k r := (pow_le_pow_iff_right_of_lt_one₀ hξ0 hξ).mpr (Finset.le_sup hr)
            _ ≤ W.valuation (algebraMap T K r) := hk r (hRne r hr)
            _ = W.valuation y * ξ ^ i' := hij'.symm
            _ ≤ ξ ^ i' := mul_le_of_le_one_left' hy1
        rw [pow_le_pow_iff_right_of_lt_one₀ hξ0 hξ] at h1
        omega
  set Vals := Cand.filter fun g => ∃ y ∈ J, (y : K) ≠ 0 ∧ W.valuation (y : K) = g ∧
    W.valuation (z : K) ≤ g
  have hne : Vals.Nonempty := ⟨W.valuation (z : K), Finset.mem_filter.mpr
    ⟨hcover _ hz0' le_rfl (W.valuation_le_one z), z, hzJ, hz0', rfl, le_rfl⟩⟩
  obtain ⟨y₀, hy₀J, hy₀0, hy₀v, hzy₀⟩ := (Finset.mem_filter.mp (Vals.max'_mem hne)).2
  refine ⟨⟨y₀, le_antisymm (fun j hj => ?_) ((Ideal.span_singleton_le_iff_mem J).mpr hy₀J)⟩⟩
  rw [Ideal.mem_span_singleton']
  by_cases hj0 : (j : K) = 0
  · exact ⟨0, by rw [zero_mul]; exact (Subtype.ext hj0).symm⟩
  have hjle : W.valuation (j : K) ≤ W.valuation (y₀ : K) := by
    rcases le_total (W.valuation (j : K)) (W.valuation (z : K)) with h | h
    · exact h.trans (hzy₀.trans_eq hy₀v.symm)
    · rw [hy₀v]
      exact Vals.le_max' _ (Finset.mem_filter.mpr
        ⟨hcover _ hj0 h (W.valuation_le_one j), j, hj, hj0, rfl, h⟩)
  have hy₀pos : 0 < W.valuation (y₀ : K) := zero_lt_iff.mpr ((W.valuation.ne_zero_iff).mpr hy₀0)
  have hmem : (j : K) / y₀ ∈ W := (W.valuation_le_one_iff _).mp (by
    rw [map_div₀]
    exact (div_le_one₀ hy₀pos).mpr hjle)
  refine ⟨⟨(j : K) / y₀, hmem⟩, Subtype.ext ?_⟩
  change (j : K) / y₀ * y₀ = j
  exact div_mul_cancel₀ _ hy₀0

end Valuation

theorem exists_principalIdealRing_extension {R : Type u} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] {x : R} (hx : x ≠ 0) (hxu : ¬IsUnit x) :
    ∃ (O : Type u) (_ : CommRing O) (_ : IsDomain O) (_ : IsPrincipalIdealRing O)
      (_ : IsLocalRing O) (ι : R →+* O), Function.Injective ι ∧ ι x ∈ maximalIdeal O := by
  obtain ⟨M, hM, hxM⟩ := Ideal.exists_le_maximal _ (Ideal.span_singleton_ne_top hxu)
  have := hM.isPrime
  obtain ⟨P, hP, -⟩ := Ideal.exists_minimalPrimes_le hxM
  have := hP.1.1
  let T := Localization.AtPrime P
  have hPle : P.primeCompl ≤ nonZeroDivisors R := P.primeCompl_le_nonZeroDivisors
  have : IsNoetherianRing T := IsLocalization.isNoetherianRing P.primeCompl T inferInstance
  let φ := algebraMap R T
  have hφ : Function.Injective φ := IsLocalization.injective (M := P.primeCompl) T hPle
  have hspan : (Ideal.span {x}).map φ = Ideal.span {φ x} := by
    rw [Ideal.map_span, Set.image_singleton]
  have hmin : maximalIdeal T ∈ (Ideal.span {φ x}).minimalPrimes := by
    rw [← hspan, IsLocalization.minimalPrimes_map P.primeCompl T, Set.mem_preimage,
      Localization.AtPrime.under_maximalIdeal]
    exact hP
  have hφx : φ x ≠ 0 := (map_ne_zero_iff φ hφ).mpr hx
  let K := FractionRing T
  obtain ⟨W, hW, hloc⟩ := IsLocalRing.exists_factor_valuationRing (algebraMap T K)
  have hmem : φ x ∈ maximalIdeal T := hmin.1.2 (Ideal.mem_span_singleton_self _)
  let ι : R →+* W :=
    { toFun r := ⟨algebraMap T K (φ r), hW (φ r)⟩
      map_one' := Subtype.ext (by simp)
      map_mul' a b := Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' a b := Subtype.ext (by simp) }
  have hnu : ¬IsUnit (ι x) := fun h =>
    (mem_maximalIdeal _).mp hmem
      (IsLocalHom.map_nonunit (f := (algebraMap T K).codRestrict W.toSubring hW) (φ x) h)
  have hξ : W.valuation (algebraMap T K (φ x)) < 1 :=
    (W.valuation_lt_one_iff (ι x)).mp ((mem_maximalIdeal _).mpr hnu)
  have := isPrincipalIdealRing_of_dominates W hW hmin hφx hξ
  refine ⟨W, inferInstance, inferInstance, inferInstance, inferInstance, ι, ?_,
    (mem_maximalIdeal _).mpr hnu⟩
  exact fun a b h => hφ (IsFractionRing.injective T K (congrArg Subtype.val h))

end B0183
