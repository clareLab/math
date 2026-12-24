module

public import B0101.BoundedWeights
public import B0101.LocalRoots
public import B0101.Tests
public import Mathlib.Tactic.DefEqTransformations

@[expose] public section

namespace B0101

open Finset Filter Real

theorem sieveFactor_le_exp {T T' : Finset ℕ} (hT' : T' ⊆ T) (f : ℕ → Finset ℕ) (c : ℝ)
    (hT : ∀ p ∈ T, 0 < p ∧ #(f p) ≤ p) (hc : ∀ p ∈ T', c ≤ #(f p)) :
    sieveFactor f T ≤ exp (-(c * ∑ p ∈ T', (p : ℝ)⁻¹)) := by
  have hf : ∀ p ∈ T, 0 ≤ 1 - (#(f p) : ℝ) / p ∧ 1 - (#(f p) : ℝ) / p ≤ 1 := by
    intro p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (hT p hp).1
    have hD : (#(f p) : ℝ) ≤ p := by exact_mod_cast (hT p hp).2
    constructor
    · rw [sub_nonneg, div_le_one hp0]
      exact hD
    · have : 0 ≤ (#(f p) : ℝ) / p := by positivity
      linarith
  calc sieveFactor f T ≤ sieveFactor f T' :=
        prod_le_prod_of_subset_of_le_one hT' (fun p hp => (hf p hp).1) (fun p hp => (hf p hp).2)
    _ ≤ ∏ p ∈ T', exp (-(c * (p : ℝ)⁻¹)) := by
        refine prod_le_prod₀ (fun p hp => (hf p (hT' hp)).1) (fun p hp => ?_)
        have hp0 : (0 : ℝ) < p := by exact_mod_cast (hT p (hT' hp)).1
        have h1 : 1 - (#(f p) : ℝ) / p ≤ 1 - c * (p : ℝ)⁻¹ := by
          rw [← div_eq_mul_inv]
          have := div_le_div_of_nonneg_right (hc p hp) hp0.le
          linarith
        have h2 := add_one_le_exp (-(c * (p : ℝ)⁻¹))
        linarith
    _ = exp (-(c * ∑ p ∈ T', (p : ℝ)⁻¹)) := by
        rw [← exp_sum, mul_sum, ← sum_neg_distrib]

theorem exp_neg_half_log_le {a : ℝ} (ha : 0 < a) {d : ℕ} (hd : 128 / a ^ 2 ≤ d) :
    exp (-(1 / 2 * log ((d : ℝ) / 2))) ≤ a / 8 := by
  have h64 : 0 < 64 / a ^ 2 := by positivity
  have h128 : (128 : ℝ) / a ^ 2 = 2 * (64 / a ^ 2) := by ring
  have hd2 : 64 / a ^ 2 ≤ (d : ℝ) / 2 := by linarith
  have hlog : log (64 / a ^ 2) ≤ log ((d : ℝ) / 2) := log_le_log h64 hd2
  have e1 : log (64 / a ^ 2) = 2 * log (8 / a) := by
    have e0 : (64 / a ^ 2 : ℝ) = (8 / a) ^ 2 := by
      rw [div_pow]
      norm_num
    rw [e0, log_pow]
    norm_num
  have h8 : 0 < 8 / a := by positivity
  calc exp (-(1 / 2 * log ((d : ℝ) / 2))) ≤ exp (-log (8 / a)) := exp_le_exp.2 (by linarith)
    _ = a / 8 := by rw [exp_neg, exp_log h8, inv_div]

theorem dvd_of_mod_mem_quadraticRoots {p c x : ℕ} (h : x % p ∈ quadraticRoots c p) :
    p ∣ x ^ 2 + c := by
  rw [mem_quadraticRoots] at h
  have hm : x % p ≡ x [MOD p] := Nat.mod_modEq x p
  exact Nat.modEq_zero_iff_dvd.1 (((hm.pow 2).add_right c).symm.trans
    (Nat.modEq_zero_iff_dvd.2 h.2))

theorem lt_of_mem_primesIoc {B d p x : ℕ} (hp : p ∈ primesIoc (B ^ 2) (B ^ (2 * d)))
    (hx : B ^ (2 * d) < x) : p < x :=
  lt_of_le_of_lt (mem_Ioc.1 (mem_filter.1 hp).1).2 hx

theorem of_mem_primesIoc {B d p : ℕ} (hp : p ∈ primesIoc (B ^ 2) (B ^ (2 * d))) :
    p.Prime ∧ B ^ 2 < p := ⟨(mem_filter.1 hp).2, (mem_Ioc.1 (mem_filter.1 hp).1).1⟩

theorem eventually_sieveFactor_le {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) {d : ℕ}
    (hd : 128 / a ^ 2 ≤ d) :
    ∀ᶠ B : ℕ in atTop, 2 ≤ B ∧
      (∀ c : ℕ → ℕ, sieveFactor (fun p => {c p % p}) (primesIoc (B ^ 2) (B ^ (2 * d))) ≤ a / 8) ∧
      sieveFactor (quadraticRoots 1) (primesIoc (B ^ 2) (B ^ (2 * d))) ≤ a / 8 ∧
      sieveFactor (quadraticRoots 3) (primesIoc (B ^ 2) (B ^ (2 * d))) ≤ a / 8 := by
  have ha2 : a ^ 2 ≤ 1 := by nlinarith
  have h128 : (128 : ℝ) ≤ 128 / a ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hd2 : 2 ≤ d := by
    have : (2 : ℝ) ≤ d := by linarith
    exact_mod_cast this
  have hfin := exp_neg_half_log_le ha hd
  filter_upwards [eventually_sum_inv_prime_Ioc_pow_ge 1 d hd2,
    eventually_sum_inv_prime_Ioc_pow_ge 4 d hd2,
    eventually_sum_inv_prime_Ioc_pow_ge 3 d hd2, eventually_ge_atTop 2] with B h1 h4 h3 hB2
  have hpbig : ∀ p ∈ primesIoc (B ^ 2) (B ^ (2 * d)), 4 < p := by
    intro p hp
    have := (of_mem_primesIoc hp).2
    have : 4 ≤ B ^ 2 := by nlinarith
    omega
  have hT2 : ∀ f : ℕ → Finset ℕ, (∀ p ∈ primesIoc (B ^ 2) (B ^ (2 * d)), #(f p) ≤ 2) →
      ∀ p ∈ primesIoc (B ^ 2) (B ^ (2 * d)), 0 < p ∧ #(f p) ≤ p := fun f hf p hp =>
    ⟨by have := hpbig p hp; omega, by have := hpbig p hp; have := hf p hp; omega⟩
  have e1 : {p ∈ Ioc (B ^ 2) (B ^ (2 * d)) | p.Prime ∧ p ≡ 1 [MOD 1]} =
      primesIoc (B ^ 2) (B ^ (2 * d)) := by
    refine filter_congr fun p _ => ?_
    simp [Nat.modEq_one]
  have e4 : {p ∈ Ioc (B ^ 2) (B ^ (2 * d)) | p.Prime ∧ p ≡ 1 [MOD 4]} =
      {p ∈ primesIoc (B ^ 2) (B ^ (2 * d)) | p ≡ 1 [MOD 4]} := by
    rw [primesIoc, filter_filter]
  have e3 : {p ∈ Ioc (B ^ 2) (B ^ (2 * d)) | p.Prime ∧ p ≡ 1 [MOD 3]} =
      {p ∈ primesIoc (B ^ 2) (B ^ (2 * d)) | p ≡ 1 [MOD 3]} := by
    rw [primesIoc, filter_filter]
  have ht1 : Nat.totient 1 = 1 := Nat.totient_one
  have ht4 : Nat.totient 4 = 2 := by
    simpa using Nat.totient_prime_pow Nat.prime_two (show 0 < 2 by norm_num)
  have ht3 : Nat.totient 3 = 2 := by simpa using Nat.totient_prime Nat.prime_three
  rw [e1, ht1] at h1
  rw [e4, ht4] at h4
  rw [e3, ht3] at h3
  push_cast at h1 h4 h3
  refine ⟨hB2, fun c => ?_, ?_, ?_⟩
  · refine (sieveFactor_le_exp subset_rfl _ 1 (hT2 _ fun p _ => by simp) fun p _ => by simp).trans
      (le_trans (exp_le_exp.2 ?_) hfin)
    linarith
  · refine (sieveFactor_le_exp (filter_subset (fun p => p ≡ 1 [MOD 4]) _) _ 2
      (hT2 _ fun p hp => card_quadraticRoots_le_two (of_mem_primesIoc hp).1 1) fun p hp => ?_).trans
      (le_trans (exp_le_exp.2 ?_) hfin)
    · have hpb := mem_filter.1 hp
      exact_mod_cast card_quadraticRoots_one_eq_two (of_mem_primesIoc hpb.1).1 hpb.2
    · linarith
  · refine (sieveFactor_le_exp (filter_subset (fun p => p ≡ 1 [MOD 3]) _) _ 2
      (hT2 _ fun p hp => card_quadraticRoots_le_two (of_mem_primesIoc hp).1 3) fun p hp => ?_).trans
      (le_trans (exp_le_exp.2 ?_) hfin)
    · have hpb := mem_filter.1 hp
      have hp3 : 3 < p := by have := hpbig p hpb.1; omega
      exact_mod_cast card_quadraticRoots_three_eq_two (of_mem_primesIoc hpb.1).1 hpb.2 hp3
    · linarith

theorem bounded_weights_interval {a : ℝ} {d B : ℕ}
    (hE : ∀ (S : Finset ℕ) (D C₁ C₂ : ℕ → Finset ℕ) (n N : ℕ),
      SieveConditions B S D →
      (∀ p ∈ primesIoc (B ^ 2) (B ^ (2 * d)),
        C₁ p ⊆ range p ∧ #(C₁ p) ≤ 2 ∧ C₂ p ⊆ range p ∧ #(C₂ p) ≤ 2) →
      sieveFactor C₁ (primesIoc (B ^ 2) (B ^ (2 * d))) +
        sieveFactor C₂ (primesIoc (B ^ 2) (B ^ (2 * d))) ≤ a / 4 →
      B ^ (2 + 200 * d * (Nat.log 2 B + 1)) ≤ N →
      ∃ w : ℕ → ℝ,
        Reproduces B {x ∈ Ico n (n + N) | ∀ p ∈ S, x % p ∉ D p} w
          {x ∈ Ico n (n + N) | ∀ p ∈ S, x % p ∉ D p} ∧
        ∀ x ∈ Ico n (n + N), (∀ p ∈ S, x % p ∉ D p) → 0 ≤ w x ∧ w x ≤ 1 + a ∧
          (w x ≠ 0 → (∃ p ∈ primesIoc (B ^ 2) (B ^ (2 * d)), x % p ∈ C₁ p) ∧
            ∃ p ∈ primesIoc (B ^ 2) (B ^ (2 * d)), x % p ∈ C₂ p))
    (C₁ C₂ : ℕ → Finset ℕ)
    (hC : ∀ p ∈ primesIoc (B ^ 2) (B ^ (2 * d)),
      C₁ p ⊆ range p ∧ #(C₁ p) ≤ 2 ∧ C₂ p ⊆ range p ∧ #(C₂ p) ≤ 2)
    (hprodC : sieveFactor C₁ (primesIoc (B ^ 2) (B ^ (2 * d))) +
      sieveFactor C₂ (primesIoc (B ^ 2) (B ^ (2 * d))) ≤ a / 4)
    (n N : ℕ) (hN : B ^ (2 + 200 * d * (Nat.log 2 B + 1)) ≤ N) (P : ℕ → Prop)
    (hP : ∀ x ∈ Ico n (n + N), (∃ p ∈ primesIoc (B ^ 2) (B ^ (2 * d)), x % p ∈ C₁ p) →
      (∃ p ∈ primesIoc (B ^ 2) (B ^ (2 * d)), x % p ∈ C₂ p) → P x) :
    BoundedReproducingWeights B (Ico n (n + N)) a P := by
  obtain ⟨w, hrep, hw⟩ := hE ∅ (fun _ => ∅) C₁ C₂ n N (fun p hp => absurd hp (notMem_empty p))
    hC hprodC hN
  have hL : {x ∈ Ico n (n + N) | ∀ p ∈ (∅ : Finset ℕ), x % p ∉ (∅ : Finset ℕ)} =
      Ico n (n + N) := filter_true_of_mem fun x _ p hp => absurd hp (notMem_empty p)
  rw [hL] at hrep
  refine ⟨w, hrep, fun x hx => ?_⟩
  obtain ⟨h0, h1, h2⟩ := hw x hx (fun p hp => absurd hp (notMem_empty p))
  exact ⟨h0, h1, fun hne => hP x hx (h2 hne).1 (h2 hne).2⟩

theorem pow_two_mul_lt_of_le {B d N : ℕ} (hB : 2 ≤ B) (hd : 1 ≤ d)
    (hN : B ^ (2 + 200 * d * (Nat.log 2 B + 1)) ≤ N) : B ^ (2 * d) < N := by
  have h : B ^ (2 * d) < B ^ (2 + 200 * d * (Nat.log 2 B + 1)) :=
    Nat.pow_lt_pow_right (by omega) (by nlinarith)
  omega

theorem bounded_weights_four_problems :
    ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ d : ℕ, 128 / a ^ 2 ≤ d →
      ∀ᶠ B : ℕ in atTop, ∀ N ≥ B ^ (2 + 200 * d * (Nat.log 2 B + 1)),
        BoundedReproducingWeights B (Ioo (N ^ 2) ((N + 1) ^ 2)) a (fun x => ¬ x.Prime) ∧
        BoundedReproducingWeights B (Ico N (2 * N)) a
          (fun x => ¬ (x ^ 2 + 1).Prime ∧ ¬ (x ^ 2 + 3).Prime) ∧
        (∀ k : ℕ, BoundedReproducingWeights B (Ico N (2 * N)) a
          (fun x => ¬ x.Prime ∧ ¬ (x + k).Prime)) ∧
        ∀ M ≥ 3 * N, BoundedReproducingWeights B (Ico N (2 * N)) a
          (fun x => ¬ x.Prime ∧ ¬ (M - x).Prime) := by
  intro a ha ha1 d hd
  have ha2 : a ^ 2 ≤ 1 := by nlinarith
  have hd1 : 1 ≤ d := by
    have h128 : (128 : ℝ) ≤ 128 / a ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have : (1 : ℝ) ≤ d := by linarith
    exact_mod_cast this
  filter_upwards [bounded_reproducing_weights ha ha1 hd1, eventually_sieveFactor_le ha ha1 hd]
    with B hE hP
  intro N hN
  obtain ⟨hB2, hsing, hq1, hq3⟩ := hP
  have hNd := pow_two_mul_lt_of_le hB2 hd1 hN
  have hsingC : ∀ c : ℕ → ℕ, ∀ p ∈ primesIoc (B ^ 2) (B ^ (2 * d)),
      ({c p % p} : Finset ℕ) ⊆ range p ∧ #({c p % p} : Finset ℕ) ≤ 2 := by
    intro c p hp
    have hp0 := (of_mem_primesIoc hp).1.pos
    exact ⟨singleton_subset_iff.2 (mem_range.2 (Nat.mod_lt _ hp0)), by simp⟩
  have hsingProd : ∀ c₁ c₂ : ℕ → ℕ,
      sieveFactor (fun p => {c₁ p % p}) (primesIoc (B ^ 2) (B ^ (2 * d))) +
        sieveFactor (fun p => {c₂ p % p}) (primesIoc (B ^ 2) (B ^ (2 * d))) ≤ a / 4 := by
    intro c₁ c₂
    have := hsing c₁
    have := hsing c₂
    linarith
  have hzero : ∀ p x : ℕ, x % p ∈ ({0 % p} : Finset ℕ) → p ∣ x := by
    intro p x h
    rw [mem_singleton, Nat.zero_mod] at h
    exact Nat.dvd_of_mod_eq_zero h
  have hNN : N + N = 2 * N := (two_mul N).symm
  refine ⟨?_, ?_, fun k => ?_, fun M hM => ?_⟩
  · have h2N : B ^ (2 + 200 * d * (Nat.log 2 B + 1)) ≤ 2 * N := by omega
    have hW := bounded_weights_interval hE (fun p => {0 % p}) (fun p => {0 % p})
      (fun p hp => ⟨(hsingC (fun _ => 0) p hp).1, (hsingC (fun _ => 0) p hp).2,
        (hsingC (fun _ => 0) p hp).1, (hsingC (fun _ => 0) p hp).2⟩)
      (hsingProd (fun _ => 0) (fun _ => 0)) (N ^ 2 + 1) (2 * N) h2N (fun x => ¬ x.Prime)
      (fun x hx ⟨p, hp, hpx⟩ _ => by
        have hxN := (mem_Ico.1 hx).1
        have hNN2 : N ≤ N ^ 2 := by nlinarith
        exact not_prime_of_dvd_of_lt (of_mem_primesIoc hp).1 (hzero p x hpx)
          (by have := lt_of_mem_primesIoc hp hNd; omega))
    have hset : Ico (N ^ 2 + 1) (N ^ 2 + 1 + 2 * N) = Ioo (N ^ 2) ((N + 1) ^ 2) := by
      ext x
      simp only [mem_Ico, mem_Ioo]
      have : (N + 1) ^ 2 = N ^ 2 + 2 * N + 1 := by ring
      omega
    rwa [hset] at hW
  · have hW := bounded_weights_interval hE (quadraticRoots 1) (quadraticRoots 3)
      (fun p hp => ⟨quadraticRoots_subset 1 p, card_quadraticRoots_le_two (of_mem_primesIoc hp).1 1,
        quadraticRoots_subset 3 p, card_quadraticRoots_le_two (of_mem_primesIoc hp).1 3⟩)
      (by linarith) N N hN (fun x => ¬ (x ^ 2 + 1).Prime ∧ ¬ (x ^ 2 + 3).Prime)
      (fun x hx ⟨p, hp, hpx⟩ ⟨p', hp', hpx'⟩ => by
        have hxN := (mem_Ico.1 hx).1
        have hx2 : x ≤ x ^ 2 := Nat.le_self_pow (by norm_num) x
        exact ⟨not_prime_of_dvd_of_lt (of_mem_primesIoc hp).1 (dvd_of_mod_mem_quadraticRoots hpx)
            (by have := lt_of_mem_primesIoc hp hNd; omega),
          not_prime_of_dvd_of_lt (of_mem_primesIoc hp').1 (dvd_of_mod_mem_quadraticRoots hpx')
            (by have := lt_of_mem_primesIoc hp' hNd; omega)⟩)
    rwa [hNN] at hW
  · have hW := bounded_weights_interval hE (fun p => {0 % p}) (fun p => {(p - k % p) % p})
      (fun p hp => ⟨(hsingC (fun _ => 0) p hp).1, (hsingC (fun _ => 0) p hp).2,
        (hsingC (fun p => p - k % p) p hp).1, (hsingC (fun p => p - k % p) p hp).2⟩)
      (hsingProd (fun _ => 0) (fun p => p - k % p)) N N hN
      (fun x => ¬ x.Prime ∧ ¬ (x + k).Prime)
      (fun x hx ⟨p, hp, hpx⟩ ⟨p', hp', hpx'⟩ => by
        have hxN := (mem_Ico.1 hx).1
        refine ⟨not_prime_of_dvd_of_lt (of_mem_primesIoc hp).1 (hzero p x hpx)
            (by have := lt_of_mem_primesIoc hp hNd; omega), ?_⟩
        have hp0 := (of_mem_primesIoc hp').1.pos
        rw [mem_singleton] at hpx'
        have h1 : x ≡ p' - k % p' [MOD p'] := hpx'
        have h2 : x + k ≡ p' - k % p' + k % p' [MOD p'] :=
          Nat.ModEq.add h1 (Nat.mod_modEq k p').symm
        rw [Nat.sub_add_cancel (Nat.mod_lt k hp0).le] at h2
        have h3 : p' ∣ x + k := Nat.modEq_zero_iff_dvd.1 (h2.trans (Nat.modEq_zero_iff_dvd.2
          dvd_rfl))
        exact not_prime_of_dvd_of_lt (of_mem_primesIoc hp').1 h3
          (by have := lt_of_mem_primesIoc hp' hNd; omega))
    rwa [hNN] at hW
  · have hW := bounded_weights_interval hE (fun p => {0 % p}) (fun p => {M % p})
      (fun p hp => ⟨(hsingC (fun _ => 0) p hp).1, (hsingC (fun _ => 0) p hp).2,
        (hsingC (fun _ => M) p hp).1, (hsingC (fun _ => M) p hp).2⟩)
      (hsingProd (fun _ => 0) (fun _ => M)) N N hN
      (fun x => ¬ x.Prime ∧ ¬ (M - x).Prime)
      (fun x hx ⟨p, hp, hpx⟩ ⟨p', hp', hpx'⟩ => by
        obtain ⟨hxN, hx2N⟩ := mem_Ico.1 hx
        refine ⟨not_prime_of_dvd_of_lt (of_mem_primesIoc hp).1 (hzero p x hpx)
            (by have := lt_of_mem_primesIoc hp hNd; omega), ?_⟩
        rw [mem_singleton] at hpx'
        have h3 : p' ∣ M - x := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hpx'.symm)
        exact not_prime_of_dvd_of_lt (of_mem_primesIoc hp').1 h3
          (by have := lt_of_mem_primesIoc hp' hNd; omega))
    rwa [hNN] at hW

theorem mod_mem_productRoots_iff {p x : ℕ} (hp : 0 < p) :
    x % p ∈ productRoots p ↔ p ∣ (x ^ 2 + 1) * (x ^ 2 + 3) := by
  have hm : x % p ≡ x [MOD p] := Nat.mod_modEq x p
  have hmod : ((x % p) ^ 2 + 1) * ((x % p) ^ 2 + 3) ≡ (x ^ 2 + 1) * (x ^ 2 + 3) [MOD p] :=
    ((hm.pow 2).add_right 1).mul ((hm.pow 2).add_right 3)
  simp only [productRoots, mem_filter, mem_range, Nat.mod_lt x hp, true_and]
  exact ⟨fun h => Nat.modEq_zero_iff_dvd.1 (hmod.symm.trans (Nat.modEq_zero_iff_dvd.2 h)),
    fun h => Nat.modEq_zero_iff_dvd.1 (hmod.trans (Nat.modEq_zero_iff_dvd.2 h))⟩

theorem smallPrimeResidues_eq_none_iff (z x : ℕ) :
    smallPrimeResidues z x = (fun _ => none) ↔
      ∀ p ∈ {p ∈ range (z + 1) | p.Prime}, x % p ∉ productRoots p := by
  constructor
  · intro h p hp hmem
    obtain ⟨hpz, hpp⟩ := mem_filter.1 hp
    have hd := (mod_mem_productRoots_iff hpp.pos).1 hmem
    have := congrFun h p
    simp only [smallPrimeResidues] at this
    rw [ite_eq_left ⟨hpp, Nat.lt_succ_iff.1 (mem_range.1 hpz), hd⟩] at this
    exact absurd this (by simp)
  · intro h
    funext p
    simp only [smallPrimeResidues]
    split_ifs with hc
    · exfalso
      obtain ⟨hpp, hpz, hd⟩ := hc
      exact h p (mem_filter.2 ⟨mem_range.2 (Nat.lt_succ_of_le hpz), hpp⟩)
        ((mod_mem_productRoots_iff hpp.pos).2 hd)
    · rfl

theorem weights_with_smallPrimeResidues :
    ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ d : ℕ, 128 / a ^ 2 ≤ d →
      ∀ᶠ B : ℕ in atTop, ∀ n N z : ℕ, z ≤ B → B ^ (2 + 200 * d * (Nat.log 2 B + 1)) ≤ N →
        B ^ (2 * d) < n →
        ∃ w : ℕ → ℝ,
          (∀ x ∈ Ico n (n + N), 0 ≤ w x ∧ w x ≤ 1 + a ∧
            (w x ≠ 0 → ¬ ((x ^ 2 + 1).Prime ∧ (x ^ 2 + 3).Prime)) ∧
            (smallPrimeResidues z x = (fun _ => none) → w x ≠ 0 →
              ¬ (x ^ 2 + 1).Prime ∧ ¬ (x ^ 2 + 3).Prime)) ∧
          ∀ f : (ℕ → Option ℕ) → ℕ → ℝ, (∀ β, ResidueTest B 1 (f β)) →
            ∑ x ∈ Ico n (n + N), w x * f (smallPrimeResidues z x) x =
              ∑ x ∈ Ico n (n + N), f (smallPrimeResidues z x) x := by
  intro a ha ha1 d hd
  have ha2 : a ^ 2 ≤ 1 := by nlinarith
  have hd1 : 1 ≤ d := by
    have h128 : (128 : ℝ) ≤ 128 / a ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have : (1 : ℝ) ≤ d := by linarith
    exact_mod_cast this
  filter_upwards [bounded_reproducing_weights ha ha1 hd1, eventually_sieveFactor_le ha ha1 hd]
    with B hE hP
  intro n N z hz hN hn
  obtain ⟨hB2, -, hq1, hq3⟩ := hP
  set S := {p ∈ range (z + 1) | p.Prime} with hSdef
  have hS : SieveConditions B S productRoots := by
    intro p hp
    obtain ⟨hpz, hpp⟩ := mem_filter.1 hp
    have hpz' := Nat.lt_succ_iff.1 (mem_range.1 hpz)
    refine ⟨hpp, hpz'.trans hz, filter_subset _ _, card_productRoots_le hpp, ?_, ?_⟩
    · rintro rfl
      rw [productRoots_two, card_singleton]
    · rintro rfl
      rw [productRoots_three, card_singleton]
      norm_num
  obtain ⟨w', hrep, hw'⟩ := hE S productRoots (quadraticRoots 1) (quadraticRoots 3) n N hS
    (fun p hp => ⟨quadraticRoots_subset 1 p, card_quadraticRoots_le_two (of_mem_primesIoc hp).1 1,
      quadraticRoots_subset 3 p, card_quadraticRoots_le_two (of_mem_primesIoc hp).1 3⟩)
    (by linarith) hN
  set L := {x ∈ Ico n (n + N) | ∀ p ∈ S, x % p ∉ productRoots p} with hL
  have hBd : B ≤ B ^ (2 * d) := Nat.le_self_pow (by omega) B
  have hcomp : ∀ x, B ^ (2 * d) < x → (∃ p ∈ primesIoc (B ^ 2) (B ^ (2 * d)),
      x % p ∈ quadraticRoots 1 p) → (∃ p ∈ primesIoc (B ^ 2) (B ^ (2 * d)),
      x % p ∈ quadraticRoots 3 p) → ¬ (x ^ 2 + 1).Prime ∧ ¬ (x ^ 2 + 3).Prime := by
    intro x hx ⟨p, hp, hpx⟩ ⟨p', hp', hpx'⟩
    have hx2 : x ≤ x ^ 2 := Nat.le_self_pow (by norm_num) x
    exact ⟨not_prime_of_dvd_of_lt (of_mem_primesIoc hp).1 (dvd_of_mod_mem_quadraticRoots hpx)
        (by have := lt_of_mem_primesIoc hp hx; omega),
      not_prime_of_dvd_of_lt (of_mem_primesIoc hp').1 (dvd_of_mod_mem_quadraticRoots hpx')
        (by have := lt_of_mem_primesIoc hp' hx; omega)⟩
  refine ⟨fun x => if x ∈ L then w' x else 1, fun x hx => ?_, fun f hf => ?_⟩
  · have hxn : B ^ (2 * d) < x := lt_of_lt_of_le hn (mem_Ico.1 hx).1
    by_cases hxL : x ∈ L
    · simp only [ite_eq_left hxL]
      have hxS := (mem_filter.1 hxL).2
      obtain ⟨h0, h1, h2⟩ := hw' x hx hxS
      refine ⟨h0, h1, fun hne => ?_, fun _ hne => ?_⟩
      · obtain ⟨c1, c2⟩ := hcomp x hxn (h2 hne).1 (h2 hne).2
        exact fun h => c1 h.1
      · exact hcomp x hxn (h2 hne).1 (h2 hne).2
    · simp only [ite_eq_right hxL]
      have hnot : ¬ ∀ p ∈ S, x % p ∉ productRoots p := fun h => hxL (mem_filter.2 ⟨hx, h⟩)
      refine ⟨zero_le_one, by linarith, fun _ => ?_, fun hρ _ => ?_⟩
      · push Not at hnot
        obtain ⟨p, hp, hpx⟩ := hnot
        obtain ⟨hpz, hpp⟩ := mem_filter.1 hp
        have hpz' := Nat.lt_succ_iff.1 (mem_range.1 hpz)
        have hd' := (mod_mem_productRoots_iff hpp.pos).1 hpx
        have hpx' : p < x := by omega
        have hx2 : x ≤ x ^ 2 := Nat.le_self_pow (by norm_num) x
        rintro ⟨h1, h3⟩
        rcases (Nat.Prime.dvd_mul hpp).1 hd' with h | h
        · exact not_prime_of_dvd_of_lt hpp h (by omega) h1
        · exact not_prime_of_dvd_of_lt hpp h (by omega) h3
      · exact absurd ((smallPrimeResidues_eq_none_iff z x).1 hρ) hnot
  · beta_reduce
    rw [← sum_filter_add_sum_filter_not (Ico n (n + N)) (fun x => x ∈ L),
      ← sum_filter_add_sum_filter_not (Ico n (n + N)) (fun x => x ∈ L)]
    congr 1
    · have hLW : {x ∈ Ico n (n + N) | x ∈ L} = L := by
        ext x
        simp only [mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨(mem_filter.1 h).1, h⟩⟩
      rw [hLW]
      have hρ : ∀ x ∈ L, smallPrimeResidues z x = (fun _ => none) := fun x hx =>
        (smallPrimeResidues_eq_none_iff z x).2 (mem_filter.1 hx).2
      have e1 : ∑ x ∈ L, (if x ∈ L then w' x else 1) * f (smallPrimeResidues z x) x =
          ∑ x ∈ L, w' x * f (fun _ => none) x :=
        sum_congr rfl fun x hx => by rw [ite_eq_left hx, hρ x hx]
      have e2 : ∑ x ∈ L, f (smallPrimeResidues z x) x = ∑ x ∈ L, f (fun _ => none) x :=
        sum_congr rfl fun x hx => by rw [hρ x hx]
      rw [e1, e2]
      exact tests_determined_by_residue_counts B L L w' hrep _ (hf _)
    · refine sum_congr rfl fun x hx => ?_
      rw [ite_eq_right (mem_filter.1 hx).2, one_mul]

theorem composite_reproducing_weights : Statements.CompositeReproducingWeights := by
  intro a ha ha1 d hd
  filter_upwards [bounded_weights_four_problems a ha ha1 d hd,
    weights_with_smallPrimeResidues a ha ha1 d hd] with B h1 h2
  exact ⟨h1, h2⟩

end B0101
