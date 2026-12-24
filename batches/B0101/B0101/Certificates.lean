module

public import B0101.Reproduction
public import B0101.Tests
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.NumberTheory.Bertrand
public import Mathlib.NumberTheory.LSeries.WeakPNT
public import Mathlib.NumberTheory.LegendreSymbol.Basic

@[expose] public section

namespace B0101

open Finset Filter

theorem progression_weights {B P N : ℕ} (n a : ℕ) (hB : 1 ≤ B) (hP0 : 0 < P)
    (hP : ∀ q ∈ Icc 1 B, Nat.Coprime P q) (hN : 4 * B ^ 3 ≤ N) :
    ∃ c : ℕ → ℝ, (∀ k < 4 * B ^ 2 - 1, 0 ≤ c k ∧ c k ≤ 5 * (N : ℝ) / (6 * (B : ℝ) ^ 2)) ∧
      (∀ q ∈ Icc 1 B, ∀ r : ℕ,
        ∑ k ∈ range (4 * B ^ 2 - 1) with a + P * k ≡ r [MOD q], c k =
          (#{x ∈ Ico n (n + N) | x ≡ r [MOD q]} : ℝ)) ∧
      ∀ g : ℕ → ℝ, ResidueTest B 1 g →
        ∑ k ∈ range (4 * B ^ 2 - 1), c k * g (a + P * k) = ∑ x ∈ Ico n (n + N), g x := by
  obtain ⟨c, hc, hrep⟩ := progression_reproduction B P N n a hB hP hN
  refine ⟨c, fun k hk => ⟨le_trans (by positivity) (hc k hk).1, (hc k hk).2⟩, hrep,
    fun g hg => ?_⟩
  set M := 4 * B ^ 2 - 1
  have hinj : Set.InjOn (fun k => a + P * k) (range M) := fun k _ k' _ h =>
    Nat.eq_of_mul_eq_mul_left hP0 (Nat.add_left_cancel h)
  let w : ℕ → ℝ := fun x => c ((x - a) / P)
  have hw : ∀ k, w (a + P * k) = c k := fun k => by
    simp only [w, Nat.add_sub_cancel_left, Nat.mul_div_cancel_left k hP0]
  have hrep' : Reproduces B ((range M).image fun k => a + P * k) w (Ico n (n + N)) := by
    intro q hq r
    rw [← hrep q hq r]
    simp only [sum_filter]
    rw [sum_image hinj]
    exact sum_congr rfl fun k _ => by rw [hw]
  have h := tests_determined_by_residue_counts B _ _ w hrep' g hg
  rw [sum_image hinj] at h
  rw [← h]
  exact sum_congr rfl fun k _ => by rw [hw]

theorem exists_mem_Ico_modEq {P : ℕ} (hP0 : 0 < P) (n r : ℕ) :
    ∃ a, n ≤ a ∧ a < n + P ∧ a ≡ r [MOD P] := by
  refine ⟨n + (r + P * n - n) % P, Nat.le_add_right _ _, ?_, ?_⟩
  · have := Nat.mod_lt (r + P * n - n) hP0
    omega
  · have h1 : n + (r + P * n - n) % P ≡ n + (r + P * n - n) [MOD P] :=
      Nat.ModEq.add_left n (Nat.mod_modEq _ _)
    have h2 : n + (r + P * n - n) = r + P * n := by
      have := Nat.le_mul_of_pos_left n hP0
      omega
    rw [h2] at h1
    refine h1.trans ?_
    simp [Nat.ModEq, Nat.add_mul_mod_self_left]

theorem progression_mem_Ico {B P N n a k : ℕ} (ha1 : n ≤ a) (ha2 : a < n + P)
    (hfit : 4 * B ^ 2 * P ≤ N) (hk : k < 4 * B ^ 2 - 1) : a + P * k ∈ Ico n (n + N) := by
  have hk' : k + 1 ≤ 4 * B ^ 2 := by omega
  have h1 : P * k + P ≤ 4 * B ^ 2 * P := by nlinarith [Nat.mul_le_mul_left P hk']
  rw [mem_Ico]
  constructor <;> omega

theorem progression_modEq {P a r : ℕ} (ha : a ≡ r [MOD P]) (k : ℕ) : a + P * k ≡ r [MOD P] :=
  (Nat.add_mul_mod_self_left a P k).trans ha

theorem not_isCertificate_of_residue_class :
    ∀ (B P N n r : ℕ) (Θ : ℕ → Prop), 1 ≤ B → 0 < P → (∀ q ∈ Icc 1 B, Nat.Coprime P q) →
      4 * B ^ 2 * P ≤ N → 4 * B ^ 3 ≤ N → (∀ x ∈ Ico n (n + N), x ≡ r [MOD P] → ¬ Θ x) →
      ∀ f : ℕ → ℝ, ¬ IsCertificate B n N Θ f := by
  intro B P N n r Θ hB hP0 hP hfit hN hfail f ⟨hf, hneg, hpos⟩
  obtain ⟨a, ha1, ha2, ha⟩ := exists_mem_Ico_modEq hP0 n r
  obtain ⟨c, hc, -, hsum⟩ := progression_weights n a hB hP0 hP hN
  have hle : ∑ k ∈ range (4 * B ^ 2 - 1), c k * f (a + P * k) ≤ 0 := by
    refine sum_nonpos fun k hk => mul_nonpos_of_nonneg_of_nonpos (hc k (mem_range.1 hk)).1 ?_
    have hmem := progression_mem_Ico ha1 ha2 hfit (mem_range.1 hk)
    exact hneg _ hmem (hfail _ hmem (progression_modEq ha k))
  rw [hsum f hf] at hle
  linarith

theorem coprime_of_prime_lt {p B : ℕ} (hp : p.Prime) (hBp : B < p) :
    ∀ q ∈ Icc 1 B, Nat.Coprime p q := by
  intro q hq
  obtain ⟨hq1, hqB⟩ := mem_Icc.1 hq
  rw [Nat.Prime.coprime_iff_not_dvd hp]
  intro h
  have := Nat.le_of_dvd (by omega) h
  omega

theorem not_prime_of_dvd_of_lt {p y : ℕ} (hp : p.Prime) (hd : p ∣ y) (hlt : p < y) :
    ¬ y.Prime := by
  intro hy
  rcases hy.eq_one_or_self_of_dvd p hd with h | h
  · exact hp.one_lt.ne' h
  · omega

theorem exists_dvd_sq_add_one {p : ℕ} (hp : p.Prime) (h4 : p ≡ 1 [MOD 4]) :
    ∃ r : ℕ, p ∣ r ^ 2 + 1 := by
  have := Fact.mk hp
  have hsq : IsSquare (-1 : ZMod p) := by
    rw [ZMod.exists_sq_eq_neg_one_iff]
    have : p % 4 = 1 := h4
    omega
  obtain ⟨y, hy⟩ := hsq
  refine ⟨y.val, ?_⟩
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [ZMod.natCast_zmod_val, sq, ← hy]
  ring

theorem exists_dvd_sq_add_three {p : ℕ} (hp : p.Prime) (h3 : p ≡ 1 [MOD 3]) (hp3 : 3 < p) :
    ∃ s : ℕ, p ∣ s ^ 2 + 3 := by
  have := Fact.mk hp
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hcard : 3 ∣ Fintype.card (ZMod p)ˣ := by
    rw [ZMod.card_units]
    have : p % 3 = 1 := h3
    omega
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card 3 hcard
  set ω : ZMod p := (g : ZMod p)
  have h3 : ω ^ 3 = 1 := by
    have := pow_orderOf_eq_one g
    rw [hg] at this
    simp only [ω]
    rw [← Units.val_pow_eq_pow_val, this, Units.val_one]
  have h1 : ω ≠ 1 := by
    intro h
    have : g = 1 := Units.ext h
    rw [this, orderOf_one] at hg
    norm_num at hg
  have hω : ω ^ 2 + ω + 1 = 0 := by
    have e : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by
      linear_combination h3
    rcases mul_eq_zero.1 e with h | h
    · exact absurd (sub_eq_zero.1 h) h1
    · exact h
  refine ⟨(2 * ω + 1).val, ?_⟩
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [ZMod.natCast_zmod_val]
  linear_combination 4 * hω

theorem exists_prime_modEq_Ioc (q : ℕ) [NeZero q] :
    ∀ᶠ B : ℕ in atTop, ∃ p : ℕ, p.Prime ∧ B < p ∧ p ≤ 2 * B ∧ p ≡ 1 [MOD q] := by
  set c : ℝ := ((Nat.totient q : ℕ) : ℝ)⁻¹ with hc
  have hcpos : 0 < c := by
    rw [hc]
    have : 0 < Nat.totient q := Nat.totient_pos.2 (NeZero.pos q)
    positivity
  set π : ℝ → ℕ := fun x => #{p ∈ Ioc 0 ⌊x⌋₊ | p.Prime ∧ p ≡ 1 [MOD q]} with hπ
  have ht := Nat.tendsto_card_prime_modEq_mul_log_div_atTop (q := q) (a := 1)
    (Nat.coprime_one_left q)
  have hev : ∀ᶠ x : ℝ in atTop,
      (π x : ℝ) * Real.log x / x ∈ Set.Ioo (9 / 10 * c) (11 / 10 * c) :=
    ht (Ioo_mem_nhds (by linarith) (by linarith))
  have h1 : ∀ᶠ B : ℕ in atTop,
      (π B : ℝ) * Real.log B / B ∈ Set.Ioo (9 / 10 * c) (11 / 10 * c) :=
    tendsto_natCast_atTop_atTop.eventually hev
  have h2 : ∀ᶠ B : ℕ in atTop, (π (2 * (B : ℝ)) : ℝ) * Real.log (2 * (B : ℝ)) / (2 * (B : ℝ)) ∈
      Set.Ioo (9 / 10 * c) (11 / 10 * c) :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos).eventually hev
  filter_upwards [h1, h2, eventually_ge_atTop 4] with B hB1 hB2 hB4
  have hBR : (4 : ℝ) ≤ B := by exact_mod_cast hB4
  have hfl1 : ⌊(B : ℝ)⌋₊ = B := Nat.floor_natCast B
  have hfl2 : ⌊2 * (B : ℝ)⌋₊ = 2 * B := by
    rw [show (2 * (B : ℝ)) = ((2 * B : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogB : 2 * Real.log 2 ≤ Real.log B := by
    rw [← hlog4]
    exact Real.log_le_log (by norm_num) hBR
  have hlog2B : Real.log (2 * (B : ℝ)) = Real.log 2 + Real.log B :=
    Real.log_mul (by norm_num) (by linarith)
  have hBpos : (0 : ℝ) < B := by linarith
  have hu := hB1.2
  have hl := hB2.1
  rw [div_lt_iff₀ hBpos] at hu
  rw [lt_div_iff₀ (by linarith)] at hl
  have hcount : π B < π (2 * (B : ℝ)) := by
    by_contra hcon
    push Not at hcon
    have hyx : (π (2 * (B : ℝ)) : ℝ) ≤ π B := by exact_mod_cast hcon
    have hx0 : (0 : ℝ) ≤ π B := Nat.cast_nonneg _
    have hcB : 0 < c * B := mul_pos hcpos hBpos
    rw [hlog2B] at hl
    have h1 := mul_le_mul_of_nonneg_right hyx
      (by linarith : (0 : ℝ) ≤ Real.log 2 + Real.log B)
    have h2 := mul_nonneg hx0 (by linarith : (0 : ℝ) ≤ Real.log B - 2 * Real.log 2)
    nlinarith
  simp only [hπ, hfl1, hfl2] at hcount
  have hsub : {p ∈ Ioc 0 B | p.Prime ∧ p ≡ 1 [MOD q]} ⊆
      {p ∈ Ioc 0 (2 * B) | p.Prime ∧ p ≡ 1 [MOD q]} := by
    intro p hp
    simp only [mem_filter, mem_Ioc] at hp ⊢
    exact ⟨⟨hp.1.1, by omega⟩, hp.2⟩
  obtain ⟨p, hp2, hp1⟩ := exists_of_ssubset (ssubset_of_subset_of_ne hsub (fun h => by
    rw [h] at hcount
    exact lt_irrefl _ hcount))
  simp only [mem_filter, mem_Ioc] at hp1 hp2
  refine ⟨p, hp2.2.1, ?_, hp2.1.2, hp2.2.2⟩
  by_contra hle
  exact hp1 ⟨⟨hp2.1.1, by omega⟩, hp2.2⟩

theorem not_isCertificate_of_coprime :
    ∀ (B P N n r : ℕ) (Θ : ℕ → Prop), 1 ≤ B → 0 < P → (∀ q ∈ Icc 1 B, Nat.Coprime P q) →
      4 * B ^ 2 * P ≤ N → (∀ x ∈ Ico n (n + N), x ≡ r [MOD P] → ¬ Θ x) →
      ∀ f : ℕ → ℝ, ¬ IsCertificate B n N Θ f := by
  intro B P N n r Θ hB hP0 hP hfit hfail f hf
  rcases Nat.lt_or_ge 1 P with hP1 | hP1
  · have hBP : B < P := by
      by_contra hle
      push Not at hle
      have h := hP P (mem_Icc.2 ⟨hP0, hle⟩)
      rw [Nat.coprime_self] at h
      omega
    have hN : 4 * B ^ 3 ≤ N := by
      calc 4 * B ^ 3 = 4 * B ^ 2 * B := by ring
        _ ≤ 4 * B ^ 2 * P := Nat.mul_le_mul_left _ hBP.le
        _ ≤ N := hfit
    exact not_isCertificate_of_residue_class B P N n r Θ hB hP0 hP hfit hN hfail f hf
  · obtain ⟨-, hneg, hpos⟩ := hf
    have hP1' : P = 1 := by omega
    have hle : ∑ x ∈ Ico n (n + N), f x ≤ 0 := sum_nonpos fun x hx =>
      hneg x hx (hfail x hx (by rw [hP1']; exact Nat.modEq_one))
    linarith

theorem landau_problems : Statements.LandauProblems := by
  have h2 : ∀ᶠ B : ℕ in atTop, ∃ p : ℕ, p.Prime ∧ 2 * B < p ∧ p ≤ 2 * (2 * B) ∧ p ≡ 1 [MOD 3] :=
    (tendsto_id.const_mul_atTop' (by norm_num : 0 < 2)).eventually (exists_prime_modEq_Ioc 3)
  refine ⟨fun B n N hB hn hN f => ?_, ?_⟩
  · obtain ⟨p, hp, hBp, hp2B⟩ := Nat.exists_prime_lt_and_le_two_mul B (by omega)
    have hfit : 4 * B ^ 2 * p ≤ N := by
      calc 4 * B ^ 2 * p ≤ 4 * B ^ 2 * (2 * B) := Nat.mul_le_mul_left _ hp2B
        _ = 8 * B ^ 3 := by ring
        _ ≤ N := hN
    refine not_isCertificate_of_coprime B p N n 0 Nat.Prime hB hp.pos
      (coprime_of_prime_lt hp hBp) hfit ?_ f
    intro x hx hx0
    have hxn := (mem_Ico.1 hx).1
    exact not_prime_of_dvd_of_lt hp (Nat.modEq_zero_iff_dvd.1 hx0) (by omega)
  · filter_upwards [exists_prime_modEq_Ioc 4, h2, eventually_ge_atTop 1] with B hPR hPR' hB
    intro n N hn hN f
    obtain ⟨p, hp, hBp, hp2B, hp4⟩ := hPR
    obtain ⟨p', hp', hBp', hp4B, hp3⟩ := hPR'
    have hp3' : 3 < p' := by
      have : p' % 3 = 1 := hp3
      omega
    obtain ⟨r, hr⟩ := exists_dvd_sq_add_one hp hp4
    obtain ⟨s, hs⟩ := exists_dvd_sq_add_three hp' hp3 hp3'
    have hsq : ∀ x, 2 * B < x → x ≡ r [MOD p] → ¬ (x ^ 2 + 1).Prime := by
      intro x hx hxr
      have hd : p ∣ x ^ 2 + 1 :=
        Nat.modEq_zero_iff_dvd.1 (((hxr.pow 2).add_right 1).trans (Nat.modEq_zero_iff_dvd.2 hr))
      have hx2 : x ≤ x ^ 2 := Nat.le_self_pow (by norm_num) x
      exact not_prime_of_dvd_of_lt hp hd (by omega)
    refine ⟨?_, fun hN4 => ?_⟩
    · have hfit : 4 * B ^ 2 * p ≤ N := by
        calc 4 * B ^ 2 * p ≤ 4 * B ^ 2 * (2 * B) := Nat.mul_le_mul_left _ hp2B
          _ = 8 * B ^ 3 := by ring
          _ ≤ N := hN
      exact not_isCertificate_of_coprime B p N n r _ hB hp.pos (coprime_of_prime_lt hp hBp)
        hfit (fun x hx hxr => hsq x (lt_of_lt_of_le hn (mem_Ico.1 hx).1) hxr) f
    · have hpp : Nat.Coprime p p' := (Nat.coprime_primes hp hp').2 (by omega)
      obtain ⟨t, htr, hts⟩ := Nat.chineseRemainder hpp r s
      have hP0 : 0 < p * p' := Nat.mul_pos hp.pos hp'.pos
      have hcop : ∀ q ∈ Icc 1 B, Nat.Coprime (p * p') q := fun q hq =>
        Nat.Coprime.mul_left (coprime_of_prime_lt hp hBp q hq)
          (coprime_of_prime_lt hp' (by omega) q hq)
      have hfit : 4 * B ^ 2 * (p * p') ≤ N := by
        calc 4 * B ^ 2 * (p * p') ≤ 4 * B ^ 2 * ((2 * B) * (2 * (2 * B))) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul hp2B hp4B)
          _ = 32 * B ^ 4 := by ring
          _ ≤ N := hN4
      refine not_isCertificate_of_coprime B (p * p') N n t _ hB hP0 hcop hfit ?_ f
      intro x hx hxt
      have hxB : 2 * B < x := lt_of_lt_of_le hn (mem_Ico.1 hx).1
      have hx1 : x ≡ r [MOD p] := (Nat.ModEq.of_mul_right p' hxt).trans htr
      have hx2 : x ≡ s [MOD p'] := (Nat.ModEq.of_mul_left p hxt).trans hts
      have hd2 : p' ∣ x ^ 2 + 3 :=
        Nat.modEq_zero_iff_dvd.1 (((hx2.pow 2).add_right 3).trans (Nat.modEq_zero_iff_dvd.2 hs))
      have hxx : 2 * x ≤ x ^ 2 := by
        rw [sq]
        exact Nat.mul_le_mul_right x (by omega)
      rintro (h | h)
      · exact hsq x hxB hx1 h
      · exact not_prime_of_dvd_of_lt hp' hd2 (by omega) h

end B0101
