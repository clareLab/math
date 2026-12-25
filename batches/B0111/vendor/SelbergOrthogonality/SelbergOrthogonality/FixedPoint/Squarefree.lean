module

public import SelbergDefinitions.FixedPoint.Squarefree
public import Mathlib
public import PrimeNumberTheoremAnd.BrunTitchmarsh

@[expose] public section

noncomputable section

open Finset Real

namespace Selberg.FixedPoint

theorem sum_le_prod_of_two_le {ι : Type*} {a : ι → ℝ} :
    ∀ {s : Finset ι}, s.Nonempty → (∀ i ∈ s, 2 ≤ a i) → ∑ i ∈ s, a i ≤ ∏ i ∈ s, a i := by
  intro s
  induction s using Finset.cons_induction with
  | empty => intro h; exact absurd h (by simp)
  | cons i t hi ih =>
    intro _ ha
    rw [sum_cons, prod_cons]
    have h1 : 2 ≤ a i := ha i (mem_cons_self i t)
    have h2 : ∀ j ∈ t, 2 ≤ a j := fun j hj => ha j (mem_cons_of_mem hj)
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simp
    · have h3 := ih ht h2
      obtain ⟨j, hj⟩ := ht
      have h4 : 2 ≤ ∑ k ∈ t, a k :=
        (h2 j hj).trans (single_le_sum (fun k hk => by linarith [h2 k hk]) hj)
      nlinarith

theorem prod_le_rpow_sum {C r : ℝ} (hC : 0 < C) (hr : 0 < r) {s : Finset ℕ} (hs : s.Nonempty)
    {w : ℕ → ℝ} (hw0 : ∀ p ∈ s, 0 ≤ w p) (hw : ∀ p ∈ s, w p ≤ C * log p ^ (-r))
    (hlog : ∀ p ∈ s, 2 * C ^ (1 / r) ≤ log p) :
    ∏ p ∈ s, w p ≤ C * (∑ p ∈ s, log p) ^ (-r) := by
  set c := C ^ (1 / r) with hc
  have hc0 : 0 < c := by positivity
  have hcr : c ^ r = C := by
    rw [hc, ← rpow_mul hC.le, one_div_mul_cancel hr.ne', rpow_one]
  have hform : ∀ y : ℝ, 0 < y → (y / c) ^ (-r) = C * y ^ (-r) := by
    intro y hy
    rw [div_rpow hy.le hc0.le, rpow_neg hc0.le, hcr]
    field_simp
  have hpos : ∀ p ∈ s, 0 < log p := fun p hp => by
    have := hlog p hp
    linarith
  have key : ∀ p ∈ s, w p ≤ (log p / c) ^ (-r) := fun p hp => by
    rw [hform _ (hpos p hp)]
    exact hw p hp
  have h2 : ∀ p ∈ s, 2 ≤ log p / c := fun p hp => by
    rw [le_div_iff₀ hc0]
    exact hlog p hp
  have hsum : ∑ p ∈ s, log p / c ≤ ∏ p ∈ s, log p / c := sum_le_prod_of_two_le hs h2
  have hsum0 : 0 < ∑ p ∈ s, log p / c := by
    obtain ⟨p, hp⟩ := hs
    exact lt_of_lt_of_le (by linarith [h2 p hp])
      (single_le_sum (fun q hq => by linarith [h2 q hq]) hp)
  calc ∏ p ∈ s, w p ≤ ∏ p ∈ s, (log p / c) ^ (-r) :=
        prod_le_prod₀ hw0 key
    _ = (∏ p ∈ s, log p / c) ^ (-r) :=
        Real.finsetProd_rpow s _ (fun p hp => by linarith [h2 p hp]) _
    _ ≤ (∑ p ∈ s, log p / c) ^ (-r) := rpow_le_rpow_of_nonpos hsum0 hsum (by linarith)
    _ = C * (∑ p ∈ s, log p) ^ (-r) := by
        rw [← sum_div, hform]
        rw [← sum_div] at hsum0
        exact (div_pos_iff_of_pos_right hc0).mp hsum0

theorem card_le_of_mem {I : Finset ℕ} {x Y : ℝ} (hx : 0 ≤ x) (hY : 0 ≤ Y)
    (hI : ∀ u ∈ I, x ≤ u ∧ (u : ℝ) < x + Y) : (#I : ℝ) ≤ Y + 1 := by
  have hsub : I ⊆ Ico ⌈x⌉₊ ⌈x + Y⌉₊ := by
    intro u hu
    obtain ⟨h1, h2⟩ := hI u hu
    rw [mem_Ico]
    exact ⟨Nat.ceil_le.mpr h1, Nat.cast_lt.mp (h2.trans_le (Nat.le_ceil _))⟩
  have hc : (#I : ℝ) ≤ #(Ico ⌈x⌉₊ ⌈x + Y⌉₊) := by exact_mod_cast card_le_card hsub
  rw [Nat.card_Ico] at hc
  have h1 : (⌈x + Y⌉₊ : ℝ) < x + Y + 1 := Nat.ceil_lt_add_one (by linarith)
  have h2 : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
  by_cases hab : ⌈x⌉₊ ≤ ⌈x + Y⌉₊
  · rw [Nat.cast_sub hab] at hc
    linarith
  · rw [Nat.sub_eq_zero_of_le (by omega)] at hc
    simp at hc
    subst hc
    simp
    linarith

theorem prime_count {a y : ℝ} (ha : 0 < a) (hy : 2 ≤ y) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ a ≤ p ∧ (p : ℝ) ≤ a + y) : (#P : ℝ) ≤ 6004 * y / log y := by
  have hy0 : 0 < y := by linarith
  have hL : 0 < log y := Real.log_pos (by linarith)
  set t := y ^ (1 / 8 : ℝ) with ht
  have ht1 : 1 ≤ t := Real.one_le_rpow (by linarith) (by norm_num)
  have ht8 : t ^ 8 = y := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hy0.le]
    norm_num
  have hz : y ^ (1 / 2 : ℝ) = t ^ 4 := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hy0.le]
    norm_num
  have hz1 : 1 < y ^ (1 / 2 : ℝ) := Real.one_lt_rpow (by linarith) (by norm_num)
  have hlogz : log (y ^ (1 / 2 : ℝ)) = log y / 2 := by
    rw [Real.log_rpow hy0]
    ring
  have hLt : log y ≤ 8 * t := by
    have := Real.log_le_rpow_div hy0.le (show (0 : ℝ) < 1 / 8 by norm_num)
    rw [← ht] at this
    linarith
  have hsub : P ⊆ (Icc ⌈a⌉₊ ⌊a + y⌋₊).filter Nat.Prime := by
    intro p hp
    obtain ⟨h1, h2, h3⟩ := hP p hp
    simp only [mem_filter, mem_Icc]
    exact ⟨⟨Nat.ceil_le.mpr h2, Nat.le_floor h3⟩, h1⟩
  have hBT := BrunTitchmarsh.primesBetween_le a y (y ^ (1 / 2 : ℝ)) ha hy0 hz1
  have hcard : (#P : ℝ) ≤ BrunTitchmarsh.primesBetween a (a + y) := by
    unfold BrunTitchmarsh.primesBetween
    exact_mod_cast card_le_card hsub
  rw [hlogz, hz] at hBT
  have h5 : 1 + log y / 2 ≤ 5 * t := by linarith
  have h7 : 6 * t ^ 4 * (1 + log y / 2) ^ 3 * log y ≤ 6000 * y := by
    calc 6 * t ^ 4 * (1 + log y / 2) ^ 3 * log y ≤ 6 * t ^ 4 * (5 * t) ^ 3 * (8 * t) := by
          gcongr
      _ = 6000 * t ^ 8 := by ring
      _ = 6000 * y := by rw [ht8]
  have hLne := hL.ne'
  rw [le_div_iff₀ hL]
  calc (#P : ℝ) * log y ≤ (2 * y / (log y / 2) + 6 * t ^ 4 * (1 + log y / 2) ^ 3) * log y := by
        gcongr
        linarith
    _ = 4 * y + 6 * t ^ 4 * (1 + log y / 2) ^ 3 * log y := by
        field_simp
        ring
    _ ≤ 6004 * y := by linarith

theorem exists_subset_sum_between {f : ℕ → ℝ} {A T : ℝ} (hT : 0 ≤ T) (hA : 0 ≤ A) :
    ∀ s : Finset ℕ, (∀ p ∈ s, 0 ≤ f p ∧ f p ≤ A) → T ≤ ∑ p ∈ s, f p →
      ∃ t ⊆ s, T ≤ ∑ p ∈ t, f p ∧ ∑ p ∈ t, f p ≤ T + A := by
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro _ h
    refine ⟨∅, subset_rfl, ?_, ?_⟩ <;> simp at h ⊢ <;> linarith
  | insert a s ha ih =>
    intro hf hsum
    by_cases h : T ≤ ∑ p ∈ s, f p
    · obtain ⟨t, hts, h1, h2⟩ := ih (fun p hp => hf p (mem_insert_of_mem hp)) h
      exact ⟨t, hts.trans (subset_insert a s), h1, h2⟩
    · refine ⟨insert a s, subset_rfl, hsum, ?_⟩
      rw [sum_insert ha]
      have := (hf a (mem_insert_self a s)).2
      linarith

theorem summable_log_rpow {r : ℝ} (hr : 1 < r) :
    Summable (fun k : ℕ => log ((k : ℝ) + 2) ^ (-r) / ((k : ℝ) + 2)) := by
  set f : ℕ → ℝ := fun n => log (n : ℝ) ^ (-r) / n with hf
  have hnn : ∀ n, 0 ≤ f n := fun n => by
    simp only [hf]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have : 0 ≤ log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
      positivity
  have hmono : ∀ᶠ k in Filter.atTop, f (k + 1) ≤ f k := by
    filter_upwards [Filter.eventually_ge_atTop 2] with k hk
    simp only [hf]
    have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have h1 : 0 < log (k : ℝ) := Real.log_pos (by linarith)
    have h2 : log (k : ℝ) ≤ log ((k + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by linarith) (by push_cast; linarith)
    have h3 : log ((k + 1 : ℕ) : ℝ) ^ (-r) ≤ log (k : ℝ) ^ (-r) :=
      rpow_le_rpow_of_nonpos h1 h2 (by linarith)
    exact div_le_div₀ (by positivity) h3 (by positivity) (by push_cast; linarith)
  have hcond : Summable (fun k : ℕ => (2 : ℝ) ^ k * f (2 ^ k)) := by
    have hs : Summable (fun k : ℕ => log 2 ^ (-r) * ((k : ℝ) ^ r)⁻¹) :=
      (Real.summable_nat_rpow_inv.mpr hr).mul_left _
    refine hs.congr (fun k => ?_)
    simp only [hf]
    push_cast
    rw [Real.log_pow, Real.mul_rpow (Nat.cast_nonneg k) (Real.log_nonneg one_le_two),
      ← Real.rpow_neg (Nat.cast_nonneg k)]
    have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
    field_simp
  have hsf : Summable f :=
    (summable_condensed_iff_of_eventually_nonneg (Filter.Eventually.of_forall hnn) hmono).mp hcond
  refine ((summable_nat_add_iff 2).mpr hsf).congr (fun k => ?_)
  simp only [hf]
  push_cast
  rfl

namespace LogWeight

variable {C r : ℝ} {w : ArithmeticFunction ℝ}

theorem sum_log_primeFactors {n : ℕ} (hn : Squarefree n) :
    ∑ p ∈ n.primeFactors, log p = log n := by
  conv_rhs => rw [← Nat.prod_primeFactors_of_squarefree hn]
  rw [Nat.cast_prod, Real.log_prod]
  intro p hp
  exact Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero

theorem eq_prod (hw : LogWeight C r w) {n : ℕ} (hn : Squarefree n) :
    w n = ∏ p ∈ n.primeFactors, w p :=
  (hw.mult.prod_primeFactors hn).symm

theorem prod_le (hw : LogWeight C r w) (hC : 0 < C) (hr : 0 < r) {n : ℕ} (hn : w n ≠ 0)
    {s : Finset ℕ} (hs : s ⊆ n.primeFactors) (hne : s.Nonempty) :
    ∏ p ∈ s, w p ≤ C * (∑ p ∈ s, log p) ^ (-r) :=
  prod_le_rpow_sum hC hr hne (fun p _ => hw.nonneg p)
    (fun p hp => hw.prime p (Nat.prime_of_mem_primeFactors (hs hp)))
    (fun p hp => ((hw.support n hn).2 p (hs hp)))

theorem le (hw : LogWeight C r w) (hC : 0 < C) (hr : 0 < r) {v : ℕ} (hv : 1 < v) :
    w v ≤ C * log v ^ (-r) := by
  by_cases h0 : w v = 0
  · rw [h0]
    have : 0 < log v := Real.log_pos (by exact_mod_cast hv)
    positivity
  have hsq := (hw.support v h0).1
  rw [hw.eq_prod hsq, ← sum_log_primeFactors hsq]
  exact hw.prod_le hC hr h0 subset_rfl (Nat.nonempty_primeFactors.mpr hv)

theorem summable (hw : LogWeight C r w) (hC : 0 < C) (hr : 1 < r) :
    Summable (fun m : ℕ => w m / m) := by
  have h := (summable_log_rpow hr).mul_left C
  have h2 : Summable (fun k : ℕ => w (k + 2) / ((k + 2 : ℕ) : ℝ)) := by
    refine Summable.of_nonneg_of_le (fun k => div_nonneg (hw.nonneg _) (by positivity))
      (fun k => ?_) h
    have := hw.le hC (by linarith) (show 1 < k + 2 by omega)
    push_cast at this ⊢
    rw [← mul_div_assoc]
    gcongr
  exact (summable_nat_add_iff 2).mp h2

theorem tsum_le (hw : LogWeight C r w) (hC : 0 < C) (hr : 1 < r) :
    ∑' k : ℕ, w (k + 2) / ((k + 2 : ℕ) : ℝ) ≤
      C * ∑' k : ℕ, log ((k : ℝ) + 2) ^ (-r) / ((k : ℝ) + 2) := by
  rw [← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun k => ?_) ((summable_nat_add_iff 2).mpr (hw.summable hC hr))
    ((summable_log_rpow hr).mul_left C)
  have := hw.le hC (by linarith) (show 1 < k + 2 by omega)
  push_cast at this ⊢
  rw [← mul_div_assoc]
  gcongr

theorem sum_Icc_two_le (hw : LogWeight C r w) (hC : 0 < C) (hr : 1 < r) (M : ℕ) :
    ∑ m ∈ Icc 2 M, w m / m ≤ ∑' k : ℕ, w (k + 2) / ((k + 2 : ℕ) : ℝ) := by
  have hs := (summable_nat_add_iff 2).mpr (hw.summable hC hr)
  have : Icc 2 M = Ico 2 (M + 1) := rfl
  rw [this, sum_Ico_eq_sum_range]
  simp_rw [add_comm 2]
  exact hs.sum_le_tsum _ (fun k _ => div_nonneg (hw.nonneg _) (by positivity))

theorem sum_Icc_one_le (hw : LogWeight C r w) (hC : 0 < C) (hr : 1 < r) (M : ℕ) :
    ∑ m ∈ Icc 1 M, w m / m ≤ 1 + ∑' k : ℕ, w (k + 2) / ((k + 2 : ℕ) : ℝ) := by
  have hsub : Icc 1 M ⊆ insert 1 (Icc 2 M) := by
    intro m hm
    simp only [mem_Icc, mem_insert] at hm ⊢
    omega
  have h1 : (1 : ℕ) ∉ Icc 2 M := by simp
  calc ∑ m ∈ Icc 1 M, w m / m ≤ ∑ m ∈ insert 1 (Icc 2 M), w m / m :=
        sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => div_nonneg (hw.nonneg _) (by positivity))
    _ = 1 + ∑ m ∈ Icc 2 M, w m / m := by
        rw [sum_insert h1, hw.mult.map_one]
        simp
    _ ≤ _ := by linarith [hw.sum_Icc_two_le hC hr M]

theorem mul_prime_le (hw : LogWeight C r w) (m p : ℕ) : w (m * p) ≤ w m * w p := by
  by_cases h : w (m * p) = 0
  · rw [h]
    exact mul_nonneg (hw.nonneg _) (hw.nonneg _)
  · exact (hw.mult.map_mul_of_coprime (Nat.coprime_of_squarefree_mul (hw.support _ h).1)).le

theorem le_of_small_factors (hw : LogWeight C r w) (hC : 0 < C) (hr : 0 < r) {X : ℝ}
    (hX : 1 < X) {u : ℕ} (hu : X ≤ u)
    (hsmall : ∀ p ∈ u.primeFactors, (p : ℝ) < X ^ (0.99 : ℝ)) :
    w u ≤ (C * (log X / 500) ^ (-r)) ^ 2 := by
  by_cases h0 : w u = 0
  · rw [h0]
    positivity
  have hsq := (hw.support u h0).1
  have hL : 0 < log X := Real.log_pos hX
  have hlogu : log X ≤ log u := Real.log_le_log (by linarith) hu
  have hsum : ∑ p ∈ u.primeFactors, log (p : ℝ) = log u := sum_log_primeFactors hsq
  have hbound : ∀ p ∈ u.primeFactors, 0 ≤ log (p : ℝ) ∧ log (p : ℝ) ≤ 0.99 * log X := by
    intro p hp
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le
    refine ⟨Real.log_nonneg hp1, ?_⟩
    have := Real.log_le_log (by linarith) (hsmall p hp).le
    rwa [Real.log_rpow (by linarith)] at this
  obtain ⟨t, hts, ht1, ht2⟩ := exists_subset_sum_between (f := fun p : ℕ => log (p : ℝ))
    (T := log X / 500) (A := 0.99 * log X) (by positivity) (by positivity) u.primeFactors hbound
    (by rw [hsum]; linarith)
  have hcompl : log X / 500 ≤ ∑ p ∈ u.primeFactors \ t, log (p : ℝ) := by
    have := sum_sdiff hts (f := fun p : ℕ => log (p : ℝ))
    linarith
  have htne : t.Nonempty := by
    rcases t.eq_empty_or_nonempty with h | h
    · rw [h] at ht1
      simp at ht1
      linarith
    · exact h
  have hcne : (u.primeFactors \ t).Nonempty := by
    rcases (u.primeFactors \ t).eq_empty_or_nonempty with h | h
    · rw [h] at hcompl
      simp at hcompl
      linarith
    · exact h
  have e1 := hw.prod_le hC hr h0 hts htne
  have e2 := hw.prod_le hC hr h0 sdiff_subset hcne
  have hT : 0 < log X / 500 := by positivity
  have f1 : C * (∑ p ∈ t, log (p : ℝ)) ^ (-r) ≤ C * (log X / 500) ^ (-r) :=
    mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hT ht1 (by linarith)) hC.le
  have f2 : C * (∑ p ∈ u.primeFactors \ t, log (p : ℝ)) ^ (-r) ≤ C * (log X / 500) ^ (-r) :=
    mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hT hcompl (by linarith)) hC.le
  rw [hw.eq_prod hsq, ← prod_sdiff hts, sq]
  exact mul_le_mul (e2.trans f2) (e1.trans f1) (prod_nonneg fun p _ => hw.nonneg p)
    (by positivity)

theorem rpow_two_pow_hundred {X a : ℝ} (hX : (2 : ℝ) ^ (100 : ℕ) ≤ X) (ha : 0 ≤ a) :
    (2 : ℝ) ^ (100 * a) ≤ X ^ a := by
  rw [Real.rpow_mul (by norm_num)]
  exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hX) ha

theorem sum_large_factor_le (hw : LogWeight C r w) (hC : 0 < C) (hr : 0 < r)
    {X x Y : ℝ} (hX : (2 : ℝ) ^ (100 : ℕ) ≤ X) (hxX : X ≤ x) (hxY : x + Y ≤ 2 * X)
    (hY : X ^ (0.29 : ℝ) ≤ Y) {J : Finset ℕ} (hJ : ∀ u ∈ J, x ≤ u ∧ (u : ℝ) < x + Y)
    {m0 : ℕ} (hm0 : 1 ≤ m0)
    (hfac : ∀ u ∈ J, w u ≠ 0 → ∃ p ∈ u.primeFactors, X ^ (0.99 : ℝ) ≤ p ∧ m0 ≤ u / p) :
    ∑ u ∈ J, w u ≤ 6004 / 0.27 * C * 0.99 ^ (-r) * Y * log X ^ (-(r + 1)) *
      ∑ m ∈ Icc m0 ⌊2 * X ^ (0.01 : ℝ)⌋₊, w m / m := by
  have hX0 : (0 : ℝ) < X := lt_of_lt_of_le (by positivity) hX
  have hX1 : (1 : ℝ) < X := lt_of_lt_of_le (by norm_num) hX
  have hL : 0 < log X := Real.log_pos hX1
  have h01 : (2 : ℝ) ≤ X ^ (0.01 : ℝ) := by
    have := rpow_two_pow_hundred hX (show (0 : ℝ) ≤ 0.01 by norm_num)
    rwa [show (100 : ℝ) * 0.01 = 1 by norm_num, Real.rpow_one] at this
  have hXsplit : X ^ (0.01 : ℝ) * X ^ (0.99 : ℝ) = X := by
    rw [← Real.rpow_add hX0]
    norm_num
  have h99 : 0 < X ^ (0.99 : ℝ) := by positivity
  set M := ⌊2 * X ^ (0.01 : ℝ)⌋₊ with hM
  set N := ⌊2 * X⌋₊ with hN
  set S := ((Icc m0 M) ×ˢ (Icc 1 N)).filter
    (fun q : ℕ × ℕ => q.2.Prime ∧ X ^ (0.99 : ℝ) ≤ q.2 ∧ q.1 * q.2 ∈ J) with hS
  have step1 : ∑ u ∈ J, w u ≤ ∑ q ∈ S, w (q.1 * q.2) := by
    rw [← sum_fiberwise_of_maps_to (g := fun q : ℕ × ℕ => q.1 * q.2) (t := J)
      (fun q hq => (mem_filter.mp hq).2.2.2)]
    refine sum_le_sum (fun u hu => ?_)
    by_cases h0 : w u = 0
    · rw [h0]
      exact sum_nonneg (fun _ _ => hw.nonneg _)
    obtain ⟨p, hp, hpX, hm⟩ := hfac u hu h0
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpu := Nat.dvd_of_mem_primeFactors hp
    have hu0 : u ≠ 0 := (Nat.mem_primeFactors.mp hp).2.2
    have hdm : u / p * p = u := Nat.div_mul_cancel hpu
    obtain ⟨hxu, hux⟩ := hJ u hu
    have hu2X : (u : ℝ) < 2 * X := by linarith
    have hpu' : (p : ℝ) ≤ u := by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hu0) hpu
    have hmem : (u / p, p) ∈ S.filter (fun q : ℕ × ℕ => q.1 * q.2 = u) := by
      simp only [hS, mem_filter, mem_product, mem_Icc]
      refine ⟨⟨⟨⟨hm, ?_⟩, hpp.one_lt.le, ?_⟩, hpp, hpX, by rw [hdm]; exact hu⟩, hdm⟩
      · apply Nat.le_floor
        have hc : ((u / p : ℕ) : ℝ) * p = u := by exact_mod_cast hdm
        have : ((u / p : ℕ) : ℝ) * X ^ (0.99 : ℝ) < 2 * X ^ (0.01 : ℝ) * X ^ (0.99 : ℝ) := by
          calc ((u / p : ℕ) : ℝ) * X ^ (0.99 : ℝ) ≤ ((u / p : ℕ) : ℝ) * p := by gcongr
            _ = u := hc
            _ < 2 * X := hu2X
            _ = 2 * X ^ (0.01 : ℝ) * X ^ (0.99 : ℝ) := by rw [mul_assoc, hXsplit]
        exact (lt_of_mul_lt_mul_right this h99.le).le
      · apply Nat.le_floor
        linarith
    calc w u = w (u / p * p) := by rw [hdm]
      _ ≤ ∑ q ∈ S with q.1 * q.2 = u, w (q.1 * q.2) :=
        single_le_sum (f := fun q : ℕ × ℕ => w (q.1 * q.2)) (fun q _ => hw.nonneg _) hmem
  have step2 : ∑ q ∈ S, w (q.1 * q.2) ≤ ∑ q ∈ S, w q.1 * w q.2 :=
    sum_le_sum (fun q _ => hw.mul_prime_le q.1 q.2)
  set P : ℕ → Finset ℕ := fun m => (Icc 1 N).filter
    (fun p => p.Prime ∧ X ^ (0.99 : ℝ) ≤ p ∧ m * p ∈ J) with hP
  have step3 : ∑ q ∈ S, w q.1 * w q.2 = ∑ m ∈ Icc m0 M, w m * ∑ p ∈ P m, w p := by
    rw [hS, sum_filter, sum_product]
    refine sum_congr rfl (fun m _ => ?_)
    rw [mul_sum, hP, sum_filter]
  set B := 6004 / 0.27 * C * 0.99 ^ (-r) * Y * log X ^ (-(r + 1)) with hB
  have step4 : ∀ m ∈ Icc m0 M, w m * ∑ p ∈ P m, w p ≤ B * (w m / m) := by
    intro m hm
    rw [mem_Icc] at hm
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm0.trans hm.1
    have hm0' : (0 : ℝ) < m := by linarith
    have hmM : (m : ℝ) ≤ 2 * X ^ (0.01 : ℝ) :=
      (Nat.cast_le.mpr hm.2).trans (Nat.floor_le (by positivity))
    have hYm : X ^ (0.27 : ℝ) ≤ Y / m := by
      rw [le_div_iff₀ hm0']
      calc X ^ (0.27 : ℝ) * m ≤ X ^ (0.27 : ℝ) * (2 * X ^ (0.01 : ℝ)) := by gcongr
        _ ≤ X ^ (0.27 : ℝ) * (X ^ (0.01 : ℝ) * X ^ (0.01 : ℝ)) := by gcongr
        _ = X ^ (0.29 : ℝ) := by rw [← Real.rpow_add hX0, ← Real.rpow_add hX0]; norm_num
        _ ≤ Y := hY
    have h27 : (2 : ℝ) ≤ X ^ (0.27 : ℝ) := by
      have := rpow_two_pow_hundred hX (show (0 : ℝ) ≤ 0.27 by norm_num)
      have h2 : (2 : ℝ) ≤ 2 ^ (100 * (0.27 : ℝ)) := by
        apply Real.self_le_rpow_of_one_le (by norm_num)
        norm_num
      linarith
    have hYm2 : 2 ≤ Y / m := h27.trans hYm
    have hlogYm : 0.27 * log X ≤ log (Y / m) := by
      have := Real.log_le_log (by positivity) hYm
      rwa [Real.log_rpow hX0] at this
    have hcount : (#(P m) : ℝ) ≤ 6004 * (Y / m) / log (Y / m) := by
      apply prime_count (a := x / m) (div_pos (by linarith) hm0') hYm2
      intro p hp
      simp only [hP, mem_filter, mem_Icc] at hp
      obtain ⟨_, hpp, _, hmp⟩ := hp
      obtain ⟨h1, h2⟩ := hJ _ hmp
      push_cast at h1 h2
      refine ⟨hpp, ?_, ?_⟩
      · rw [div_le_iff₀ hm0']
        linarith
      · rw [← add_div, le_div_iff₀ hm0']
        linarith
    have hwp : ∀ p ∈ P m, w p ≤ C * 0.99 ^ (-r) * log X ^ (-r) := by
      intro p hp
      simp only [hP, mem_filter, mem_Icc] at hp
      obtain ⟨_, hpp, hpX, _⟩ := hp
      have hlp : 0.99 * log X ≤ log (p : ℝ) := by
        have := Real.log_le_log (by positivity) hpX
        rwa [Real.log_rpow hX0] at this
      calc w p ≤ C * log (p : ℝ) ^ (-r) := hw.prime p hpp
        _ ≤ C * (0.99 * log X) ^ (-r) :=
          mul_le_mul_of_nonneg_left
            (rpow_le_rpow_of_nonpos (mul_pos (by norm_num) hL) hlp (by linarith)) hC.le
        _ = C * 0.99 ^ (-r) * log X ^ (-r) := by
          rw [Real.mul_rpow (by norm_num) hL.le]
          ring
    have hsumP : ∑ p ∈ P m, w p ≤ #(P m) * (C * 0.99 ^ (-r) * log X ^ (-r)) := by
      have := sum_le_sum hwp
      simpa using this
    have hc2 : (#(P m) : ℝ) ≤ 6004 * (Y / m) / (0.27 * log X) :=
      hcount.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hlogYm)
    have hLr : log X ^ (-(r + 1)) = log X ^ (-r) / log X := by
      rw [neg_add, Real.rpow_add hL, Real.rpow_neg_one]
      ring
    calc w m * ∑ p ∈ P m, w p ≤ w m * (6004 * (Y / m) / (0.27 * log X) *
          (C * 0.99 ^ (-r) * log X ^ (-r))) := by
          gcongr
          · exact hw.nonneg m
          · exact hsumP.trans (by gcongr)
      _ = B * (w m / m) := by
          rw [hB, hLr]
          field_simp
  calc ∑ u ∈ J, w u ≤ ∑ m ∈ Icc m0 M, w m * ∑ p ∈ P m, w p := by
        rw [← step3]
        exact step1.trans step2
    _ ≤ ∑ m ∈ Icc m0 M, B * (w m / m) := sum_le_sum step4
    _ = B * ∑ m ∈ Icc m0 M, w m / m := by rw [mul_sum]

end LogWeight

theorem squarefree_sums {C r : ℝ} (hC : 1 ≤ C) (hr : 2 ≤ r) :
    ∃ K : ℝ, 0 < K ∧ ∀ w : ArithmeticFunction ℝ, LogWeight C r w →
      (∀ v : ℕ, 1 < v → w v ≤ C * log v ^ (-r)) ∧
      Summable (fun m : ℕ => w m / m) ∧
      ∀ X x Y : ℝ, 2 ≤ X → X ≤ x → x + Y ≤ 2 * X → X ^ (0.29 : ℝ) ≤ Y →
      ∀ I : Finset ℕ, (∀ u ∈ I, x ≤ u ∧ (u : ℝ) < x + Y) →
        ∑ u ∈ I, w u ≤ K * Y / log X ^ (r + 1) ∧
        ∑ u ∈ I with ¬ u.Prime, w u ≤
          K * Y / log X ^ (r + 1) *
            (∑' m : ℕ, w (m + 2) / ((m + 2 : ℕ) : ℝ) + log X ^ (1 - r)) := by
  classical
  have hC0 : 0 < C := by linarith
  have hr0 : 0 < r := by linarith
  have hr1 : 1 < r := by linarith
  set L0 := log ((2 : ℝ) ^ (100 : ℕ)) with hL0
  have hL0pos : 1 ≤ L0 := by
    rw [hL0, Real.log_pow]
    have := Real.log_two_gt_d9
    push_cast
    linarith
  set Sg := ∑' k : ℕ, log ((k : ℝ) + 2) ^ (-r) / ((k : ℝ) + 2) with hSg
  have hSg0 : 0 ≤ Sg := tsum_nonneg (fun k => by
    have : 0 ≤ log ((k : ℝ) + 2) := Real.log_nonneg (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
    positivity)
  set K1 := 6004 / 0.27 * C * 0.99 ^ (-r) with hK1
  set K2 := 2 * C ^ 2 * ((500 : ℝ) ^ r) ^ 2 with hK2
  set Ks := 2 * C * log 2 ^ (-r) * (L0 ^ (r + 1) + L0 ^ (2 * r)) with hKs
  have hK10 : 0 ≤ K1 := by positivity
  have hK20 : 0 ≤ K2 := by positivity
  have hlog2 : 0 < log (2 : ℝ) := Real.log_pos one_lt_two
  have hKs0 : 0 < Ks := by
    have : 0 < L0 := by linarith
    positivity
  have hKA : 0 ≤ K1 * (1 + C * Sg) + K2 := by
    have := mul_nonneg hK10 (add_nonneg zero_le_one (mul_nonneg hC0.le hSg0))
    linarith
  set Kt := Ks + K1 * (1 + C * Sg) + K2 with hKt
  refine ⟨Kt, by rw [hKt]; linarith, fun w hw => ?_⟩
  refine ⟨fun v hv => hw.le hC0 hr0 hv, hw.summable hC0 hr1, ?_⟩
  intro X x Y hX hxX hxY hY I hI
  have hX0 : 0 < X := by linarith
  have hY1 : 1 ≤ Y := (Real.one_le_rpow (by linarith) (by norm_num)).trans hY
  have hY0 : 0 ≤ Y := by linarith
  have hcard : (#I : ℝ) ≤ 2 * Y := by
    have := card_le_of_mem (by linarith) (by linarith) hI
    linarith
  set L := log X with hLdef
  have hL : 0 < L := Real.log_pos (by linarith)
  set E := L ^ (-(r + 1)) with hE
  set F := L ^ (1 - r) with hF
  have hE0 : 0 ≤ E := by positivity
  have hF0 : 0 ≤ F := by positivity
  have hYE : 0 ≤ Y * E := mul_nonneg hY0 hE0
  have hdiv : ∀ K : ℝ, K * Y / L ^ (r + 1) = K * Y * E := by
    intro K
    rw [hE, Real.rpow_neg hL.le, div_eq_mul_inv]
  have hEF : E * F = L ^ (-(2 * r)) := by
    rw [hE, hF, ← Real.rpow_add hL]
    congr 1
    ring
  set Sw := ∑' m : ℕ, w (m + 2) / ((m + 2 : ℕ) : ℝ) with hSw
  have hSw0 : 0 ≤ Sw := tsum_nonneg (fun k => div_nonneg (hw.nonneg _) (by positivity))
  have hIcomp : ∑ u ∈ I with ¬ u.Prime, w u ≤ ∑ u ∈ I, w u :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun u _ _ => hw.nonneg u)
  rw [hdiv]
  by_cases hbig : (2 : ℝ) ^ (100 : ℕ) ≤ X
  · have hL1 : 1 ≤ L := by
      have := Real.log_le_log (by positivity) hbig
      linarith
    have hF1 : F ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith)
    have hB2 : (C * (L / 500) ^ (-r)) ^ 2 = C ^ 2 * ((500 : ℝ) ^ r) ^ 2 * (E * F) := by
      rw [hEF, Real.div_rpow hL.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 500)]
      rw [show -(2 * r) = -r + -r by ring, Real.rpow_add hL]
      field_simp
    have small : ∀ J ⊆ I, (∀ u ∈ J, ∀ p ∈ u.primeFactors, (p : ℝ) < X ^ (0.99 : ℝ)) →
        ∑ u ∈ J, w u ≤ K2 * Y * (E * F) := by
      intro J hJI hJ
      have hterm : ∀ u ∈ J, w u ≤ (C * (L / 500) ^ (-r)) ^ 2 := fun u hu =>
        hw.le_of_small_factors hC0 hr0 (by linarith) (hxX.trans (hI u (hJI hu)).1) (hJ u hu)
      have hcJ : (#J : ℝ) ≤ 2 * Y :=
        (by exact_mod_cast card_le_card hJI : (#J : ℝ) ≤ #I).trans hcard
      calc ∑ u ∈ J, w u ≤ #J * (C * (L / 500) ^ (-r)) ^ 2 := by
            have := sum_le_sum hterm
            simpa using this
        _ ≤ 2 * Y * (C * (L / 500) ^ (-r)) ^ 2 := by gcongr
        _ = K2 * Y * (E * F) := by rw [hB2, hK2]; ring
    have large : ∀ J ⊆ I, ∀ m0 : ℕ, 1 ≤ m0 →
        (∀ u ∈ J, w u ≠ 0 → ∃ p ∈ u.primeFactors, X ^ (0.99 : ℝ) ≤ p ∧ m0 ≤ u / p) →
        ∑ u ∈ J, w u ≤ K1 * Y * E * ∑ m ∈ Icc m0 ⌊2 * X ^ (0.01 : ℝ)⌋₊, w m / m := by
      intro J hJI m0 hm0 hfac
      have := hw.sum_large_factor_le hC0 hr0 hbig hxX hxY hY (fun u hu => hI u (hJI hu)) hm0 hfac
      simpa [hK1, hE, mul_assoc] using this
    have hdiv1 : ∀ u : ℕ, ∀ p ∈ u.primeFactors, 1 ≤ u / p := by
      intro u p hp
      have h := Nat.mem_primeFactors.mp hp
      exact Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero h.2.2) h.2.1) h.1.pos
    set Pbig : ℕ → Prop := fun u => ∃ p ∈ u.primeFactors, X ^ (0.99 : ℝ) ≤ p with hPbig
    constructor
    · rw [← sum_filter_add_sum_filter_not I Pbig]
      have h1 := large (I.filter Pbig) (filter_subset _ _) 1 le_rfl (fun u hu _ => by
        obtain ⟨p, hp, hpX⟩ := (mem_filter.mp hu).2
        exact ⟨p, hp, hpX, hdiv1 u p hp⟩)
      have h2 := small (I.filter (fun u => ¬ Pbig u)) (filter_subset _ _) (fun u hu p hp => by
        have h := (mem_filter.mp hu).2
        exact lt_of_not_ge (fun hge => h ⟨p, hp, hge⟩))
      have h3 := hw.sum_Icc_one_le hC0 hr1 ⌊2 * X ^ (0.01 : ℝ)⌋₊
      have h3' := hw.tsum_le hC0 hr1
      have h4 : K1 * Y * E * ∑ m ∈ Icc 1 ⌊2 * X ^ (0.01 : ℝ)⌋₊, w m / m ≤
          K1 * Y * E * (1 + C * Sg) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg (mul_nonneg hK10 hY0) hE0)
        linarith
      have h5 : K2 * Y * (E * F) ≤ K2 * Y * E := by
        have := mul_le_mul_of_nonneg_left hF1 (mul_nonneg (mul_nonneg hK20 hY0) hE0)
        linarith
      have hid : Kt * Y * E = Ks * (Y * E) + K1 * Y * E * (1 + C * Sg) + K2 * Y * E := by
        rw [hKt]
        ring
      have hpos : 0 ≤ Ks * (Y * E) := mul_nonneg hKs0.le hYE
      linarith
    · rw [← sum_filter_add_sum_filter_not (I.filter fun u => ¬ u.Prime) Pbig]
      have hsub : I.filter (fun u => ¬ u.Prime) ⊆ I := filter_subset _ _
      have h1 := large ((I.filter fun u => ¬ u.Prime).filter Pbig)
        ((filter_subset _ _).trans hsub) 2 (by norm_num) (fun u hu _ => by
        obtain ⟨hu', p, hp, hpX⟩ := mem_filter.mp hu
        have hnp := (mem_filter.mp hu').2
        refine ⟨p, hp, hpX, ?_⟩
        have h1 := hdiv1 u p hp
        have hdm : u / p * p = u := Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors hp)
        by_contra hlt
        have h11 : u / p = 1 := by omega
        rw [h11, one_mul] at hdm
        exact hnp (hdm ▸ Nat.prime_of_mem_primeFactors hp))
      have h2 := small ((I.filter fun u => ¬ u.Prime).filter (fun u => ¬ Pbig u))
        ((filter_subset _ _).trans hsub) (fun u hu p hp => by
        have h := (mem_filter.mp hu).2
        exact lt_of_not_ge (fun hge => h ⟨p, hp, hge⟩))
      have h3 := hw.sum_Icc_two_le hC0 hr1 ⌊2 * X ^ (0.01 : ℝ)⌋₊
      have h4 : K1 * Y * E * ∑ m ∈ Icc 2 ⌊2 * X ^ (0.01 : ℝ)⌋₊, w m / m ≤ K1 * Y * E * Sw :=
        mul_le_mul_of_nonneg_left h3 (mul_nonneg (mul_nonneg hK10 hY0) hE0)
      have hid : Kt * Y * E * (Sw + F) = K1 * Y * E * Sw + K2 * Y * (E * F) +
          (Ks * (Y * E) * (Sw + F) + K1 * (C * Sg) * (Y * E) * Sw +
            K1 * (1 + C * Sg) * (Y * E) * F + K2 * (Y * E) * Sw) := by
        rw [hKt]
        ring
      have hpos : 0 ≤ Ks * (Y * E) * (Sw + F) + K1 * (C * Sg) * (Y * E) * Sw +
          K1 * (1 + C * Sg) * (Y * E) * F + K2 * (Y * E) * Sw := by
        have a1 := mul_nonneg (mul_nonneg hKs0.le hYE) (add_nonneg hSw0 hF0)
        have a2 := mul_nonneg (mul_nonneg (mul_nonneg hK10 (mul_nonneg hC0.le hSg0)) hYE) hSw0
        have a3 := mul_nonneg (mul_nonneg (mul_nonneg hK10
          (add_nonneg zero_le_one (mul_nonneg hC0.le hSg0))) hYE) hF0
        have a4 := mul_nonneg (mul_nonneg hK20 hYE) hSw0
        linarith
      linarith
  · have hsmallX : X < (2 : ℝ) ^ (100 : ℕ) := lt_of_not_ge hbig
    have hLL0 : L ≤ L0 := Real.log_le_log hX0 hsmallX.le
    have hterm : ∀ u ∈ I, w u ≤ C * log 2 ^ (-r) := by
      intro u hu
      have hu2 : (2 : ℝ) ≤ u := by linarith [(hI u hu).1]
      have hu1 : 1 < u := by exact_mod_cast (show (1 : ℝ) < u by linarith)
      calc w u ≤ C * log (u : ℝ) ^ (-r) := hw.le hC0 hr0 hu1
        _ ≤ C * log 2 ^ (-r) := mul_le_mul_of_nonneg_left
            (rpow_le_rpow_of_nonpos hlog2 (Real.log_le_log (by norm_num) hu2) (by linarith)) hC0.le
    have htot : ∑ u ∈ I, w u ≤ 2 * Y * (C * log 2 ^ (-r)) := by
      calc ∑ u ∈ I, w u ≤ #I * (C * log 2 ^ (-r)) := by
            have := sum_le_sum hterm
            simpa using this
        _ ≤ 2 * Y * (C * log 2 ^ (-r)) := by gcongr
    have hL0p : 0 < L0 := by linarith
    have hE1 : L0 ^ (-(r + 1)) ≤ E := rpow_le_rpow_of_nonpos hL hLL0 (by linarith)
    have hEF1 : L0 ^ (-(2 * r)) ≤ E * F := by
      rw [hEF]
      exact rpow_le_rpow_of_nonpos hL hLL0 (by linarith)
    have hc1 : L0 ^ (r + 1) * L0 ^ (-(r + 1)) = 1 := by
      rw [← Real.rpow_add hL0p]
      simp
    have hc2 : L0 ^ (2 * r) * L0 ^ (-(2 * r)) = 1 := by
      rw [← Real.rpow_add hL0p]
      simp
    have hA : 0 ≤ 2 * C * log 2 ^ (-r) := by positivity
    have hpos1 : 0 ≤ L0 ^ (r + 1) := by positivity
    have hpos2 : 0 ≤ L0 ^ (2 * r) := by positivity
    have key1 : 2 * Y * (C * log 2 ^ (-r)) ≤ Ks * (Y * E) := by
      have h : 2 * C * log 2 ^ (-r) ≤ Ks * E := by
        calc 2 * C * log 2 ^ (-r) = 2 * C * log 2 ^ (-r) * (L0 ^ (r + 1) * L0 ^ (-(r + 1))) := by
              rw [hc1, mul_one]
          _ ≤ 2 * C * log 2 ^ (-r) * (L0 ^ (r + 1) * E) := by gcongr
          _ ≤ 2 * C * log 2 ^ (-r) * ((L0 ^ (r + 1) + L0 ^ (2 * r)) * E) := by
              gcongr
              linarith
          _ = Ks * E := by rw [hKs]; ring
      calc 2 * Y * (C * log 2 ^ (-r)) = Y * (2 * C * log 2 ^ (-r)) := by ring
        _ ≤ Y * (Ks * E) := mul_le_mul_of_nonneg_left h hY0
        _ = Ks * (Y * E) := by ring
    have key2 : 2 * Y * (C * log 2 ^ (-r)) ≤ Ks * (Y * (E * F)) := by
      have h : 2 * C * log 2 ^ (-r) ≤ Ks * (E * F) := by
        calc 2 * C * log 2 ^ (-r) = 2 * C * log 2 ^ (-r) * (L0 ^ (2 * r) * L0 ^ (-(2 * r))) := by
              rw [hc2, mul_one]
          _ ≤ 2 * C * log 2 ^ (-r) * (L0 ^ (2 * r) * (E * F)) := by gcongr
          _ ≤ 2 * C * log 2 ^ (-r) * ((L0 ^ (r + 1) + L0 ^ (2 * r)) * (E * F)) := by
              gcongr
              linarith
          _ = Ks * (E * F) := by rw [hKs]; ring
      calc 2 * Y * (C * log 2 ^ (-r)) = Y * (2 * C * log 2 ^ (-r)) := by ring
        _ ≤ Y * (Ks * (E * F)) := mul_le_mul_of_nonneg_left h hY0
        _ = Ks * (Y * (E * F)) := by ring
    constructor
    · have hid : Kt * Y * E = Ks * (Y * E) + (K1 * (1 + C * Sg) + K2) * (Y * E) := by
        rw [hKt]
        ring
      have := mul_nonneg hKA hYE
      linarith
    · have hid : Kt * Y * E * (Sw + F) = Ks * (Y * (E * F)) +
          (Ks * (Y * E) * Sw + (K1 * (1 + C * Sg) + K2) * (Y * E) * (Sw + F)) := by
        rw [hKt]
        ring
      have a1 := mul_nonneg (mul_nonneg hKs0.le hYE) hSw0
      have a2 := mul_nonneg (mul_nonneg hKA hYE) (add_nonneg hSw0 hF0)
      linarith

end Selberg.FixedPoint
