module

public import SelbergOrthogonality.Interpolation.ManyErrorMain
public import SelbergOrthogonality.ShortPrimes.Pointwise
public import SelbergOrthogonality.ShortPrimes.Tiling

@[expose] public section

noncomputable section

open Finset Real Filter Chebyshev
open scoped Classical

namespace Selberg.Interpolation

open Selberg.ShortPrimes

theorem theta_diff_eq {s t : ℝ} (hst : s ≤ t) :
    θ t - θ s = ∑ p ∈ (Ioc ⌊s⌋₊ ⌊t⌋₊).filter Nat.Prime, Real.log p := by
  rw [theta_eq_sum_primesLE, theta_eq_sum_primesLE, sum_primesLE_split (Nat.floor_le_floor hst)]
  ring

theorem theta_diff_le_primeCount {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t - 1) :
    θ (t - 1) - θ s ≤ primeCount s t * Real.log t := by
  have ht : 1 ≤ t := by linarith
  rw [theta_diff_eq hst]
  set D := (Ioc ⌊s⌋₊ ⌊t - 1⌋₊).filter Nat.Prime
  have hmem : ∀ p ∈ D, s < p ∧ (p : ℝ) ≤ t - 1 ∧ p.Prime := by
    intro p hp
    simp only [D, mem_filter, mem_Ioc] at hp
    exact ⟨(Nat.floor_lt hs).mp hp.1.1, (Nat.le_floor_iff (by linarith)).mp hp.1.2, hp.2⟩
  have hsub : D ⊆ (Ico ⌈s⌉₊ ⌈t⌉₊).filter Nat.Prime := by
    intro p hp
    obtain ⟨h1, h2, h3⟩ := hmem p hp
    simp only [mem_filter, mem_Ico]
    exact ⟨⟨Nat.ceil_le.mpr h1.le, Nat.lt_ceil.mpr (by linarith)⟩, h3⟩
  calc ∑ p ∈ D, Real.log p ≤ ∑ p ∈ D, Real.log t := by
        refine sum_le_sum fun p hp => ?_
        obtain ⟨h1, h2, h3⟩ := hmem p hp
        exact Real.log_le_log (by exact_mod_cast h3.pos) (by linarith)
    _ = D.card * Real.log t := by rw [sum_const, nsmul_eq_mul]
    _ ≤ primeCount s t * Real.log t := by
        gcongr
        · exact Real.log_nonneg ht
        · unfold primeCount; exact card_le_card hsub

theorem theta_err_le {B x Y : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ t : ℝ, 0 ≤ t → |θ t - t| ≤ B * (√t * Real.log (t + 2) ^ 2 + 1)) (hx : 0 ≤ x)
    (hxY : x ≤ Y) : |θ x - x| ≤ B * (√Y * Real.log (Y + 2) ^ 2 + 1) := by
  refine (hB x hx).trans (mul_le_mul_of_nonneg_left ?_ hB0)
  have h1 : √x ≤ √Y := Real.sqrt_le_sqrt hxY
  have h2 : Real.log (x + 2) ≤ Real.log (Y + 2) := Real.log_le_log (by linarith) (by linarith)
  have h3 : 0 ≤ Real.log (x + 2) := Real.log_nonneg (by linarith)
  have h4 := pow_le_pow_left₀ h3 h2 2
  have := mul_le_mul h1 h4 (by positivity) (Real.sqrt_nonneg _)
  linarith

theorem small_err_eventually (B : ℝ) (hB : 0 ≤ B) :
    ∀ᶠ P : ℝ in atTop, 3 ≤ P ∧
      1 + 2 * B * (√(2 * P) * Real.log (2 * P + 2) ^ 2 + 1) ≤ 13 / 150 * P ^ (51 / 100 : ℝ) := by
  have ev1 := (isLittleO_log_rpow_atTop (r := 1 / 400) (by norm_num)).bound
    (show (0 : ℝ) < 1 / 100 by norm_num)
  have ev2 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 200)).eventually_ge_atTop
    (150 / 13 * (1 + 4 * B))
  filter_upwards [ev1, ev2, eventually_ge_atTop (3 : ℝ)] with P e1 e2 e3
  refine ⟨e3, ?_⟩
  have hP0 : 0 < P := by linarith
  have hlogP : 0 < Real.log P := Real.log_pos (by linarith)
  have hp400 : 0 < P ^ (1 / 400 : ℝ) := rpow_pos_of_pos hP0 _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hlogP, abs_of_pos hp400] at e1
  have hl2 : Real.log (2 * P + 2) ≤ 2 * Real.log P := by
    rw [← Real.log_rpow hP0]
    exact Real.log_le_log (by linarith) (by norm_num; nlinarith)
  have hl0 : 0 ≤ Real.log (2 * P + 2) := Real.log_nonneg (by linarith)
  have hl3 : Real.log (2 * P + 2) ^ 2 ≤ P ^ (1 / 200 : ℝ) / 2500 := by
    have h1 : Real.log (2 * P + 2) ≤ 1 / 50 * P ^ (1 / 400 : ℝ) := by linarith
    have h2 := pow_le_pow_left₀ hl0 h1 2
    have h3 : (P ^ (1 / 400 : ℝ)) ^ 2 = P ^ (1 / 200 : ℝ) := by
      rw [← rpow_natCast, ← rpow_mul hP0.le]; norm_num
    rw [mul_pow, h3] at h2
    linarith
  have hs2 : √(2 * P) ≤ 2 * P ^ (1 / 2 : ℝ) := by
    rw [← sqrt_eq_rpow]; exact sqrt_two_mul_le hP0.le
  have hprod : √(2 * P) * Real.log (2 * P + 2) ^ 2 ≤ P ^ (101 / 200 : ℝ) / 1000 := by
    have := mul_le_mul hs2 hl3 (by positivity) (by positivity)
    have e : 2 * P ^ (1 / 2 : ℝ) * (P ^ (1 / 200 : ℝ) / 2500) = P ^ (101 / 200 : ℝ) / 1250 := by
      rw [show (101 / 200 : ℝ) = 1 / 2 + 1 / 200 by norm_num, rpow_add hP0]; ring
    rw [e] at this
    have : 0 ≤ P ^ (101 / 200 : ℝ) := by positivity
    linarith
  have hp1 : 1 ≤ P ^ (101 / 200 : ℝ) := one_le_rpow (by linarith) (by norm_num)
  have hsplit : P ^ (51 / 100 : ℝ) = P ^ (101 / 200 : ℝ) * P ^ (1 / 200 : ℝ) := by
    rw [← rpow_add hP0]; norm_num
  rw [hsplit]
  have h4 : 13 / 150 * (P ^ (101 / 200 : ℝ) * (150 / 13 * (1 + 4 * B))) ≤
      13 / 150 * (P ^ (101 / 200 : ℝ) * P ^ (1 / 200 : ℝ)) := by gcongr
  have h5 : 13 / 150 * (P ^ (101 / 200 : ℝ) * (150 / 13 * (1 + 4 * B))) =
      (1 + 4 * B) * P ^ (101 / 200 : ℝ) := by ring
  nlinarith

theorem level0_admissible
    (hP : ∃ A : ℝ, ∀ y : ℝ, 0 ≤ y → |errPsi y| ≤ A * (√y * Real.log (y + 2) ^ 2 + 1)) :
    ∃ P₁ : ℝ, 3 ≤ P₁ ∧ ∀ P : ℝ, P₁ ≤ P → ∀ j < mainLevels.count P 0, mainLevels.Admissible P 0 j := by
  obtain ⟨B, hB0, hB⟩ := theta_bound_of hP
  obtain ⟨P₁, hP₁⟩ := eventually_atTop.mp (small_err_eventually B hB0)
  refine ⟨max P₁ 3, le_max_right _ _, fun P hP j hj r hr => ?_⟩
  obtain ⟨hP3, hsmall⟩ := hP₁ P ((le_max_left _ _).trans hP)
  have hP0 : 0 < P := by linarith
  have hP1 : 1 ≤ P := by linarith
  set H := mainLevels.len P 0 with hHd
  set X := mainLevels.left P 0 j with hXd
  have hH : P ^ (51 / 100 : ℝ) ≤ H := by
    have := len_ge_rpow hP1 0
    have hu : (1 : ℝ) - mainLevels.u 0 = 51 / 100 := by
      show (1 : ℝ) - (49 / 100 + 3 / 100 * ((0 : ℕ) : ℝ)) = 51 / 100
      norm_num
    rwa [hu] at this
  have hXP : P ≤ X := mainLevels.left_ge hP0 0 j
  have hXH : X + H ≤ 2 * P := mainLevels.right_le hP0 hj
  have hk : ((mainLevels.k : ℕ) : ℝ) = 2 := rfl
  have hr' : (r : ℝ) ≤ 1 := by
    have : r ≤ 1 := by have : mainLevels.k = 2 := rfl; omega
    exact_mod_cast this
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  set s := mainLevels.third P 0 j r with hsd
  have hs : s = X + r * H / 2 + H / 6 := by
    rw [hsd]; unfold Levels.third; rw [hk]; ring
  have hlen : H / (3 * ((mainLevels.k : ℕ) : ℝ)) = H / 6 := by rw [hk]; ring
  have hH0 : 0 < H := lt_of_lt_of_le (rpow_pos_of_pos hP0 _) hH
  have hH6 : 1 ≤ H / 6 := by
    have : 0 ≤ 2 * B * (√(2 * P) * Real.log (2 * P + 2) ^ 2 + 1) := by positivity
    have : 1 ≤ 13 / 150 * H := by nlinarith
    linarith
  set t := s + H / 6 with htd
  have hs0 : 0 ≤ s := by rw [hs]; nlinarith
  have hst : s ≤ t - 1 := by rw [htd]; linarith
  have ht2P : t ≤ 2 * P := by rw [htd, hs]; nlinarith
  have hθ := theta_diff_le_primeCount hs0 hst
  have e1 := theta_err_le hB0 hB hs0 (show s ≤ 2 * P by linarith)
  have e2 := theta_err_le hB0 hB (show (0 : ℝ) ≤ t - 1 by linarith) (show t - 1 ≤ 2 * P by linarith)
  have hlow : 2 / 25 * H ≤ θ (t - 1) - θ s := by
    have a1 := (abs_le.mp e1).2
    have a2 := (abs_le.mp e2).1
    have : t - 1 - s = H / 6 - 1 := by rw [htd]; ring
    have : 13 / 150 * P ^ (51 / 100 : ℝ) ≤ 13 / 150 * H := by linarith
    linarith
  have hsP : P ≤ s := by rw [hs]; nlinarith
  have hlogt : 0 < Real.log t := Real.log_pos (by linarith)
  have hlogP : 0 < Real.log P := Real.log_pos (by linarith)
  have hlog2 : Real.log t ≤ 2 * Real.log P := by
    rw [← Real.log_rpow hP0]
    exact Real.log_le_log (by linarith) (by norm_num; nlinarith)
  rw [hlen]
  show 1 / 25 * H / Real.log P ≤ primeCount s (s + H / 6)
  rw [div_le_iff₀ hlogP]
  have hc : (0 : ℝ) ≤ primeCount s (s + H / 6) := Nat.cast_nonneg _
  have := mul_le_mul_of_nonneg_left hlog2 hc
  nlinarith

theorem theta_diff_ub {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    θ b - θ a ≤ (b - a + 1) * Real.log b := by
  rw [theta_diff_eq hab]
  have hb : 1 ≤ b := ha.trans hab
  calc ∑ p ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, Real.log p
      ≤ ∑ p ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, Real.log b := by
        refine sum_le_sum fun p hp => ?_
        simp only [mem_filter, mem_Ioc] at hp
        exact Real.log_le_log (by exact_mod_cast hp.2.pos)
          ((Nat.le_floor_iff (by linarith)).mp hp.1.2)
    _ = ((Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime).card * Real.log b := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (b - a + 1) * Real.log b := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg hb)
        refine (Nat.cast_le.mpr (card_filter_le _ _)).trans ?_
        rw [Nat.card_Ioc]
        have h1 : (⌊b⌋₊ : ℝ) ≤ b := Nat.floor_le (by linarith)
        have h2 : a < ⌊a⌋₊ + 1 := Nat.lt_floor_add_one a
        have h3 : ⌊a⌋₊ ≤ ⌊b⌋₊ := Nat.floor_le_floor hab
        rw [Nat.cast_sub h3]
        linarith

theorem root_diff {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) {n : ℕ} (hn : 2 ≤ n) :
    b ^ ((1 : ℝ) / n) - a ^ ((1 : ℝ) / n) ≤ (b - a) / (2 * √a) := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set α := b ^ ((1 : ℝ) / n) with hα
  set β := a ^ ((1 : ℝ) / n) with hβ
  have hβ1 : 1 ≤ β := one_le_rpow ha (by positivity)
  have hαβ : β ≤ α := rpow_le_rpow ha0.le hab (by positivity)
  have hαn : α ^ n = b := by
    rw [hα, ← rpow_natCast, ← rpow_mul hb0.le, one_div, inv_mul_cancel₀ hn0.ne', rpow_one]
  have hβn : β ^ n = a := by
    rw [hβ, ← rpow_natCast, ← rpow_mul ha0.le, one_div, inv_mul_cancel₀ hn0.ne', rpow_one]
  have hgeom := geom_sum₂_mul α β n
  have hsum : (n : ℝ) * β ^ (n - 1) ≤ ∑ i ∈ range n, α ^ i * β ^ (n - 1 - i) := by
    have : ∀ i ∈ range n, β ^ (n - 1) ≤ α ^ i * β ^ (n - 1 - i) := by
      intro i hi
      have hi' : i ≤ n - 1 := by have := mem_range.mp hi; omega
      calc β ^ (n - 1) = β ^ i * β ^ (n - 1 - i) := by rw [← pow_add]; congr 1; omega
        _ ≤ α ^ i * β ^ (n - 1 - i) := by
            gcongr
    calc (n : ℝ) * β ^ (n - 1) = ∑ i ∈ range n, β ^ (n - 1) := by rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ _ := sum_le_sum this
  have hsq : √a ≤ β ^ (n - 1) := by
    rw [hβ, ← rpow_natCast, ← rpow_mul ha0.le, sqrt_eq_rpow]
    apply rpow_le_rpow_of_exponent_le ha
    have : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    rw [this, one_div_mul_eq_div, le_div_iff₀ hn0]
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hsa : 0 < √a := Real.sqrt_pos.mpr ha0
  rw [le_div_iff₀ (by positivity)]
  have hd : 0 ≤ α - β := by linarith
  have h2n : (2 : ℝ) ≤ n := by exact_mod_cast hn
  calc (α - β) * (2 * √a) ≤ (α - β) * ((n : ℝ) * β ^ (n - 1)) := by
        apply mul_le_mul_of_nonneg_left _ hd
        nlinarith
    _ ≤ (α - β) * ∑ i ∈ range n, α ^ i * β ^ (n - 1 - i) := mul_le_mul_of_nonneg_left hsum hd
    _ = b - a := by rw [mul_comm, hgeom, hαn, hβn]

theorem pp_diff {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    (ψ b - θ b) - (ψ a - θ a) ≤ 2 * Real.log b * ((b - a) / (2 * √a) + 1) * Real.log b := by
  set N := ⌊Real.log b / Real.log 2⌋₊ with hN
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hNa : ⌊Real.log a / Real.log 2⌋₊ ≤ N :=
    Nat.floor_le_floor (div_le_div_of_nonneg_right (Real.log_le_log (by linarith) hab) hl2.le)
  rw [psi_eq_theta_add_sum_theta' (by linarith) le_rfl, psi_eq_theta_add_sum_theta' ha hNa]
  have hb : 2 ≤ b := ha.trans hab
  have hlb : 0 ≤ Real.log b := Real.log_nonneg (by linarith)
  have hterm : ∀ n ∈ Icc 2 N, θ (b ^ ((1 : ℝ) / n)) - θ (a ^ ((1 : ℝ) / n)) ≤
      ((b - a) / (2 * √a) + 1) * Real.log b := by
    intro n hn
    have hn2 : 2 ≤ n := (mem_Icc.mp hn).1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have ha1 : 1 ≤ a ^ ((1 : ℝ) / n) := one_le_rpow (by linarith) (by positivity)
    have hab' : a ^ ((1 : ℝ) / n) ≤ b ^ ((1 : ℝ) / n) := rpow_le_rpow (by linarith) hab (by positivity)
    refine (theta_diff_ub ha1 hab').trans ?_
    have hr := root_diff (by linarith) hab hn2
    have hlog : Real.log (b ^ ((1 : ℝ) / n)) ≤ Real.log b := by
      rw [Real.log_rpow (by linarith)]
      have : (1 : ℝ) / n ≤ 1 := by rw [div_le_one hn0]; exact_mod_cast (by omega : 1 ≤ n)
      nlinarith
    have hl0 : 0 ≤ Real.log (b ^ ((1 : ℝ) / n)) := Real.log_nonneg (one_le_rpow (by linarith) (by positivity))
    calc (b ^ ((1 : ℝ) / n) - a ^ ((1 : ℝ) / n) + 1) * Real.log (b ^ ((1 : ℝ) / n))
        ≤ ((b - a) / (2 * √a) + 1) * Real.log (b ^ ((1 : ℝ) / n)) := by gcongr
      _ ≤ ((b - a) / (2 * √a) + 1) * Real.log b := by
          gcongr
  have hcard : ((Icc 2 N).card : ℝ) ≤ 2 * Real.log b := by
    rw [Nat.card_Icc]
    have h1 : ((N + 1 - 2 : ℕ) : ℝ) ≤ N := by
      have : N + 1 - 2 ≤ N := by omega
      exact_mod_cast this
    have h2 : (N : ℝ) ≤ Real.log b / Real.log 2 := Nat.floor_le (div_nonneg hlb hl2.le)
    have h3 : Real.log b / Real.log 2 ≤ 2 * Real.log b := by
      rw [div_le_iff₀ hl2]
      have : (1 / 2 : ℝ) ≤ Real.log 2 := by
        have := Real.log_two_gt_d9; linarith
      nlinarith
    linarith
  have hsum := sum_le_sum hterm
  rw [sum_const, nsmul_eq_mul] at hsum
  have hnn : 0 ≤ ((b - a) / (2 * √a) + 1) * Real.log b := by
    have : 0 ≤ (b - a) / (2 * √a) := div_nonneg (by linarith) (by positivity)
    positivity
  have := mul_le_mul_of_nonneg_right hcard hnn
  have e : ∑ n ∈ Icc 2 N, θ (b ^ ((1 : ℝ) / n)) - ∑ n ∈ Icc 2 N, θ (a ^ ((1 : ℝ) / n)) =
      ∑ n ∈ Icc 2 N, (θ (b ^ ((1 : ℝ) / n)) - θ (a ^ ((1 : ℝ) / n))) := by rw [sum_sub_distrib]
  have e2 : θ b + ∑ n ∈ Icc 2 N, θ (b ^ ((1 : ℝ) / n)) - θ b -
      (θ a + ∑ n ∈ Icc 2 N, θ (a ^ ((1 : ℝ) / n)) - θ a) =
      ∑ n ∈ Icc 2 N, (θ (b ^ ((1 : ℝ) / n)) - θ (a ^ ((1 : ℝ) / n))) := by rw [← e]; ring
  rw [e2]
  nlinarith

theorem bad_delta {P H s : ℝ} (hP : 3 ≤ P) (hlog : Real.log (2 * P) ≤ P ^ (15 / 100 : ℝ) / 15)
    (h90 : 90 ≤ P ^ (3 / 10 : ℝ)) (hH : P ^ (3 / 10 : ℝ) ≤ H) (hs : P ≤ s) (hsH : s + H / 6 ≤ 2 * P)
    (hbad : (primeCount s (s + H / 6) : ℝ) < 1 / 25 * H / Real.log P) :
    Delta (Set.Ioc s (s + H / 6 - 1)) ≤ -(H / 20) := by
  have hP0 : 0 < P := by linarith
  have hH90 : 90 ≤ H := h90.trans hH
  have hs2 : 2 ≤ s := by linarith
  have hst : s ≤ s + H / 6 - 1 := by linarith
  rw [delta_Ioc (by linarith) hst]
  have hθ := theta_diff_le_primeCount (s := s) (t := s + H / 6) (by linarith) (by linarith)
  have hpp := pp_diff hs2 hst
  have hlogP : 0 < Real.log P := Real.log_pos (by linarith)
  have hlogt : 0 ≤ Real.log (s + H / 6) := Real.log_nonneg (by linarith)
  have hlt2 : Real.log (s + H / 6) ≤ 2 * Real.log P := by
    rw [← Real.log_rpow hP0]
    exact Real.log_le_log (by linarith) (by norm_num; nlinarith)
  have hθ2 : θ (s + H / 6 - 1) - θ s ≤ 2 / 25 * H := by
    refine hθ.trans ?_
    have h1 : (primeCount s (s + H / 6) : ℝ) * Real.log (s + H / 6) ≤
        1 / 25 * H / Real.log P * Real.log (s + H / 6) :=
      mul_le_mul_of_nonneg_right hbad.le hlogt
    have h2 : 1 / 25 * H / Real.log P * Real.log (s + H / 6) ≤ 1 / 25 * H / Real.log P * (2 * Real.log P) :=
      mul_le_mul_of_nonneg_left hlt2 (by positivity)
    have h3 : 1 / 25 * H / Real.log P * (2 * Real.log P) = 2 / 25 * H := by field_simp
    linarith
  have hlb : Real.log (s + H / 6 - 1) ≤ Real.log (2 * P) := Real.log_le_log (by linarith) (by linarith)
  have hlb0 : 0 ≤ Real.log (s + H / 6 - 1) := Real.log_nonneg (by linarith)
  have hl2 : Real.log (2 * P) ^ 2 ≤ P ^ (3 / 10 : ℝ) / 225 := by
    have h0 : 0 ≤ Real.log (2 * P) := Real.log_nonneg (by linarith)
    have := pow_le_pow_left₀ h0 hlog 2
    have e : (P ^ (15 / 100 : ℝ) / 15) ^ 2 = P ^ (3 / 10 : ℝ) / 225 := by
      rw [div_pow, ← rpow_natCast, ← rpow_mul hP0.le]; norm_num
    linarith
  have hsq : P ^ (3 / 10 : ℝ) ≤ 2 * √s := by
    have h1 : P ^ (3 / 10 : ℝ) ≤ P ^ (1 / 2 : ℝ) := rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have h2 : P ^ (1 / 2 : ℝ) ≤ √s := by rw [← sqrt_eq_rpow]; exact Real.sqrt_le_sqrt hs
    have : 0 ≤ √s := Real.sqrt_nonneg _
    linarith
  have hsq0 : 0 < √s := Real.sqrt_pos.mpr (by linarith)
  have hfrac : (s + H / 6 - 1 - s) / (2 * √s) ≤ H / (6 * P ^ (3 / 10 : ℝ)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : s + H / 6 - 1 - s ≤ H / 6 := by linarith
    nlinarith
  have hpp2 : (ψ (s + H / 6 - 1) - θ (s + H / 6 - 1)) - (ψ s - θ s) ≤ H / 600 + H / 100 := by
    refine hpp.trans ?_
    set l := Real.log (s + H / 6 - 1)
    have hll : l ^ 2 ≤ P ^ (3 / 10 : ℝ) / 225 := by
      have := pow_le_pow_left₀ hlb0 hlb 2
      linarith
    have hpos : 0 < P ^ (3 / 10 : ℝ) := rpow_pos_of_pos hP0 _
    have e1 : 2 * l * ((s + H / 6 - 1 - s) / (2 * √s) + 1) * l =
        2 * l ^ 2 * ((s + H / 6 - 1 - s) / (2 * √s)) + 2 * l ^ 2 := by ring
    rw [e1]
    have t1 : 2 * l ^ 2 * ((s + H / 6 - 1 - s) / (2 * √s)) ≤ H / 600 := by
      have hf0 : 0 ≤ (s + H / 6 - 1 - s) / (2 * √s) := div_nonneg (by linarith) (by positivity)
      calc 2 * l ^ 2 * ((s + H / 6 - 1 - s) / (2 * √s))
          ≤ 2 * (P ^ (3 / 10 : ℝ) / 225) * (H / (6 * P ^ (3 / 10 : ℝ))) := by gcongr
        _ = H / 675 := by field_simp; ring
        _ ≤ H / 600 := by linarith
    have t2 : 2 * l ^ 2 ≤ H / 100 := by
      have : 2 * (P ^ (3 / 10 : ℝ) / 225) ≤ H / 100 := by linarith
      linarith
    linarith
  linarith

theorem bad_eventually :
    ∀ᶠ P : ℝ in atTop, 3 ≤ P ∧ Real.log (2 * P) ≤ P ^ (15 / 100 : ℝ) / 15 ∧
      90 ≤ P ^ (3 / 10 : ℝ) ∧ Real.log P ^ 4 ≤ P ^ (1 / 100 : ℝ) := by
  have ev1 := (isLittleO_log_rpow_atTop (r := 15 / 100) (by norm_num)).bound
    (show (0 : ℝ) < 1 / 30 by norm_num)
  have ev2 := (isLittleO_log_rpow_atTop (r := 1 / 400) (by norm_num)).bound
    (show (0 : ℝ) < 1 by norm_num)
  have ev3 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 10)).eventually_ge_atTop 90
  filter_upwards [ev1, ev2, ev3, eventually_ge_atTop (3 : ℝ)] with P e1 e2 e3 e4
  have hP0 : 0 < P := by linarith
  have hlogP : 0 < Real.log P := Real.log_pos (by linarith)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hlogP, abs_of_pos (rpow_pos_of_pos hP0 _)] at e1 e2
  refine ⟨e4, ?_, e3, ?_⟩
  · have : Real.log (2 * P) ≤ 2 * Real.log P := by
      rw [← Real.log_rpow hP0]
      exact Real.log_le_log (by linarith) (by norm_num; nlinarith)
    linarith
  · have h1 := pow_le_pow_left₀ hlogP.le e2 4
    have e : (1 * P ^ (1 / 400 : ℝ)) ^ 4 = P ^ (1 / 100 : ℝ) := by
      rw [one_mul, ← rpow_natCast, ← rpow_mul hP0.le]; norm_num
    linarith

def badSet (P : ℝ) (i j : ℕ) : Set ℝ :=
  if (primeCount (mainLevels.third P i j 0) (mainLevels.third P i j 0 + mainLevels.len P i / 6) : ℝ) <
      1 / 25 * mainLevels.len P i / Real.log P then
    Set.Ioc (mainLevels.third P i j 0) (mainLevels.third P i j 0 + mainLevels.len P i / 6 - 1)
  else if (primeCount (mainLevels.third P i j 1) (mainLevels.third P i j 1 + mainLevels.len P i / 6) : ℝ) <
      1 / 25 * mainLevels.len P i / Real.log P then
    Set.Ioc (mainLevels.third P i j 1) (mainLevels.third P i j 1 + mainLevels.len P i / 6 - 1)
  else ∅

theorem third_eq (P : ℝ) (i j r : ℕ) : mainLevels.third P i j r =
    P + j * mainLevels.len P i + r * mainLevels.len P i / 2 + mainLevels.len P i / 6 := by
  unfold Levels.third Levels.left
  rw [show ((mainLevels.k : ℕ) : ℝ) = 2 from rfl]
  ring

theorem not_adm {P : ℝ} {i j : ℕ} (h : ¬ mainLevels.Admissible P i j) :
    (primeCount (mainLevels.third P i j 0) (mainLevels.third P i j 0 + mainLevels.len P i / 6) : ℝ) <
      1 / 25 * mainLevels.len P i / Real.log P ∨
    (primeCount (mainLevels.third P i j 1) (mainLevels.third P i j 1 + mainLevels.len P i / 6) : ℝ) <
      1 / 25 * mainLevels.len P i / Real.log P := by
  have h6 : mainLevels.len P i / (3 * ((mainLevels.k : ℕ) : ℝ)) = mainLevels.len P i / 6 := by
    rw [show ((mainLevels.k : ℕ) : ℝ) = 2 from rfl]; ring
  by_contra hc
  push Not at hc
  apply h
  intro r hr
  have hr2 : r < 2 := hr
  show 1 / 25 * mainLevels.len P i / Real.log P ≤ _
  rw [h6]
  interval_cases r
  · exact hc.1
  · exact hc.2

theorem ioc_sub {P : ℝ} (hP : 0 < P) (i j r : ℕ) (hr : r ≤ 1) :
    Set.Ioc (mainLevels.third P i j r) (mainLevels.third P i j r + mainLevels.len P i / 6 - 1) ⊆
      Set.Icc (P + j * mainLevels.len P i) (P + (j + 1) * mainLevels.len P i) := by
  have hH0 := mainLevels.len_pos hP i
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hr1 : (r : ℝ) ≤ 1 := by exact_mod_cast hr
  intro x hx
  rw [third_eq] at hx
  obtain ⟨h1, h2⟩ := hx
  constructor <;> nlinarith

theorem badSet_sub {P : ℝ} (hP : 0 < P) (i j : ℕ) :
    (badSet P i j).OrdConnected ∧
      badSet P i j ⊆ Set.Icc (P + j * mainLevels.len P i) (P + (j + 1) * mainLevels.len P i) := by
  unfold badSet
  split_ifs
  · exact ⟨Set.ordConnected_Ioc, ioc_sub hP i j 0 (Nat.zero_le 1)⟩
  · exact ⟨Set.ordConnected_Ioc, ioc_sub hP i j 1 le_rfl⟩
  · exact ⟨Set.ordConnected_empty, Set.empty_subset _⟩

theorem bad_sq {P : ℝ} (hP : 3 ≤ P) (hlog : Real.log (2 * P) ≤ P ^ (15 / 100 : ℝ) / 15)
    (h90 : 90 ≤ P ^ (3 / 10 : ℝ)) {i j : ℕ} (hi : i ≤ 7) (hj : j < mainLevels.count P i)
    (hna : ¬ mainLevels.Admissible P i j) :
    (mainLevels.len P i / 20) ^ 2 ≤ Delta (badSet P i j) ^ 2 := by
  have hP0 : 0 < P := by linarith
  have hP1 : 1 ≤ P := by linarith
  have hH : P ^ (3 / 10 : ℝ) ≤ mainLevels.len P i := by
    refine le_trans ?_ (len_ge_rpow hP1 i)
    apply rpow_le_rpow_of_exponent_le hP1
    have := u_le i hi
    linarith
  have hH0 : 0 < mainLevels.len P i := mainLevels.len_pos hP0 i
  have hL : P ≤ mainLevels.left P i j := mainLevels.left_ge hP0 i j
  have hR := mainLevels.right_le hP0 hj
  have hl : mainLevels.left P i j = P + j * mainLevels.len P i := rfl
  have key : ∀ r : ℕ, r ≤ 1 →
      (primeCount (mainLevels.third P i j r) (mainLevels.third P i j r + mainLevels.len P i / 6) : ℝ) <
        1 / 25 * mainLevels.len P i / Real.log P →
      (mainLevels.len P i / 20) ^ 2 ≤ Delta (Set.Ioc (mainLevels.third P i j r)
        (mainLevels.third P i j r + mainLevels.len P i / 6 - 1)) ^ 2 := by
    intro r hr hb
    have ht := third_eq P i j r
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have hr1 : (r : ℝ) ≤ 1 := by exact_mod_cast hr
    have hd := bad_delta hP hlog h90 hH (by rw [ht]; nlinarith) (by rw [ht]; nlinarith) hb
    have h20 : 0 ≤ mainLevels.len P i / 20 := by positivity
    have := mul_nonneg (show 0 ≤ -Delta (Set.Ioc (mainLevels.third P i j r)
        (mainLevels.third P i j r + mainLevels.len P i / 6 - 1)) - mainLevels.len P i / 20 by linarith)
      (show 0 ≤ -Delta (Set.Ioc (mainLevels.third P i j r)
        (mainLevels.third P i j r + mainLevels.len P i / 6 - 1)) + mainLevels.len P i / 20 by linarith)
    nlinarith
  unfold badSet
  split_ifs with h0 h1
  · exact key 0 (Nat.zero_le 1) h0
  · exact key 1 le_rfl h1
  · exact absurd (not_adm hna) (by tauto)

theorem bad_card
    (hP : ∃ A : ℝ, ∀ y : ℝ, 0 ≤ y → |errPsi y| ≤ A * (√y * Real.log (y + 2) ^ 2 + 1))
    (hM : ∀ c₁ c₂ : ℝ, 0 < c₁ → c₁ < c₂ → ∃ C : ℝ, ∀ X h : ℝ, 2 ≤ X → 1 ≤ h → h ≤ X →
      ∫ x in c₁ * X..c₂ * X, Delta (Set.Ioc x (x + h)) ^ 2 ≤ C * X * h * Real.log X ^ 2) :
    ∃ Ct : ℝ, 0 ≤ Ct ∧ ∃ P₀ : ℝ, 3 ≤ P₀ ∧ ∀ P : ℝ, P₀ ≤ P → ∀ i ≤ 7,
      (((range (mainLevels.count P i)).filter (fun j => ¬ mainLevels.Admissible P i j)).card : ℝ) *
        (mainLevels.len P i / 20) ^ 2 ≤ Ct * P * Real.log P ^ 4 := by
  obtain ⟨C, hC⟩ := tiling_of_meanSquare hP hM (c₁ := 1) (c₂ := 2) one_pos one_lt_two
  obtain ⟨P₀, hP₀⟩ := eventually_atTop.mp bad_eventually
  refine ⟨max C 0, le_max_right _ _, max P₀ 3, le_max_right _ _, fun P hP i hi => ?_⟩
  obtain ⟨h3, hlog, h90, -⟩ := hP₀ P ((le_max_left _ _).trans hP)
  have hP0 : 0 < P := by linarith
  have hP1 : 1 ≤ P := by linarith
  have hH : P ^ (3 / 10 : ℝ) ≤ mainLevels.len P i := by
    refine le_trans ?_ (len_ge_rpow hP1 i)
    apply rpow_le_rpow_of_exponent_le hP1
    have := u_le i hi
    linarith
  have hcl := Levels.count_mul_len (D := mainLevels) (P := P) i
  have hT := hC P (mainLevels.len P i) P (mainLevels.count P i) (by linarith) (by linarith)
    (len_le_P hP0 i) (by linarith) (by linarith) (badSet P i) (fun k _ => badSet_sub hP0 i k)
  have hl4 : 0 ≤ Real.log P ^ 4 := by positivity
  calc (((range (mainLevels.count P i)).filter (fun j => ¬ mainLevels.Admissible P i j)).card : ℝ) *
        (mainLevels.len P i / 20) ^ 2
      = ∑ j ∈ (range (mainLevels.count P i)).filter (fun j => ¬ mainLevels.Admissible P i j),
          (mainLevels.len P i / 20) ^ 2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ j ∈ (range (mainLevels.count P i)).filter (fun j => ¬ mainLevels.Admissible P i j),
          Delta (badSet P i j) ^ 2 := by
        refine sum_le_sum fun j hj => ?_
        rw [mem_filter, mem_range] at hj
        exact bad_sq h3 hlog h90 hi hj.1 hj.2
    _ ≤ ∑ j ∈ range (mainLevels.count P i), Delta (badSet P i j) ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
    _ ≤ C * P * Real.log P ^ 4 := hT
    _ ≤ max C 0 * P * Real.log P ^ 4 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hP0.le) hl4

theorem retained_card {P : ℝ} {i : ℕ} (hi : i < 7) :
    ((range (mainLevels.count P i)).filter (fun j => mainLevels.Retained P i j)).card ≤
      ((range (mainLevels.count P (i+1))).filter (fun j => ¬ mainLevels.Admissible P (i+1) j)).card := by
  have hsub : (range (mainLevels.count P i)).filter (fun j => mainLevels.Retained P i j) ⊆
      ((range (mainLevels.count P (i+1))).filter (fun j => ¬ mainLevels.Admissible P (i+1) j)).image
        (fun j' => j' / 2 ^ mainLevels.gap P i) := by
    intro j hj
    rw [mem_filter] at hj
    obtain ⟨-, -, hns⟩ := hj.2
    have h := hns hi
    unfold Levels.Splits at h
    push Not at h
    obtain ⟨j', hj', hdiv, hna⟩ := h
    rw [mem_image]
    exact ⟨j', mem_filter.mpr ⟨mem_range.mpr hj', hna⟩, hdiv⟩
  exact (card_le_card hsub).trans card_image_le

theorem ulevels
    (hP : ∃ A : ℝ, ∀ y : ℝ, 0 ≤ y → |errPsi y| ≤ A * (√y * Real.log (y + 2) ^ 2 + 1))
    (hM : ∀ c₁ c₂ : ℝ, 0 < c₁ → c₁ < c₂ → ∃ C : ℝ, ∀ X h : ℝ, 2 ≤ X → 1 ≤ h → h ≤ X →
      ∫ x in c₁ * X..c₂ * X, Delta (Set.Ioc x (x + h)) ^ 2 ≤ C * X * h * Real.log X ^ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ P₀ : ℝ, 3 ≤ P₀ ∧ ∀ P : ℝ, P₀ ≤ P → ∀ i ≤ 7,
      (((range (mainLevels.count P i)).filter (fun j => mainLevels.Retained P i j)).card : ℝ) *
        mainLevels.len P i ≤ C * P ^ lam i := by
  obtain ⟨Ct, hCt0, P₀, hP₀3, hbad⟩ := bad_card hP hM
  obtain ⟨P₁, hP₁⟩ := eventually_atTop.mp bad_eventually
  refine ⟨max (800 * Ct) 1, by positivity, max P₀ P₁, le_trans hP₀3 (le_max_left _ _),
    fun P hP i hi => ?_⟩
  obtain ⟨h3, -, -, hlog4⟩ := hP₁ P ((le_max_right _ _).trans hP)
  have hP0 : 0 < P := by linarith
  have hP1 : 1 ≤ P := by linarith
  have hlen0 : 0 ≤ mainLevels.len P i := (mainLevels.len_pos hP0 i).le
  have hcard_le : (((range (mainLevels.count P i)).filter (fun j => mainLevels.Retained P i j)).card : ℝ) ≤
      mainLevels.count P i := by
    have := card_le_card (filter_subset (fun j => mainLevels.Retained P i j) (range (mainLevels.count P i)))
    rw [card_range] at this
    exact_mod_cast this
  rcases lt_or_eq_of_le hi with hi7 | rfl
  · have hlam : lam i = mainLevels.u i + 7 / 100 := by simp only [lam, hi7, ↓reduceIte]
    have hu1 : mainLevels.u (i+1) = mainLevels.u i + 3 / 100 := by
      show (49 / 100 : ℝ) + 3 / 100 * ((i + 1 : ℕ) : ℝ) = 49 / 100 + 3 / 100 * (i : ℝ) + 3 / 100
      push_cast; ring
    have hb := hbad P ((le_max_left _ _).trans hP) (i+1) hi7
    have hrc : (((range (mainLevels.count P i)).filter (fun j => mainLevels.Retained P i j)).card : ℝ) ≤
        ((range (mainLevels.count P (i+1))).filter (fun j => ¬ mainLevels.Admissible P (i+1) j)).card := by
      exact_mod_cast retained_card hi7
    set nr := (((range (mainLevels.count P i)).filter (fun j => mainLevels.Retained P i j)).card : ℝ)
    set nb := (((range (mainLevels.count P (i+1))).filter
      (fun j => ¬ mainLevels.Admissible P (i+1) j)).card : ℝ)
    set A := P ^ (1 - mainLevels.u (i+1)) with hA
    have hA0 : 0 < A := rpow_pos_of_pos hP0 _
    have hAH : A ≤ mainLevels.len P (i+1) := len_ge_rpow hP1 (i+1)
    have hl2 := len_le_two hP1 i
    have hnr0 : 0 ≤ nr := Nat.cast_nonneg _
    have hnb0 : 0 ≤ nb := Nat.cast_nonneg _
    have hnbA : nb * A ^ 2 ≤ 400 * Ct * P * Real.log P ^ 4 := by
      have : A ^ 2 ≤ mainLevels.len P (i+1) ^ 2 := pow_le_pow_left₀ hA0.le hAH 2
      have := mul_le_mul_of_nonneg_left this hnb0
      nlinarith
    have e : P * P ^ (1 / 100 : ℝ) * P ^ (1 - mainLevels.u i) =
        P ^ (mainLevels.u i + 7 / 100) * A ^ 2 := by
      have e1 : A ^ 2 = P ^ (2 - 2 * mainLevels.u (i+1)) := by
        rw [hA, ← rpow_natCast, ← rpow_mul hP0.le]
        congr 1
        push_cast
        ring
      have e2 : P * P ^ (1 / 100 : ℝ) * P ^ (1 - mainLevels.u i) =
          P ^ ((1 : ℝ) + 1 / 100 + (1 - mainLevels.u i)) := by
        rw [rpow_add hP0, rpow_add hP0, rpow_one]
      rw [e1, ← rpow_add hP0, e2]
      congr 1
      rw [hu1]
      ring
    have hp1 : 0 ≤ P ^ (1 - mainLevels.u i) := by positivity
    have hp2 : 0 ≤ P ^ (mainLevels.u i + 7 / 100) := by positivity
    have hmain : nr * mainLevels.len P i * A ^ 2 ≤ 800 * Ct * P ^ (mainLevels.u i + 7 / 100) * A ^ 2 := by
      calc nr * mainLevels.len P i * A ^ 2 ≤ nb * (2 * P ^ (1 - mainLevels.u i)) * A ^ 2 := by
            gcongr
        _ = 2 * P ^ (1 - mainLevels.u i) * (nb * A ^ 2) := by ring
        _ ≤ 2 * P ^ (1 - mainLevels.u i) * (400 * Ct * P * Real.log P ^ 4) := by gcongr
        _ ≤ 2 * P ^ (1 - mainLevels.u i) * (400 * Ct * P * P ^ (1 / 100 : ℝ)) := by gcongr
        _ = 800 * Ct * (P * P ^ (1 / 100 : ℝ) * P ^ (1 - mainLevels.u i)) := by ring
        _ = 800 * Ct * P ^ (mainLevels.u i + 7 / 100) * A ^ 2 := by rw [e]; ring
    have h1 := le_of_mul_le_mul_right hmain (by positivity)
    rw [hlam]
    calc nr * mainLevels.len P i ≤ 800 * Ct * P ^ (mainLevels.u i + 7 / 100) := h1
      _ ≤ max (800 * Ct) 1 * P ^ (mainLevels.u i + 7 / 100) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hp2
  · have hlam : lam 7 = 1 := by simp only [lam, lt_irrefl, ↓reduceIte]
    rw [hlam, rpow_one]
    have hcl := Levels.count_mul_len (D := mainLevels) (P := P) 7
    calc _ ≤ (mainLevels.count P 7 : ℝ) * mainLevels.len P 7 :=
          mul_le_mul_of_nonneg_right hcard_le hlen0
      _ = P := hcl
      _ ≤ max (800 * Ct) 1 * P := le_mul_of_one_le_left hP0.le (le_max_right _ _)

theorem ulevels_fin
    (hP : ∃ A : ℝ, ∀ y : ℝ, 0 ≤ y → |errPsi y| ≤ A * (√y * Real.log (y + 2) ^ 2 + 1))
    (hM : ∀ c₁ c₂ : ℝ, 0 < c₁ → c₁ < c₂ → ∃ C : ℝ, ∀ X h : ℝ, 2 ≤ X → 1 ≤ h → h ≤ X →
      ∫ x in c₁ * X..c₂ * X, Delta (Set.Ioc x (x + h)) ^ 2 ≤ C * X * h * Real.log X ^ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → ∀ a i : ℕ,
      ∑ _ij ∈ (((range 8) ×ˢ (range (mainLevels.count (2 ^ a * (L : ℝ)) 7))).filter
          (fun ij => mainLevels.Retained (2 ^ a * (L : ℝ)) ij.1 ij.2)).filter (fun ij => ij.1 = i),
        mainLevels.len (2 ^ a * (L : ℝ)) i ≤ C * (2 ^ a * (L : ℝ)) ^ lam i := by
  obtain ⟨C, hC0, P₀, hP₀3, hC⟩ := ulevels hP hM
  refine ⟨C, hC0, ⌈P₀⌉₊, by exact_mod_cast (le_trans hP₀3 (Nat.le_ceil P₀) : (3 : ℝ) ≤ ⌈P₀⌉₊),
    fun L hL a i => ?_⟩
  set P := 2 ^ a * (L : ℝ) with hPd
  have hLr : P₀ ≤ (L : ℝ) := (Nat.le_ceil P₀).trans (by exact_mod_cast hL)
  have hPL : (L : ℝ) ≤ P := by
    have : (1 : ℝ) ≤ 2 ^ a := one_le_pow₀ (by norm_num)
    have : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    rw [hPd]; nlinarith
  have hPP : P₀ ≤ P := hLr.trans hPL
  have hP1 : 1 ≤ P := by linarith
  rw [sum_const, nsmul_eq_mul]
  by_cases hi : i ≤ 7
  · have hsub : (((range 8) ×ˢ (range (mainLevels.count P 7))).filter
        (fun ij => mainLevels.Retained P ij.1 ij.2)).filter (fun ij => ij.1 = i) ⊆
        ((range (mainLevels.count P i)).filter (fun j => mainLevels.Retained P i j)).image
          (fun j => (i, j)) := by
      intro ij hij
      simp only [mem_filter, mem_product, mem_range] at hij
      obtain ⟨⟨⟨-, -⟩, hR⟩, rfl⟩ := hij
      rw [mem_image]
      exact ⟨ij.2, mem_filter.mpr ⟨mem_range.mpr (reached_lt hR.2.1), hR⟩, rfl⟩
    have hcard := (card_le_card hsub).trans card_image_le
    have hcr : ((((((range 8) ×ˢ (range (mainLevels.count P 7))).filter
        (fun ij => mainLevels.Retained P ij.1 ij.2)).filter (fun ij => ij.1 = i)).card : ℕ) : ℝ) ≤
        (((range (mainLevels.count P i)).filter (fun j => mainLevels.Retained P i j)).card : ℝ) := by
      exact_mod_cast hcard
    exact (mul_le_mul_of_nonneg_right hcr (mainLevels.len_pos (by linarith) i).le).trans
      (hC P hPP i hi)
  · have hemp : (((range 8) ×ˢ (range (mainLevels.count P 7))).filter
        (fun ij => mainLevels.Retained P ij.1 ij.2)).filter (fun ij => ij.1 = i) = ∅ := by
      rw [filter_eq_empty_iff]
      intro ij hij
      simp only [mem_filter, mem_product, mem_range] at hij
      omega
    rw [hemp, card_empty, Nat.cast_zero, zero_mul]
    positivity

end Selberg.Interpolation
