module

public import B0035.Dyadic
public import B0035.RigidStochastic
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Order.Star.Real

@[expose] public section

open Finset

namespace B0035
open Statements

theorem sixtyfour_mul_le_two_pow (m : ℕ) (hm : 32 ≤ m) : 64 * m ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih => rw [pow_succ]; omega

theorem error_term_le (x N L W n : ℝ) (hx : 128 ≤ x) (hN : x - 3 ≤ 4 * N) (hN0 : 0 < N)
    (hL : 1 ≤ L) (hW : 0 ≤ W) (hn : 0 < n) (hNLW : N * L * W < 4 * n) (hLsq : n < L ^ 2)
    (h8 : 8 * x * L ≤ n) (h28 : 28 * x ≤ N * L) :
    (x + 1) * (W * (12 * L + 19 + 3 * W) + 24 * L + 8) ≤ 256 * n := by
  have hx3 : 0 < x - 3 := by linarith
  have hx0 : 0 < x := by linarith
  have hL0 : 0 < L := by linarith
  have hLW : 0 ≤ L * W := mul_nonneg hL0.le hW
  have t1 : L * W * (x - 3) ≤ 16 * n := by nlinarith [mul_le_mul_of_nonneg_left hN hLW]
  have t2 : 7 * W * x ≤ n := by nlinarith [mul_le_mul_of_nonneg_right h28 hW]
  have hNW : 0 ≤ N * W := mul_nonneg hN0.le hW
  have hNLW0 : 0 ≤ N * L * W := by positivity
  have q2 : (N * W) ^ 2 * L ^ 2 < 16 * n ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr hNLW) (show 0 < 4 * n + N * L * W by linarith)]
  have q3 : (N * W) ^ 2 ≤ 16 * n := by
    by_contra hc
    push Not at hc
    have : 16 * n * L ^ 2 < (N * W) ^ 2 * L ^ 2 :=
      mul_lt_mul_of_pos_right hc (by positivity)
    nlinarith
  have t3 : W ^ 2 * (x - 3) ^ 2 ≤ 256 * n := by
    have q1 : W * (x - 3) ≤ 4 * (N * W) := by nlinarith
    have q1' : 0 ≤ W * (x - 3) := mul_nonneg hW hx3.le
    nlinarith [mul_nonneg (sub_nonneg.mpr q1) (add_nonneg q1' (by positivity : 0 ≤ 4 * (N * W)))]
  have t4 : 19 * W * x ≤ 3 * n := by nlinarith
  have t5 : 24 * L * x ≤ 3 * n := by nlinarith
  have t6 : 8 * x ≤ n := by nlinarith
  have hpoly : (x + 1) * (192 * x * (x - 3) + 768 * x + 7 * (x - 3) ^ 2)
      ≤ 256 * x * (x - 3) ^ 2 := by
    nlinarith [mul_nonneg (sq_nonneg x) (show (0 : ℝ) ≤ 57 * x - 1885 by linarith), sq_nonneg x]
  have hE : x * (x - 3) ^ 2 * (W * (12 * L + 19 + 3 * W) + 24 * L + 8)
      ≤ n * (192 * x * (x - 3) + 768 * x + 7 * (x - 3) ^ 2) := by
    nlinarith [mul_le_mul_of_nonneg_left t1 (by positivity : 0 ≤ 12 * x * (x - 3)),
      mul_le_mul_of_nonneg_left t4 (sq_nonneg (x - 3)),
      mul_le_mul_of_nonneg_left t3 (by positivity : 0 ≤ 3 * x),
      mul_le_mul_of_nonneg_left t5 (sq_nonneg (x - 3)),
      mul_le_mul_of_nonneg_left t6 (sq_nonneg (x - 3))]
  have hpos : 0 < x * (x - 3) ^ 2 := by positivity
  have hfin : (x + 1) * (W * (12 * L + 19 + 3 * W) + 24 * L + 8) * (x * (x - 3) ^ 2)
      ≤ 256 * n * (x * (x - 3) ^ 2) := by
    nlinarith [mul_le_mul_of_nonneg_left hE (by linarith : (0 : ℝ) ≤ x + 1),
      mul_le_mul_of_nonneg_left hpoly hn.le]
  exact le_of_mul_le_mul_right hfin hpos

variable {n a : ℕ} [NeZero n] {Q : Matrix (ZMod n) (ZMod n) ℝ}

theorem dyadic_sum (hQ : Q ∈ doublyStochastic ℝ (ZMod n)) (A : ℤ) (k1 k2 : ℕ)
    (h2392 : 2392 ≤ (2 : ℤ) ^ k1) (hA : (2 : ℤ) ^ (k2 + 1) ≤ A)
    (hR : ∀ i w, 2 * ((min (circDist n w i) A : ℤ) : ℝ) ≤ localCost n a Q i w + 2392) :
    ∑ k ∈ Icc k1 k2, (2 : ℝ) ^ k * wl n (2 ^ k) Q ≤ 2 * cost n a Q := by
  have hpt : ∀ (k : ℕ) (i w : ZMod n), (2 : ℝ) ^ k * ql n (2 ^ k) Q i w
      = Q i w * (((if circDist n w i ≤ (2 : ℤ) ^ k then 0 else (2 : ℤ) ^ k : ℤ)) : ℝ) := by
    intro k i w
    have hc : |arc n i w| ≤ ((2 ^ k : ℕ) : ℤ) ↔ circDist n w i ≤ (2 : ℤ) ^ k := by
      rw [circDist_eq_abs_arc]; norm_cast
    unfold ql
    by_cases h : circDist n w i ≤ (2 : ℤ) ^ k
    · rw [ite_eq_left (hc.mpr h), ite_eq_left h]; simp
    · rw [ite_eq_right (fun h' => h (hc.mp h')), ite_eq_right h]; push_cast; ring
  have hinner : ∀ i w : ZMod n, ∑ k ∈ Icc k1 k2,
      (((if circDist n w i ≤ (2 : ℤ) ^ k then 0 else (2 : ℤ) ^ k : ℤ)) : ℝ)
        ≤ 2 * localCost n a Q i w := by
    intro i w
    have he0 : 0 ≤ ⌊localCost n a Q i w⌋ := Int.floor_nonneg.mpr (localCost_nonneg hQ i w)
    have hRi : 2 * min (circDist n w i) A ≤ ⌊localCost n a Q i w⌋ + 2392 := by
      have h := hR i w
      have : 2 * min (circDist n w i) A - 2392 ≤ ⌊localCost n a Q i w⌋ := by
        rw [Int.le_floor]; push_cast at h ⊢; linarith
      linarith
    have h := inner_le (circDist n w i) ⌊localCost n a Q i w⌋ A k1 k2 h2392 hA hRi he0
    have hf := Int.floor_le (localCost n a Q i w)
    rw [← Int.cast_sum]
    calc (((∑ k ∈ Icc k1 k2, (if circDist n w i ≤ (2 : ℤ) ^ k then 0 else (2 : ℤ) ^ k)) : ℤ) : ℝ)
        ≤ ((2 * ⌊localCost n a Q i w⌋ : ℤ) : ℝ) := Int.cast_le.mpr h
      _ = 2 * (⌊localCost n a Q i w⌋ : ℝ) := by rw [Int.cast_mul, Int.cast_ofNat]
      _ ≤ 2 * localCost n a Q i w := by linarith
  calc ∑ k ∈ Icc k1 k2, (2 : ℝ) ^ k * wl n (2 ^ k) Q
      = ∑ k ∈ Icc k1 k2, ∑ i, ∑ w,
          Q i w * (((if circDist n w i ≤ (2 : ℤ) ^ k then 0 else (2 : ℤ) ^ k : ℤ)) : ℝ) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        unfold wl
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun w _ => hpt k i w
    _ = ∑ i, ∑ w, Q i w * ∑ k ∈ Icc k1 k2,
          (((if circDist n w i ≤ (2 : ℤ) ^ k then 0 else (2 : ℤ) ^ k : ℤ)) : ℝ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.mul_sum]
    _ ≤ ∑ i, ∑ w, Q i w * (2 * localCost n a Q i w) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun w _ =>
          mul_le_mul_of_nonneg_left (hinner i w) (nonneg_of_mem_doublyStochastic hQ)
    _ = 2 * cost n a Q := by
        rw [cost_eq_sum_localCost, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun w _ => by ring

theorem cost_nonneg (hQ : Q ∈ doublyStochastic ℝ (ZMod n)) : 0 ≤ cost n a Q := by
  unfold cost
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun u _ =>
    Finset.sum_nonneg fun v _ => mul_nonneg (mul_nonneg (nonneg_of_mem_doublyStochastic hQ)
      (nonneg_of_mem_doublyStochastic hQ)) (abs_nonneg _)

theorem cost_ge_of_reidx_bound (P : Params n a) (hQ : Q ∈ doublyStochastic ℝ (ZMod n)) (M : ℝ)
    (hM : M ≤ 2 * n)
    (hmain : ∀ δ : ZMod n, 2 * δ = 0 → ∀ (r : Bool) (L : ℕ), 1 ≤ L → 2 * L + 1 ≤ a →
      M - wl n L (reidx n a Q δ r) * (12 * L + 19 + 3 * wl n L (reidx n a Q δ r)) - 24 * L - 8
        ≤ cost n a (reidx n a Q δ r)) :
    M - 256 * n / Real.logb 2 n ≤ cost n a Q := by
  have hn4 := P.four_le
  have han := P.two_a
  have h3a := P.three_a
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn4
  have hlog : 0 < Real.logb 2 n := Real.logb_pos (by norm_num) (by linarith)
  have hcost0 := cost_nonneg (a := a) hQ
  by_cases hbig : 2 * (n : ℝ) ≤ cost n a Q
  · have : 0 ≤ 256 * (n : ℝ) / Real.logb 2 n := by positivity
    linarith
  push Not at hbig
  by_cases hsmall : Real.logb 2 n ≤ 128
  · have : 2 * (n : ℝ) ≤ 256 * n / Real.logb 2 n := by
      rw [le_div_iff₀ hlog]; nlinarith
    linarith
  push Not at hsmall
  obtain ⟨lam, hlam⟩ : ∃ lam, lam = Nat.log 2 n := ⟨_, rfl⟩
  have hpow_le : 2 ^ lam ≤ n := by rw [hlam]; exact Nat.pow_log_le_self 2 (by omega)
  have hlt_pow : n < 2 ^ (lam + 1) := by
    rw [hlam]; exact Nat.lt_pow_succ_log_self (by norm_num) n
  have hlogup : Real.logb 2 n < (lam : ℝ) + 1 := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by linarith),
      show (lam : ℝ) + 1 = ((lam + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    exact_mod_cast hlt_pow
  have hlam128 : 128 ≤ lam := by
    have h1 : (128 : ℝ) < (lam : ℝ) + 1 := lt_trans hsmall hlogup
    have h2 : 128 < lam + 1 := by exact_mod_cast h1
    omega
  have hn16 : 2 ^ 16 ≤ n := by
    have : 2 ^ 16 ≤ 2 ^ lam := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  obtain ⟨δ, hδ, r, hR⟩ := rigidity P hn16 hQ hbig
  set Q' := reidx n a Q δ r with hQ'def
  have hQ' : Q' ∈ doublyStochastic ℝ (ZMod n) := reidx_mem hQ hδ r
  have hcost : cost n a Q' = cost n a Q := cost_reidx P hδ r
  set k1 := (lam + 2) / 2 with hk1
  set k2 := 3 * lam / 4 with hk2
  have hk12 : k1 ≤ k2 := by omega
  have hmq : 32 ≤ lam - k2 := by omega
  have hsplit : 2 ^ lam = 2 ^ k2 * 2 ^ (lam - k2) := by rw [← pow_add]; congr 1; omega
  have hpow64 := sixtyfour_mul_le_two_pow (lam - k2) hmq
  have h16 : 16 * 2 ^ k2 ≤ n := by
    have : 16 ≤ 2 ^ (lam - k2) := by omega
    calc 16 * 2 ^ k2 ≤ 2 ^ (lam - k2) * 2 ^ k2 := Nat.mul_le_mul_right _ this
      _ = 2 ^ lam := by rw [hsplit, mul_comm]
      _ ≤ n := hpow_le
  have h8lam : 8 * lam * 2 ^ k2 ≤ n := by
    have : 8 * lam ≤ 2 ^ (lam - k2) := by omega
    calc 8 * lam * 2 ^ k2 ≤ 2 ^ (lam - k2) * 2 ^ k2 := Nat.mul_le_mul_right _ this
      _ = 2 ^ lam := by rw [hsplit, mul_comm]
      _ ≤ n := hpow_le
  have hk1_64 := sixtyfour_mul_le_two_pow k1 (by omega)
  have h28k1 : 28 * lam ≤ 2 ^ k1 := by omega
  have h2392 : 2392 ≤ (2 : ℤ) ^ k1 := by
    have : 2392 ≤ 2 ^ k1 := by omega
    exact_mod_cast this
  have hA : (2 : ℤ) ^ (k2 + 1) ≤ (a : ℤ) - 2 * (n / 12 : ℕ) := by
    have : 6 * 2 ^ (k2 + 1) ≤ n := by rw [pow_succ]; omega
    have h' : 2 ^ (k2 + 1) + 2 * (n / 12) ≤ a := by omega
    have h3 : ((2 ^ (k2 + 1) : ℕ) : ℤ) = (2 : ℤ) ^ (k2 + 1) := by norm_num
    omega
  have hsum := dyadic_sum hQ' ((a : ℤ) - 2 * (n / 12 : ℕ)) k1 k2 h2392 hA hR
  rw [hcost] at hsum
  set N := (Icc k1 k2).card with hNdef
  have hNcard : N = k2 + 1 - k1 := by rw [hNdef, Nat.card_Icc]
  have hN0 : 0 < N := by omega
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN0
  have hlt : ∑ k ∈ Icc k1 k2, (2 : ℝ) ^ k * wl n (2 ^ k) Q'
      < ∑ k ∈ Icc k1 k2, 4 * (n : ℝ) / N := by
    rw [Finset.sum_const, ← hNdef, nsmul_eq_mul, mul_div_cancel₀ _ hNR.ne']
    linarith
  obtain ⟨k, hk, hkW⟩ := Finset.exists_lt_of_sum_lt hlt
  rw [Finset.mem_Icc] at hk
  have hLk : 2 ^ k1 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk.1
  have hLk2 : 2 ^ k ≤ 2 ^ k2 := Nat.pow_le_pow_right (by norm_num) hk.2
  have hL1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hLa : 2 * 2 ^ k + 1 ≤ a := by omega
  have hmaink := hmain δ hδ r (2 ^ k) hL1 hLa
  rw [← hQ'def, hcost] at hmaink
  set W := wl n (2 ^ k) Q' with hWdef
  have hW0 : 0 ≤ W := wl_nonneg hQ'
  have hcastL : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k := by push_cast; rfl
  rw [hcastL] at hmaink
  have hNLW : (N : ℝ) * (2 : ℝ) ^ k * W < 4 * n := by
    rw [lt_div_iff₀ hNR] at hkW; linarith
  have hLsq : (n : ℝ) < ((2 : ℝ) ^ k) ^ 2 := by
    have : n < (2 ^ k) ^ 2 := by
      have h2k : 2 ^ (lam + 1) ≤ (2 ^ k) ^ 2 := by
        rw [← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    exact_mod_cast this
  have h8R : 8 * (lam : ℝ) * (2 : ℝ) ^ k ≤ n := by
    have : 8 * lam * 2 ^ k ≤ n := le_trans (Nat.mul_le_mul_left _ hLk2) h8lam
    exact_mod_cast this
  have h28R : 28 * (lam : ℝ) ≤ N * (2 : ℝ) ^ k := by
    have : 28 * lam ≤ N * 2 ^ k := by
      calc 28 * lam ≤ 2 ^ k1 := h28k1
        _ ≤ 2 ^ k := hLk
        _ ≤ N * 2 ^ k := Nat.le_mul_of_pos_left _ hN0
    exact_mod_cast this
  have hNlam : (lam : ℝ) - 3 ≤ 4 * N := by
    have : lam ≤ 4 * N + 3 := by omega
    have h' : (lam : ℝ) ≤ 4 * N + 3 := by exact_mod_cast this
    linarith
  have hL1R : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have hfin := error_term_le (lam : ℝ) N ((2 : ℝ) ^ k) W n (by exact_mod_cast hlam128)
    hNlam hNR hL1R hW0 (by positivity) hNLW hLsq h8R h28R
  have hE : W * (12 * (2 : ℝ) ^ k + 19 + 3 * W) + 24 * (2 : ℝ) ^ k + 8
      ≤ 256 * n / Real.logb 2 n := by
    rw [le_div_iff₀ hlog]
    have hE0 : 0 ≤ W * (12 * (2 : ℝ) ^ k + 19 + 3 * W) + 24 * (2 : ℝ) ^ k + 8 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hlogup.le hE0]
  linarith

theorem eta_sq_le_one (b : ℕ) (hb : 1 ≤ b) : eta b ^ 2 ≤ 1 := by
  unfold eta
  split_ifs
  · have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
    rw [div_pow, one_pow, div_le_one (by positivity)]
    nlinarith
  · norm_num

omit [NeZero n] in
theorem main_le_two_n (P : Params n a) (b : ℕ) (hb : 1 ≤ b) :
    (n : ℝ) + a + (n - a) * eta b ^ 2 ≤ 2 * n := by
  have ha : (a : ℝ) ≤ n := by exact_mod_cast P.a_le
  have he := eta_sq_le_one b hb
  have he0 := sq_nonneg (eta b)
  nlinarith

theorem cost_lower (P : Params n a) (b : ℕ) (hb : 1 ≤ b) (hQ : Q ∈ doublyStochastic ℝ (ZMod n))
    (hI : IsBInt n b Q) :
    (n : ℝ) + a + (n - a) * eta b ^ 2 - 256 * n / Real.logb 2 n ≤ cost n a Q :=
  cost_ge_of_reidx_bound P hQ _ (main_le_two_n P b hb) fun δ hδ r _ hL1 hL =>
    main_inequality P (reidx_mem hQ hδ r) b hb (isBInt_reidx hI δ r) hL1 hL

theorem cost_lower_infty (P : Params n a) (hQ : Q ∈ doublyStochastic ℝ (ZMod n)) :
    (n : ℝ) + a - 256 * n / Real.logb 2 n ≤ cost n a Q :=
  cost_ge_of_reidx_bound P hQ _ (by have : (a : ℝ) ≤ n := (by exact_mod_cast P.a_le); linarith)
    fun δ hδ r _ hL1 hL => main_inequality_infty P (reidx_mem hQ hδ r) hL1 hL

end B0035
