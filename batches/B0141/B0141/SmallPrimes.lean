module

public import B0141.SievingLimits
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0141
open Finset Filter
open scoped Classical Topology
noncomputable section

theorem lowerQuotient_eq_zero (P0 : ℕ) : ∀ᶠ N : ℕ in atTop, ∀ p < P0, lowerQuotient N p = 0 := by
  filter_upwards [eventually_sifting_bounds,
    eventually_log_pow_le_rpow (2 * (P0 : ℝ) * ((P0 : ℝ) ^ P0) ^ 2 + 2) 30 one_pos] with N hb hpow
    p hp
  obtain ⟨h3, hL, -, -, -, -, -⟩ := hb
  rcases Nat.eq_zero_or_pos p with rfl | p1
  · simp [lowerQuotient, localDensity]
  have P1 : 1 ≤ P0 := by omega
  have L : 0 < Real.log N := by linarith
  have l30 : 0 < Real.log N ^ 30 := by positivity
  have pr : (1:ℝ) ≤ p := by exact_mod_cast p1
  have pP : (p : ℝ) ≤ P0 := by exact_mod_cast hp.le
  have c0 : (0:ℝ) ≤ (P0 : ℝ) ^ P0 := by positivity
  rw [Real.rpow_one] at hpow
  have big : ((P0 : ℝ) ^ P0) ^ 2 < N / (p * Real.log N ^ 30) := by
    rw [lt_div_iff₀ (by positivity)]
    have : (p : ℝ) * Real.log N ^ 30 * ((P0 : ℝ) ^ P0) ^ 2 ≤
        P0 * Real.log N ^ 30 * ((P0 : ℝ) ^ P0) ^ 2 := by gcongr
    nlinarith [sq_nonneg ((P0 : ℝ) ^ P0)]
  have level : (P0 : ℝ) ^ P0 < sieveLevel N p := by
    rw [sieveLevel, Real.lt_sqrt c0]
    exact big
  set S := sieveSet localDensity p
  have hS : ∀ q ∈ S, q.Prime := fun q hq => (mem_sieveSet.mp hq).2.1
  have prodle : ∏ q ∈ S, (q : ℝ) ≤ (P0 : ℝ) ^ P0 := by
    have card : S.card ≤ P0 := by
      have : S ⊆ range p := fun q hq => mem_range.mpr (mem_sieveSet.mp hq).1
      exact (card_le_card this).trans (by simp; omega)
    have n1 : ∏ q ∈ S, q ≤ P0 ^ S.card :=
      prod_le_pow_card S (fun q => q) P0 fun q hq => by
        have := (mem_sieveSet.mp hq).1
        omega
    have n2 : P0 ^ S.card ≤ P0 ^ P0 := Nat.pow_le_pow_right P1 card
    have : ((∏ q ∈ S, q : ℕ) : ℝ) ≤ ((P0 ^ P0 : ℕ) : ℝ) := by exact_mod_cast n1.trans n2
    push_cast at this
    exact this
  have one := selbergMass_eq_one (P := S) (g := localDensity) (ξ := sieveLevel N p)
    (sieveSet_prop (fun _ h => localDensity_lt_one h) p) (fun q hq => (hS q hq).one_lt.le)
    (prodle.trans_lt level)
  simp [lowerQuotient, S] at one ⊢
  rw [one]
  norm_num

theorem cube_exp_le {s : ℝ} (hs0 : 0 < s) (hs : s ≤ 1 / 20) :
    s⁻¹ ^ 3 * Real.exp (-(5 / 2) / s) ≤ s * (9.8304 * Real.exp (-25)) := by
  set y := s⁻¹ with hy
  have y20 : 20 ≤ y := by
    rw [hy, le_inv_comm₀ (by norm_num) hs0]
    linarith
  have f := Real.pow_div_factorial_le_exp (x := 5 / 4 * y) (by positivity) 4
  have fac : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [fac] at f
  have y4 : y ^ 4 ≤ 9.8304 * Real.exp (5 / 4 * y) := by
    have : (5 / 4 * y) ^ 4 / 24 = y ^ 4 * (625 / 6144) := by ring
    rw [this] at f
    nlinarith
  have e1 : Real.exp (-(5 / 2) / s) = Real.exp (-(5 / 4 * y)) * Real.exp (-(5 / 4 * y)) := by
    rw [← Real.exp_add]
    congr 1
    rw [hy]
    field_simp
    ring
  have e2 : Real.exp (5 / 4 * y) * Real.exp (-(5 / 4 * y)) = 1 := by
    rw [← Real.exp_add]
    simp
  have e3 : Real.exp (-(5 / 4 * y)) ≤ Real.exp (-25) := Real.exp_le_exp.mpr (by linarith)
  have sy : s * y = 1 := by rw [hy]; field_simp
  have key : y ^ 4 * Real.exp (-(5 / 2) / s) ≤ 9.8304 * Real.exp (-25) := by
    rw [e1]
    have p1 := Real.exp_pos (-(5 / 4 * y))
    calc y ^ 4 * (Real.exp (-(5 / 4 * y)) * Real.exp (-(5 / 4 * y)))
        ≤ 9.8304 * Real.exp (5 / 4 * y) * (Real.exp (-(5 / 4 * y)) * Real.exp (-(5 / 4 * y))) := by
          gcongr
      _ = 9.8304 * Real.exp (-(5 / 4 * y)) := by
          rw [show 9.8304 * Real.exp (5 / 4 * y) * (Real.exp (-(5 / 4 * y)) *
            Real.exp (-(5 / 4 * y))) = 9.8304 * (Real.exp (5 / 4 * y) * Real.exp (-(5 / 4 * y))) *
            Real.exp (-(5 / 4 * y)) by ring, e2]
          ring
      _ ≤ 9.8304 * Real.exp (-25) := by gcongr
  have e4 : y ^ 3 = s * y ^ 4 := by
    calc y ^ 3 = (s * y) * y ^ 3 := by rw [sy, one_mul]
      _ = s * y ^ 4 := by ring
  rw [e4, mul_assoc]
  exact mul_le_mul_of_nonneg_left key hs0.le

theorem exp_bound_middle : 120 * (9.8304 * Real.exp (-25)) * Real.exp (2.01 * Real.exp 1) ≤
    12 / 10 ^ 6 := by
  have e1 := Real.exp_one_lt_d9
  have e2 := Real.exp_one_gt_d9
  have step : Real.exp (-25) * Real.exp (2.01 * Real.exp 1) ≤ Real.exp (-19) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have big : 10 ^ 8 ≤ Real.exp 19 := by
    have h : Real.exp 19 = Real.exp 1 ^ 19 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h]
    calc (10:ℝ) ^ 8 ≤ 2.7182818283 ^ 19 := by norm_num
      _ ≤ Real.exp 1 ^ 19 := pow_le_pow_left₀ (by norm_num) e2.le 19
  have inv : Real.exp (-19) ≤ 1 / 10 ^ 8 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) big
  nlinarith [Real.exp_pos (-25), Real.exp_pos (2.01 * Real.exp 1)]

theorem sum_lowerQuotient_middle : ∃ P0 : ℕ, 3 ≤ P0 ∧ ∀ᶠ N : ℕ in atTop,
    ∑ p ∈ (Ico P0 ⌈siftingLimit N ^ ((1:ℝ) / 20)⌉₊).filter Nat.Prime, lowerQuotient N p ≤
      1 / 10 ^ 4 * sieveProduct (sieveSet localDensity (siftingBound N)) localDensity := by
  obtain ⟨W1, hW1⟩ := eventually_atTop.mp massDeficit_le_exp
  obtain ⟨P1, hP1⟩ := eventually_atTop.mp intervalProduct_ge
  refine ⟨max (max ⌈W1⌉₊ P1) 3, le_max_right _ _, ?_⟩
  set P0 := max (max ⌈W1⌉₊ P1) 3 with hP0
  filter_upwards [eventually_sifting_bounds, eventually_mul_log_pow_lt,
    eventually_log_log_le (by norm_num : (3:ℝ) / 4 < 1),
    tendsto_siftingBound.eventually (sum_localDensity_mul_log_le (by norm_num : (0:ℝ) < 1 / 100))]
    with N hb hsmall hll hsum
  obtain ⟨h3, hL, hz, hzn, -, hn1, hn2⟩ := hb
  set n := siftingBound N
  set z := siftingLimit N
  set Vn := sieveProduct (sieveSet localDensity n) localDensity
  have N0 : 0 < N := by omega
  have L0 : 0 < Real.log N := by linarith
  have ln0 : 0 < Real.log n := by linarith
  have Vn0 : 0 < Vn := sieveProduct_pos fun q hq => (mem_sieveSet.mp hq).2.1
  have term : ∀ p ∈ (Ico P0 ⌈z ^ ((1:ℝ) / 20)⌉₊).filter Nat.Prime, lowerQuotient N p ≤
      12 / 10 ^ 6 * Vn * (localDensity p * Real.log p / Real.log n) := by
    intro p hp
    obtain ⟨hpI, pr⟩ := mem_filter.mp hp
    obtain ⟨hpl, hpu⟩ := mem_Ico.mp hpI
    have p3 : 3 ≤ p := le_trans (le_max_right _ _) hpl
    have pW : W1 ≤ (p : ℝ) := (Nat.le_ceil W1).trans (by
      exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hpl)
    have pP1 : P1 ≤ p := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hpl
    have pr' : (3:ℝ) ≤ p := by exact_mod_cast p3
    have lp1 : 1 < Real.log p := by
      have := Real.add_one_le_exp (1:ℝ)
      have e := Real.exp_one_lt_d9
      rw [Real.lt_log_iff_exp_lt (by linarith)]
      have : Real.exp 1 < 3 := by linarith
      linarith
    have pz20 : (p : ℝ) < z ^ ((1:ℝ) / 20) := Nat.lt_ceil.mp hpu
    have z20 : z ^ ((1:ℝ) / 20) ≤ z :=
      calc z ^ ((1:ℝ) / 20) ≤ z ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith)
            (by norm_num)
        _ = z := Real.rpow_one z
    have pz : (p : ℝ) < z := pz20.trans_le z20
    have pn : p ≤ n := by
      have : (p : ℝ) ≤ n := pz.le.trans hzn
      exact_mod_cast this
    have lpz : Real.log p ≤ Real.log N / 220 := by
      have := Real.log_le_log (by linarith) pz20.le
      rw [Real.log_rpow (by linarith), log_siftingLimit N0] at this
      linarith
    have small := hsmall p pz
    have lxi := log_sieveLevel (by omega) h3 small
    have xi1 := one_lt_sieveLevel (by omega) (by omega) small
    set ξ := sieveLevel N p
    set u := Real.log ξ / Real.log p
    have lxi4 : Real.log N / 4 ≤ Real.log ξ := by rw [lxi]; linarith
    set s := Real.log p / Real.log n with hs
    have s0 : 0 < s := div_pos (by linarith) ln0
    have s20 : s ≤ 1 / 20 := by
      rw [hs, div_le_iff₀ ln0]
      linarith
    have us : 5 / 2 / s ≤ u := by
      have : 5 / 2 / s = 5 / 2 * Real.log n / Real.log p := by
        rw [hs]
        field_simp
      rw [this, div_le_div_iff_of_pos_right (by linarith)]
      linarith
    have Q := selbergMass_eq_one_sub (w := p) (ξ := ξ) (by linarith) (by linarith)
    rw [Nat.ceil_natCast] at Q
    set m := massDeficit p u
    have hm := hW1 p pW u
    have m0 : 0 ≤ m := massDeficit_nonneg _ _
    have mexp : m ≤ Real.exp (-(5 / 2) / s + 2.01 * Real.exp 1) :=
      hm.trans (Real.exp_le_exp.mpr (by rw [neg_div]; linarith))
    have mhalf : m ≤ 1 / 2 := by
      refine mexp.trans ?_
      have e1 := Real.exp_one_lt_d9
      have : -(5 / 2) / s + 2.01 * Real.exp 1 ≤ -1 := by
        have : 50 ≤ 5 / 2 / s := by
          rw [le_div_iff₀ s0]
          linarith
        rw [neg_div]
        linarith
      calc Real.exp (-(5 / 2) / s + 2.01 * Real.exp 1) ≤ Real.exp (-1) := Real.exp_le_exp.mpr this
        _ ≤ 1 / 2 := by
          rw [Real.exp_neg, inv_eq_one_div]
          exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.exp_one_gt_d9])
    have ratio : 1 / selbergMass (sieveSet localDensity p) localDensity ξ - 1 ≤ 2 * m := by
      rw [Q, div_sub_one (by linarith), div_le_iff₀ (by linarith)]
      nlinarith
    have ratio0 : 0 ≤ 1 / selbergMass (sieveSet localDensity p) localDensity ξ - 1 := by
      rw [Q, div_sub_one (by linarith)]
      exact div_nonneg (by linarith) (by linarith)
    have ip := hP1 p pP1 n pn
    have Vsplit := sieveProduct_eq_mul (g := localDensity) localDensity_nonneg pn
    have Vp0 : 0 < sieveProduct (sieveSet localDensity p) localDensity :=
      sieveProduct_pos fun q hq => (mem_sieveSet.mp hq).2.1
    have Vp : sieveProduct (sieveSet localDensity p) localDensity ≤ 60 * s⁻¹ ^ 3 * Vn := by
      have hsr : s⁻¹ ^ 3 = (Real.log n / Real.log p) ^ 3 := by rw [hs, inv_div]
      rw [hsr]
      have lp0 : 0 < Real.log p := by linarith
      have e : (Real.log n / Real.log p) ^ 3 * (Real.log p / Real.log n) ^ 3 = 1 := by
        field_simp
      have Vn_eq : Vn = sieveProduct (sieveSet localDensity p) localDensity *
          intervalProduct localDensity p n := Vsplit
      rw [Vn_eq]
      have h1 :
          sieveProduct (sieveSet localDensity p) localDensity * (Real.log p / Real.log n) ^ 3 ≤
          sieveProduct (sieveSet localDensity p) localDensity *
            (60 * intervalProduct localDensity p n) :=
        mul_le_mul_of_nonneg_left ip Vp0.le
      have h2 := mul_le_mul_of_nonneg_left h1
        (pow_nonneg (div_nonneg ln0.le lp0.le) 3 : (0:ℝ) ≤ (Real.log n / Real.log p) ^ 3)
      calc sieveProduct (sieveSet localDensity p) localDensity =
            (Real.log n / Real.log p) ^ 3 * (sieveProduct (sieveSet localDensity p) localDensity *
              (Real.log p / Real.log n) ^ 3) := by
            rw [mul_comm (sieveProduct _ _), ← mul_assoc, e, one_mul]
        _ ≤ (Real.log n / Real.log p) ^ 3 * (sieveProduct (sieveSet localDensity p) localDensity *
              (60 * intervalProduct localDensity p n)) := h2
        _ = 60 * (Real.log n / Real.log p) ^ 3 *
              (sieveProduct (sieveSet localDensity p) localDensity *
                intervalProduct localDensity p n) := by ring
    have g0 := localDensity_nonneg p
    have ce := cube_exp_le s0 s20
    have eb := exp_bound_middle
    unfold lowerQuotient
    calc localDensity p * sieveProduct (sieveSet localDensity p) localDensity *
          (1 / selbergMass (sieveSet localDensity p) localDensity ξ - 1)
        ≤ localDensity p * (60 * s⁻¹ ^ 3 * Vn) * (2 * m) := by
          gcongr
      _ ≤ localDensity p * (60 * s⁻¹ ^ 3 * Vn) *
            (2 * (Real.exp (-(5 / 2) / s) * Real.exp (2.01 * Real.exp 1))) := by
          rw [← Real.exp_add]
          gcongr
      _ = 120 * localDensity p * Vn * Real.exp (2.01 * Real.exp 1) *
            (s⁻¹ ^ 3 * Real.exp (-(5 / 2) / s)) := by ring
      _ ≤ 120 * localDensity p * Vn * Real.exp (2.01 * Real.exp 1) *
            (s * (9.8304 * Real.exp (-25))) := by gcongr
      _ = (120 * (9.8304 * Real.exp (-25)) * Real.exp (2.01 * Real.exp 1)) * Vn *
            (localDensity p * s) := by ring
      _ ≤ 12 / 10 ^ 6 * Vn * (localDensity p * s) := by
          gcongr
      _ = 12 / 10 ^ 6 * Vn * (localDensity p * Real.log p / Real.log n) := by
          rw [hs, mul_div_assoc]
  refine (sum_le_sum term).trans ?_
  rw [← mul_sum, ← sum_div]
  have sub : (Ico P0 ⌈z ^ ((1:ℝ) / 20)⌉₊).filter Nat.Prime ⊆ Nat.primesLE n := by
    intro p hp
    obtain ⟨hpI, pr⟩ := mem_filter.mp hp
    have hpu := (mem_Ico.mp hpI).2
    have pz20 : (p : ℝ) < z ^ ((1:ℝ) / 20) := Nat.lt_ceil.mp hpu
    have z20 : z ^ ((1:ℝ) / 20) ≤ z :=
      calc z ^ ((1:ℝ) / 20) ≤ z ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith)
            (by norm_num)
        _ = z := Real.rpow_one z
    have : (p : ℝ) ≤ n := (pz20.trans_le z20).le.trans hzn
    exact Nat.mem_primesLE.mpr ⟨by exact_mod_cast this, pr⟩
  have S : ∑ p ∈ (Ico P0 ⌈z ^ ((1:ℝ) / 20)⌉₊).filter Nat.Prime, localDensity p * Real.log p ≤
      (2 + 1 / 100) * Real.log n :=
    le_trans (sum_le_sum_of_subset_of_nonneg sub fun p _ _ =>
      mul_nonneg (localDensity_nonneg p) (Real.log_natCast_nonneg p)) hsum
  have : (∑ p ∈ (Ico P0 ⌈z ^ ((1:ℝ) / 20)⌉₊).filter Nat.Prime, localDensity p * Real.log p) /
      Real.log n ≤ 2 + 1 / 100 := by
    rw [div_le_iff₀ ln0]
    exact S
  have Vn0' := Vn0.le
  nlinarith

end
end B0141
