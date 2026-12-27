module

public import B0141.EulerProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0141
open Finset Filter
open scoped Classical
noncomputable section

theorem rootWeight_one_eq {q : ℕ} (hq : q % 2 = 1) : rootWeight 1 q = characterWeight 4 q := by
  have h4 : q % 4 = 1 ∨ q % 4 = 3 := by omega
  unfold rootWeight rootModulus characterWeight realCharacter
  rcases h4 with h | h <;> simp [Nat.ModEq, h]
  norm_num

theorem rootWeight_three_eq {q : ℕ} (hq : q % 3 ≠ 0) : rootWeight 3 q = characterWeight 3 q := by
  have h3 : q % 3 = 1 ∨ q % 3 = 2 := by omega
  unfold rootWeight rootModulus characterWeight realCharacter
  rcases h3 with h | h <;> simp [Nat.ModEq, h]
  norm_num

theorem one_add_localDensity_le {q : ℕ} (hq : q.Prime) :
    1 + localDensity q ≤ (1 + characterWeight 4 q / q) * (1 + characterWeight 3 q / q) := by
  have q0 : (0:ℝ) < q := by exact_mod_cast hq.pos
  have n4 := characterWeight_nonneg 4 q
  have n3 := characterWeight_nonneg 3 q
  by_cases big : 3 < q
  · have odd : q % 2 = 1 := by
      rcases hq.eq_two_or_odd with h | h
      · omega
      · exact h
    have three : q % 3 ≠ 0 := by
      intro h
      have := (Nat.Prime.eq_one_or_self_of_dvd hq 3 (Nat.dvd_of_mod_eq_zero h))
      omega
    rw [localDensity_eq hq big, rootWeight_one_eq odd, rootWeight_three_eq three]
    have : 0 ≤ characterWeight 4 q / q * (characterWeight 3 q / q) := by positivity
    nlinarith
  · have := hq.two_le
    interval_cases q
    · rw [localDensity_two]
      norm_num [characterWeight, realCharacter]
    · rw [localDensity_three]
      norm_num [characterWeight, realCharacter]

theorem exp_bound_quarter : Real.exp (-7 + 2.02 * Real.exp 1) ≤ 1 / 4 := by
  have e1 := Real.exp_one_lt_d9
  have e2 := Real.exp_one_gt_d9
  have step : Real.exp (-7 + 2.02 * Real.exp 1) ≤ Real.exp (-1.5) :=
    Real.exp_le_exp.mpr (by linarith)
  have big : 4 ≤ Real.exp 1.5 := by
    have h : Real.exp 1.5 = Real.exp 1 * Real.exp 0.5 := by rw [← Real.exp_add]; norm_num
    have h2 : 1.5 ≤ Real.exp 0.5 := by linarith [Real.add_one_le_exp (0.5:ℝ)]
    rw [h]
    nlinarith
  have : Real.exp (-1.5) = (Real.exp 1.5)⁻¹ := by rw [← Real.exp_neg]
  rw [this] at step
  refine step.trans ?_
  rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  linarith

theorem exp_nine_le : Real.exp 9 ≤ 10 ^ 4 := by
  have e1 := Real.exp_one_lt_d9
  have h : Real.exp 9 = Real.exp 1 ^ 9 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h]
  calc Real.exp 1 ^ 9 ≤ 2.7182818286 ^ 9 := pow_le_pow_left₀ (Real.exp_pos 1).le e1.le 9
    _ ≤ 10 ^ 4 := by norm_num

theorem prod_one_add_characterWeight_le {m : ℕ} (hm : m = 3 ∨ m = 4) :
    ∀ᶠ n : ℕ in atTop, ∏ q ∈ sieveSet localDensity n, (1 + characterWeight m q / q) ≤
      10 * Real.log n := by
  filter_upwards [sum_log_div_le (by norm_num : (0:ℝ) < 1 / 100),
    eventually_ge_atTop 8] with n hs h8
  set Q := sieveSet localDensity n
  have hQ : ∀ q ∈ Q, q.Prime := fun q hq => (mem_sieveSet.mp hq).2.1
  have nr : (8:ℝ) ≤ n := by exact_mod_cast h8
  have ln2 : 2 ≤ Real.log n := by
    have := Real.add_one_le_exp (2:ℝ)
    have e2 : Real.exp 2 ≤ 8 := by
      have e1 := Real.exp_one_lt_d9
      rw [show (2:ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_pos 1]
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith
  have lpos : 0 < Real.log n := by linarith
  set l := 1 / Real.log n with hl
  have l0 : 0 ≤ l := by positivity
  have M1 : 1 ≤ n ^ 7 := Nat.one_le_pow _ _ (by omega)
  have b := prod_characterWeight_le hm hQ M1 l0
  set P := ∏ q ∈ Q, (1 + characterWeight m q / q)
  have Pnn : 0 ≤ P := prod_nonneg fun q _ => by
    have := characterWeight_nonneg m q
    positivity
  have logM : Real.log ((n ^ 7 : ℕ) : ℝ) = 7 * Real.log n := by
    push_cast
    rw [Real.log_pow]
    norm_num
  have Ml : ((n ^ 7 : ℕ) : ℝ) ^ (-l) = Real.exp (-7) := by
    rw [Real.rpow_def_of_pos (by positivity), logM, hl]
    congr 1
    field_simp
  have term : ∀ q ∈ Q, 1 + characterWeight m q * (q : ℝ) ^ l / q ≤
      (1 + characterWeight m q / q) * Real.exp (2 * (Real.exp 1 * l * Real.log q) / q) := by
    intro q hq
    have q0 : (0:ℝ) < q := by exact_mod_cast (hQ q hq).pos
    have lq := Real.log_natCast_nonneg q
    have small : l * Real.log q ≤ 1 := by
      rw [hl, div_mul_eq_mul_div, one_mul, div_le_one lpos]
      exact Real.log_le_log q0 (by exact_mod_cast (mem_sieveSet.mp hq).1.le)
    have e : (q : ℝ) ^ l = Real.exp (l * Real.log q) := by
      rw [Real.rpow_def_of_pos q0, mul_comm]
    have t0 : 0 ≤ l * Real.log q := mul_nonneg l0 lq
    have d1 : (q : ℝ) ^ l - 1 ≤ Real.exp 1 * l * Real.log q := by
      rw [e]
      calc Real.exp (l * Real.log q) - 1 ≤ l * Real.log q * Real.exp (l * Real.log q) :=
            exp_sub_one_le t0
        _ ≤ l * Real.log q * Real.exp 1 := by gcongr
        _ = Real.exp 1 * l * Real.log q := by ring
    have d0 : 0 ≤ (q : ℝ) ^ l - 1 := by
      have := Real.one_le_rpow (by exact_mod_cast (hQ q hq).one_lt.le : (1:ℝ) ≤ q) l0
      linarith
    have a0 := characterWeight_nonneg m q
    have a2 := characterWeight_le_two m q
    have step1 : 1 + characterWeight m q * (q : ℝ) ^ l / q ≤
        (1 + characterWeight m q / q) * (1 + characterWeight m q * ((q : ℝ) ^ l - 1) / q) := by
      have : 0 ≤ characterWeight m q / q * (characterWeight m q * ((q : ℝ) ^ l - 1) / q) := by
        positivity
      have ex : 1 + characterWeight m q * (q : ℝ) ^ l / q = 1 + characterWeight m q / q +
          characterWeight m q * ((q : ℝ) ^ l - 1) / q := by ring
      rw [ex]
      nlinarith
    refine step1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have num : characterWeight m q * ((q : ℝ) ^ l - 1) ≤ 2 * (Real.exp 1 * l * Real.log q) :=
      calc characterWeight m q * ((q : ℝ) ^ l - 1) ≤ 2 * ((q : ℝ) ^ l - 1) :=
            mul_le_mul_of_nonneg_right a2 d0
        _ ≤ 2 * (Real.exp 1 * l * Real.log q) := by linarith
    calc 1 + characterWeight m q * ((q : ℝ) ^ l - 1) / q
        ≤ characterWeight m q * ((q : ℝ) ^ l - 1) / q + 1 := by linarith
      _ ≤ Real.exp (characterWeight m q * ((q : ℝ) ^ l - 1) / q) := Real.add_one_le_exp _
      _ ≤ Real.exp (2 * (Real.exp 1 * l * Real.log q) / q) :=
          Real.exp_le_exp.mpr (div_le_div_of_nonneg_right num q0.le)
  have prod_l : ∏ q ∈ Q, (1 + characterWeight m q * (q : ℝ) ^ l / q) ≤
      P * Real.exp (2 * Real.exp 1 * l * ∑ q ∈ Q, Real.log q / q) := by
    refine (prod_le_prod₀ (fun q _ => by
      have := characterWeight_nonneg m q
      positivity) term).trans (le_of_eq ?_)
    rw [prod_mul_distrib, ← Real.exp_sum, mul_sum]
    refine congrArg (P * Real.exp ·) (sum_congr rfl fun q _ => ?_)
    ring
  have sumQ : ∑ q ∈ Q, Real.log q / q ≤ (1 + 1 / 100) * Real.log n := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ fun q _ _ => ?_) hs
    · intro q hq
      exact Nat.mem_primesLE.mpr ⟨(mem_sieveSet.mp hq).1.le, hQ q hq⟩
    · exact div_nonneg (Real.log_natCast_nonneg q) (Nat.cast_nonneg q)
  have expo : 2 * Real.exp 1 * l * ∑ q ∈ Q, Real.log q / q ≤ 2.02 * Real.exp 1 := by
    have : l * ∑ q ∈ Q, Real.log q / q ≤ 1.01 := by
      rw [hl, div_mul_eq_mul_div, one_mul, div_le_iff₀ lpos]
      linarith
    nlinarith [Real.exp_pos 1]
  have tail : ((n ^ 7 : ℕ) : ℝ) ^ (-l) * ∏ q ∈ Q, (1 + characterWeight m q * (q : ℝ) ^ l / q) ≤
      P / 4 := by
    rw [Ml]
    calc Real.exp (-7) * ∏ q ∈ Q, (1 + characterWeight m q * (q : ℝ) ^ l / q)
        ≤ Real.exp (-7) * (P * Real.exp (2.02 * Real.exp 1)) := by
          gcongr
          exact prod_l.trans (by gcongr)
      _ = P * Real.exp (-7 + 2.02 * Real.exp 1) := by rw [Real.exp_add]; ring
      _ ≤ P * (1 / 4) := by gcongr; exact exp_bound_quarter
      _ = P / 4 := by ring
  rw [logM] at b
  linarith

theorem sum_localDensity_sq_le_total (n : ℕ) :
    ∑ q ∈ sieveSet localDensity n, localDensity q ^ 2 ≤ 9 / 2 := by
  have sub : sieveSet localDensity n ⊆ {2, 3} ∪ (Ico 5 n).filter Nat.Prime := by
    intro q hq
    obtain ⟨lt, pr, _⟩ := mem_sieveSet.mp hq
    have := pr.two_le
    by_cases h : q < 5
    · have : q ≠ 4 := fun h4 => by rw [h4] at pr; exact absurd pr (by decide)
      simp only [mem_union, mem_insert, mem_singleton]
      left
      omega
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, lt⟩, pr⟩)
  have disj : Disjoint ({2, 3} : Finset ℕ) ((Ico 5 n).filter Nat.Prime) := by
    rw [disjoint_left]
    intro q hq hq'
    have := (mem_Ico.mp (mem_filter.mp hq').1).1
    simp only [mem_insert, mem_singleton] at hq
    omega
  calc ∑ q ∈ sieveSet localDensity n, localDensity q ^ 2
      ≤ ∑ q ∈ {2, 3} ∪ (Ico 5 n).filter Nat.Prime, localDensity q ^ 2 :=
        sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => sq_nonneg _
    _ = localDensity 2 ^ 2 + localDensity 3 ^ 2 +
          ∑ q ∈ (Ico 5 n).filter Nat.Prime, localDensity q ^ 2 := by
        rw [sum_union disj, sum_pair (by norm_num)]
    _ ≤ 1 / 4 + 1 / 9 + 16 / (5 - 1) := by
        rw [localDensity_two, localDensity_three]
        have := sum_localDensity_sq_le (a := 5) (b := n) (by norm_num)
        push_cast at this
        norm_num at this ⊢
        linarith
    _ ≤ 9 / 2 := by norm_num

theorem sieveProduct_lower_bound :
    ∀ᶠ n : ℕ in atTop, 1 / (10 ^ 6 * Real.log n ^ 2) ≤
      sieveProduct (sieveSet localDensity n) localDensity := by
  filter_upwards [prod_one_add_characterWeight_le (Or.inl rfl),
    prod_one_add_characterWeight_le (Or.inr rfl), eventually_ge_atTop 8] with n h3 h4 h8
  set Q := sieveSet localDensity n
  have hQ : ∀ q ∈ Q, q.Prime := fun q hq => (mem_sieveSet.mp hq).2.1
  have nr : (8:ℝ) ≤ n := by exact_mod_cast h8
  have lpos : 0 < Real.log n := Real.log_pos (by linarith)
  have g0 : ∀ q ∈ Q, 0 ≤ localDensity q := fun q _ => localDensity_nonneg q
  have g1 : ∀ q ∈ Q, localDensity q < 1 := fun q hq => localDensity_lt_one (hQ q hq)
  have split : sieveProduct Q localDensity =
      (∏ q ∈ Q, (1 - localDensity q ^ 2)) / ∏ q ∈ Q, (1 + localDensity q) := by
    rw [sieveProduct, ← prod_div_distrib]
    refine prod_congr rfl fun q hq => ?_
    have := g0 q hq
    field_simp
    ring
  have num : Real.exp (-9) ≤ ∏ q ∈ Q, (1 - localDensity q ^ 2) := by
    have each : ∀ q ∈ Q, Real.exp (-2 * localDensity q ^ 2) ≤ 1 - localDensity q ^ 2 := by
      intro q hq
      have h := localDensity_le_half (hQ q hq)
      have t0 : 0 ≤ localDensity q ^ 2 := sq_nonneg _
      have t1 : localDensity q ^ 2 ≤ 1 / 2 := by nlinarith [g0 q hq]
      refine le_trans (Real.exp_le_exp.mpr ?_) (exp_neg_le_one_sub t0 t1)
      nlinarith
    calc Real.exp (-9) ≤ Real.exp (∑ q ∈ Q, -2 * localDensity q ^ 2) := by
          apply Real.exp_le_exp.mpr
          rw [← mul_sum]
          linarith [sum_localDensity_sq_le_total n]
      _ = ∏ q ∈ Q, Real.exp (-2 * localDensity q ^ 2) := Real.exp_sum _ _
      _ ≤ ∏ q ∈ Q, (1 - localDensity q ^ 2) :=
          prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) each
  have den : ∏ q ∈ Q, (1 + localDensity q) ≤ 100 * Real.log n ^ 2 := by
    calc ∏ q ∈ Q, (1 + localDensity q)
        ≤ ∏ q ∈ Q, ((1 + characterWeight 4 q / q) * (1 + characterWeight 3 q / q)) :=
          prod_le_prod₀ (fun q hq => by linarith [g0 q hq])
            fun q hq => one_add_localDensity_le (hQ q hq)
      _ = (∏ q ∈ Q, (1 + characterWeight 4 q / q)) * ∏ q ∈ Q, (1 + characterWeight 3 q / q) :=
          prod_mul_distrib
      _ ≤ (10 * Real.log n) * (10 * Real.log n) :=
          mul_le_mul h4 h3 (prod_nonneg fun q _ => by
              have := characterWeight_nonneg 3 q
              positivity) (by positivity)
      _ = 100 * Real.log n ^ 2 := by ring
  have dpos : 0 < ∏ q ∈ Q, (1 + localDensity q) :=
    prod_pos fun q hq => by linarith [g0 q hq]
  rw [split, div_le_div_iff₀ (by positivity) dpos]
  have e9 := exp_nine_le
  have ee : Real.exp (-9) * Real.exp 9 = 1 := by rw [← Real.exp_add]; norm_num
  have ex' : (1:ℝ) / 10 ^ 4 ≤ Real.exp (-9) := by
    rw [div_le_iff₀ (by norm_num)]
    nlinarith [Real.exp_pos (-9)]
  have key : (1 / 10 ^ 4) * (10 ^ 6 * Real.log n ^ 2) ≤
      (∏ q ∈ Q, (1 - localDensity q ^ 2)) * (10 ^ 6 * Real.log n ^ 2) :=
    mul_le_mul_of_nonneg_right (ex'.trans num) (by positivity)
  linarith

end
end B0141
