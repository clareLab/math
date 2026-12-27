module

public import B0141.PrimeSums
public import Mathlib.NumberTheory.ArithmeticFunction.Zeta
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0141
open Finset Filter
open scoped Classical
noncomputable section

def realCharacter (m d : ℕ) : ℝ :=
  if d % m = 1 then 1 else if d % m + 1 = m ∧ 0 < d % m then -1 else 0

theorem realCharacter_mod (m d : ℕ) : realCharacter m (d % m) = realCharacter m d := by
  simp [realCharacter]

theorem realCharacter_mul {m : ℕ} (hm : m = 3 ∨ m = 4) (a b : ℕ) :
    realCharacter m (a * b) = realCharacter m a * realCharacter m b := by
  have m0 : 0 < m := by omega
  rw [← realCharacter_mod m (a * b), ← realCharacter_mod m a, ← realCharacter_mod m b, Nat.mul_mod]
  have ha := Nat.mod_lt a m0
  have hb := Nat.mod_lt b m0
  generalize a % m = r at ha ⊢
  generalize b % m = s at hb ⊢
  rcases hm with rfl | rfl <;> interval_cases r <;> interval_cases s <;> norm_num [realCharacter]

theorem realCharacter_one {m : ℕ} (hm : 2 ≤ m) : realCharacter m 1 = 1 := by
  simp [realCharacter, Nat.mod_eq_of_lt (by omega : 1 < m)]

theorem realCharacter_pow {m : ℕ} (hm : m = 3 ∨ m = 4) (p x : ℕ) :
    realCharacter m (p ^ x) = realCharacter m p ^ x := by
  induction x with
  | zero => simp [realCharacter_one (by omega : 2 ≤ m)]
  | succ x ih => rw [pow_succ, realCharacter_mul hm, ih, pow_succ]

theorem realCharacter_cases (m d : ℕ) :
    realCharacter m d = 1 ∨ realCharacter m d = 0 ∨ realCharacter m d = -1 := by
  unfold realCharacter
  split_ifs <;> simp

def characterFunction (m : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun d => realCharacter m d, by simp [realCharacter]⟩

theorem characterFunction_apply (m d : ℕ) : characterFunction m d = realCharacter m d := rfl

theorem isMultiplicative_characterFunction {m : ℕ} (hm : m = 3 ∨ m = 4) :
    (characterFunction m).IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  exact ⟨realCharacter_one (by omega), fun _ _ _ => realCharacter_mul hm _ _⟩

def divisorSum (m : ℕ) : ArithmeticFunction ℝ :=
  (ArithmeticFunction.zeta : ArithmeticFunction ℝ) * characterFunction m

theorem divisorSum_apply (m n : ℕ) :
    divisorSum m n = ∑ d ∈ n.divisors, realCharacter m d := by
  rw [divisorSum, ArithmeticFunction.coe_zeta_mul_apply]
  rfl

theorem isMultiplicative_divisorSum {m : ℕ} (hm : m = 3 ∨ m = 4) :
    (divisorSum m).IsMultiplicative :=
  ArithmeticFunction.isMultiplicative_zeta.natCast.mul (isMultiplicative_characterFunction hm)

theorem divisorSum_prime_pow_nonneg {m : ℕ} (hm : m = 3 ∨ m = 4) {p : ℕ} (hp : p.Prime)
    (k : ℕ) : 0 ≤ divisorSum m (p ^ k) := by
  rw [divisorSum_apply, Nat.sum_divisors_prime_pow hp]
  simp only [realCharacter_pow hm]
  rcases realCharacter_cases m p with h | h | h <;> rw [h]
  · exact sum_nonneg fun _ _ => by positivity
  · exact sum_nonneg fun _ _ => pow_nonneg le_rfl _
  · rw [neg_one_geom_sum]
    split_ifs <;> norm_num

theorem divisorSum_nonneg {m : ℕ} (hm : m = 3 ∨ m = 4) (n : ℕ) : 0 ≤ divisorSum m n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [ArithmeticFunction.IsMultiplicative.multiplicative_factorization _
    (isMultiplicative_divisorSum hm) hn]
  unfold Finsupp.prod
  refine prod_nonneg fun p hp => ?_
  rw [Nat.support_factorization] at hp
  exact divisorSum_prime_pow_nonneg hm (Nat.prime_of_mem_primeFactors hp) _

theorem divisorSum_prime {m : ℕ} (hm : m = 3 ∨ m = 4) {q : ℕ} (hq : q.Prime) :
    divisorSum m q = 1 + realCharacter m q := by
  rw [divisorSum_apply, Nat.Prime.sum_divisors hq, realCharacter_one (by omega)]
  ring

theorem divisorSum_prod {m : ℕ} (hm : m = 3 ∨ m = 4) {T : Finset ℕ} (hT : ∀ q ∈ T, q.Prime) :
    divisorSum m (∏ q ∈ T, q) = ∏ q ∈ T, (1 + realCharacter m q) := by
  rw [ArithmeticFunction.IsMultiplicative.map_prod_of_prime (isMultiplicative_divisorSum hm) T hT]
  exact prod_congr rfl fun q hq => divisorSum_prime hm (hT q hq)

def characterSum (m t : ℕ) : ℝ := ∑ d ∈ Icc 1 t, realCharacter m d / d

theorem characterSum_succ (m t : ℕ) :
    characterSum m (t + 1) = characterSum m t + realCharacter m (t + 1) / (t + 1 : ℕ) := by
  rw [characterSum, characterSum, sum_Icc_succ_top (by omega)]

theorem realCharacter_shift (m k r : ℕ) : realCharacter m (m * k + r) = realCharacter m r := by
  rw [← realCharacter_mod m (m * k + r), Nat.mul_add_mod, realCharacter_mod]

theorem one_div_cast_le {a b : ℕ} (h0 : 0 < a) (h : a ≤ b) : (1:ℝ) / (b : ℝ) ≤ 1 / (a : ℝ) :=
  one_div_le_one_div_of_le (by exact_mod_cast h0) (by exact_mod_cast h)

theorem characterSum_four_values (k : ℕ) :
    characterSum 4 (4 * k + 1) = characterSum 4 (4 * k) + 1 / ((4 * k + 1 : ℕ) : ℝ) ∧
    characterSum 4 (4 * k + 2) = characterSum 4 (4 * k) + 1 / ((4 * k + 1 : ℕ) : ℝ) ∧
    characterSum 4 (4 * k + 3) = characterSum 4 (4 * k) + 1 / ((4 * k + 1 : ℕ) : ℝ) -
      1 / ((4 * k + 3 : ℕ) : ℝ) ∧
    characterSum 4 (4 * (k + 1)) = characterSum 4 (4 * k + 3) := by
  have v1 : realCharacter 4 (4 * k + 1) = 1 := by
    rw [realCharacter_shift]
    norm_num [realCharacter]
  have v2 : realCharacter 4 (4 * k + 2) = 0 := by
    rw [realCharacter_shift]
    norm_num [realCharacter]
  have v3 : realCharacter 4 (4 * k + 3) = -1 := by
    rw [realCharacter_shift]
    norm_num [realCharacter]
  have v4 : realCharacter 4 (4 * k + 3 + 1) = 0 := by
    rw [show 4 * k + 3 + 1 = 4 * (k + 1) + 0 by ring, realCharacter_shift]
    norm_num [realCharacter]
  have s1 := characterSum_succ 4 (4 * k)
  have s2 := characterSum_succ 4 (4 * k + 1)
  have s3 := characterSum_succ 4 (4 * k + 2)
  have s4 := characterSum_succ 4 (4 * k + 3)
  rw [v1] at s1
  rw [show 4 * k + 1 + 1 = 4 * k + 2 by ring, v2, zero_div, add_zero] at s2
  rw [show 4 * k + 2 + 1 = 4 * k + 3 by ring, v3, neg_div] at s3
  rw [v4, zero_div, add_zero, show 4 * k + 3 + 1 = 4 * (k + 1) by ring] at s4
  refine ⟨s1, s2.trans s1, ?_, s4⟩
  rw [s3, s2, s1]
  ring

theorem characterSum_three_values (k : ℕ) :
    characterSum 3 (3 * k + 1) = characterSum 3 (3 * k) + 1 / ((3 * k + 1 : ℕ) : ℝ) ∧
    characterSum 3 (3 * k + 2) = characterSum 3 (3 * k) + 1 / ((3 * k + 1 : ℕ) : ℝ) -
      1 / ((3 * k + 2 : ℕ) : ℝ) ∧
    characterSum 3 (3 * (k + 1)) = characterSum 3 (3 * k + 2) := by
  have v1 : realCharacter 3 (3 * k + 1) = 1 := by
    rw [realCharacter_shift]
    norm_num [realCharacter]
  have v2 : realCharacter 3 (3 * k + 2) = -1 := by
    rw [realCharacter_shift]
    norm_num [realCharacter]
  have v3 : realCharacter 3 (3 * k + 2 + 1) = 0 := by
    rw [show 3 * k + 2 + 1 = 3 * (k + 1) + 0 by ring, realCharacter_shift]
    norm_num [realCharacter]
  have s1 := characterSum_succ 3 (3 * k)
  have s2 := characterSum_succ 3 (3 * k + 1)
  have s3 := characterSum_succ 3 (3 * k + 2)
  rw [v1] at s1
  rw [show 3 * k + 1 + 1 = 3 * k + 2 by ring, v2, neg_div] at s2
  rw [v3, zero_div, add_zero, show 3 * k + 2 + 1 = 3 * (k + 1) by ring] at s3
  refine ⟨s1, ?_, s3⟩
  rw [s2, s1]
  ring

theorem characterSum_four_block (k : ℕ) :
    0 ≤ characterSum 4 (4 * k) ∧ characterSum 4 (4 * k) + 1 / ((4 * k + 1 : ℕ) : ℝ) ≤ 1 := by
  induction k with
  | zero => simp [characterSum]
  | succ k ih =>
    obtain ⟨_, _, s3, s4⟩ := characterSum_four_values k
    have a := one_div_cast_le (a := 4 * k + 1) (b := 4 * k + 3) (by omega) (by omega)
    have b := one_div_cast_le (a := 4 * k + 3) (b := 4 * (k + 1) + 1) (by omega) (by omega)
    rw [s4, s3]
    constructor <;> linarith [ih.1, ih.2]

theorem characterSum_three_block (k : ℕ) :
    0 ≤ characterSum 3 (3 * k) ∧ characterSum 3 (3 * k) + 1 / ((3 * k + 1 : ℕ) : ℝ) ≤ 1 := by
  induction k with
  | zero => simp [characterSum]
  | succ k ih =>
    obtain ⟨_, s2, s3⟩ := characterSum_three_values k
    have a := one_div_cast_le (a := 3 * k + 1) (b := 3 * k + 2) (by omega) (by omega)
    have b := one_div_cast_le (a := 3 * k + 2) (b := 3 * (k + 1) + 1) (by omega) (by omega)
    rw [s3, s2]
    constructor <;> linarith [ih.1, ih.2]

theorem characterSum_bounds {m : ℕ} (hm : m = 3 ∨ m = 4) (t : ℕ) :
    0 ≤ characterSum m t ∧ characterSum m t ≤ 1 := by
  have m0 : 0 < m := by omega
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < m ∧ t = m * k + r :=
    ⟨t / m, t % m, Nat.mod_lt t m0, (Nat.div_add_mod t m).symm⟩
  rcases hm with rfl | rfl
  · obtain ⟨h0, h1⟩ := characterSum_three_block k
    obtain ⟨s1, s2, _⟩ := characterSum_three_values k
    have a := one_div_cast_le (a := 3 * k + 1) (b := 3 * k + 2) (by omega) (by omega)
    have p1 : (0:ℝ) < 1 / ((3 * k + 1 : ℕ) : ℝ) := by positivity
    have p2 : (0:ℝ) < 1 / ((3 * k + 2 : ℕ) : ℝ) := by positivity
    interval_cases r
    · rw [Nat.add_zero]
      exact ⟨h0, by linarith⟩
    · rw [s1]
      constructor <;> linarith
    · rw [s2]
      constructor <;> linarith
  · obtain ⟨h0, h1⟩ := characterSum_four_block k
    obtain ⟨s1, s2, s3, _⟩ := characterSum_four_values k
    have a := one_div_cast_le (a := 4 * k + 1) (b := 4 * k + 3) (by omega) (by omega)
    have p1 : (0:ℝ) < 1 / ((4 * k + 1 : ℕ) : ℝ) := by positivity
    have p3 : (0:ℝ) < 1 / ((4 * k + 3 : ℕ) : ℝ) := by positivity
    interval_cases r
    · rw [Nat.add_zero]
      exact ⟨h0, by linarith⟩
    · rw [s1]
      constructor <;> linarith
    · rw [s2]
      constructor <;> linarith
    · rw [s3]
      constructor <;> linarith

theorem sum_divisorSum_div_le {m : ℕ} (hm : m = 3 ∨ m = 4) {M : ℕ} (_hM : 1 ≤ M) :
    ∑ n ∈ Icc 1 M, divisorSum m n / n ≤ 1 + Real.log M := by
  have step1 : ∑ n ∈ Icc 1 M, divisorSum m n / n =
      ∑ n ∈ Icc 1 M, ∑ e ∈ n.divisors, realCharacter m (n / e) / n := by
    refine sum_congr rfl fun n _ => ?_
    rw [divisorSum_apply, sum_div]
    exact (Nat.sum_div_divisors n fun d => realCharacter m d / n).symm
  have step2 : ∑ n ∈ Icc 1 M, ∑ e ∈ n.divisors, realCharacter m (n / e) / n =
      ∑ e ∈ Icc 1 M, ∑ n ∈ (Icc 1 M).filter (e ∣ ·), realCharacter m (n / e) / n := by
    refine sum_comm' fun n e => ?_
    simp only [mem_Icc, Nat.mem_divisors, mem_filter]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨⟨h1, h2⟩, h3⟩, Nat.pos_of_dvd_of_pos h3 (by omega), (Nat.le_of_dvd h1 h3).trans h2⟩
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩
      exact ⟨⟨h1, h2⟩, h3, by omega⟩
  have step3 : ∀ e ∈ Icc 1 M, ∑ n ∈ (Icc 1 M).filter (e ∣ ·), realCharacter m (n / e) / n =
      characterSum m (M / e) / e := by
    intro e he
    have e1 : 1 ≤ e := (mem_Icc.mp he).1
    have er : (0:ℝ) < e := by exact_mod_cast e1
    rw [characterSum, sum_div]
    refine sum_nbij' (fun n => n / e) (fun d => d * e) ?_ ?_ ?_ ?_ ?_
    · intro n hn
      simp only [mem_filter, mem_Icc] at hn ⊢
      obtain ⟨⟨h1, h2⟩, h3⟩ := hn
      obtain ⟨c, rfl⟩ := h3
      rw [Nat.mul_div_cancel_left c (by omega)]
      refine ⟨Nat.pos_of_ne_zero fun h => by simp [h] at h1, ?_⟩
      rw [Nat.le_div_iff_mul_le (by omega)]
      linarith [mul_comm e c]
    · intro d hd
      simp only [mem_filter, mem_Icc] at hd ⊢
      obtain ⟨h1, h2⟩ := hd
      rw [Nat.le_div_iff_mul_le (by omega)] at h2
      exact ⟨⟨Nat.one_le_iff_ne_zero.mpr (by positivity), h2⟩, dvd_mul_left e d⟩
    · intro n hn
      simp only [mem_filter] at hn
      exact Nat.div_mul_cancel hn.2
    · intro d _
      exact Nat.mul_div_cancel d (by omega)
    · intro n hn
      simp only [mem_filter] at hn
      obtain ⟨c, rfl⟩ := hn.2
      rw [Nat.mul_div_cancel_left c (by omega)]
      push_cast
      field_simp
  rw [step1, step2, sum_congr rfl step3]
  calc ∑ e ∈ Icc 1 M, characterSum m (M / e) / e ≤ ∑ e ∈ Icc 1 M, ((e : ℕ) : ℝ)⁻¹ := by
        refine sum_le_sum fun e he => ?_
        have er : (0:ℝ) < e := by exact_mod_cast (mem_Icc.mp he).1
        rw [div_eq_mul_inv]
        have := (characterSum_bounds hm (M / e)).2
        have : (0:ℝ) < (e:ℝ)⁻¹ := inv_pos.mpr er
        nlinarith
    _ = harmonic M := by
        rw [harmonic_eq_sum_Icc]
        push_cast
        rfl
    _ ≤ 1 + Real.log M := harmonic_le_one_add_log M

def characterWeight (m q : ℕ) : ℝ := 1 + realCharacter m q

theorem characterWeight_nonneg (m q : ℕ) : 0 ≤ characterWeight m q := by
  rcases realCharacter_cases m q with h | h | h <;> simp [characterWeight, h]

theorem characterWeight_le_two (m q : ℕ) : characterWeight m q ≤ 2 := by
  rcases realCharacter_cases m q with h | h | h <;> simp [characterWeight, h]
  norm_num

theorem prod_characterWeight_le {m : ℕ} (hm : m = 3 ∨ m = 4) {Q : Finset ℕ}
    (hQ : ∀ q ∈ Q, q.Prime) {M : ℕ} (hM : 1 ≤ M) {l : ℝ} (hl : 0 ≤ l) :
    ∏ q ∈ Q, (1 + characterWeight m q / q) ≤ 1 + Real.log M +
      (M : ℝ) ^ (-l) * ∏ q ∈ Q, (1 + characterWeight m q * (q : ℝ) ^ l / q) := by
  have Mr : (1:ℝ) ≤ M := by exact_mod_cast hM
  rw [prod_one_add, prod_one_add, mul_sum,
    ← sum_filter_add_sum_filter_not Q.powerset fun T => ∏ q ∈ T, q ≤ M]
  have cast : ∀ T : Finset ℕ, ∏ q ∈ T, (q : ℝ) = ((∏ q ∈ T, q : ℕ) : ℝ) := fun T => by
    push_cast
    rfl
  gcongr
  · have term : ∀ T ∈ Q.powerset, ∏ q ∈ T, characterWeight m q / q =
        divisorSum m (∏ q ∈ T, q) / ((∏ q ∈ T, q : ℕ) : ℝ) := by
      intro T hT
      have pT : ∀ q ∈ T, q.Prime := fun q hq => hQ q (mem_powerset.mp hT hq)
      rw [divisorSum_prod hm pT, prod_div_distrib, ← cast]
      rfl
    rw [sum_congr rfl fun T hT => term T (mem_filter.mp hT).1]
    refine le_trans ?_ (sum_divisorSum_div_le hm hM)
    refine sum_le_sum_of_injOn (fun T => ∏ q ∈ T, q) ?_ ?_ ?_ ?_
    · intro T hT T' hT' h
      simp only [mem_coe, mem_filter, mem_powerset] at hT hT'
      have pT : ∀ q ∈ T, q.Prime := fun q hq => hQ q (hT.1 hq)
      have pT' : ∀ q ∈ T', q.Prime := fun q hq => hQ q (hT'.1 hq)
      rw [← Nat.primeFactors_prod pT, ← Nat.primeFactors_prod pT']
      exact congrArg Nat.primeFactors h
    · intro n hn
      obtain ⟨T, hT, rfl⟩ := mem_image.mp hn
      simp only [mem_filter, mem_powerset] at hT
      have pT : ∀ q ∈ T, q.Prime := fun q hq => hQ q (hT.1 hq)
      exact mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr
        (prod_ne_zero_iff.mpr fun q hq => (pT q hq).ne_zero), hT.2⟩
    · intro T _
      exact le_rfl
    · intro n _ _
      exact div_nonneg (divisorSum_nonneg hm n) (Nat.cast_nonneg n)
  · refine le_trans (sum_le_sum fun T hT => ?_)
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun T _ _ => ?_)
    swap
    · exact mul_nonneg (by positivity) (prod_nonneg fun q _ => by
        have := characterWeight_nonneg m q
        positivity)
    have hT' := (mem_filter.mp hT).2
    have pos : (0:ℝ) < ∏ q ∈ T, (q : ℝ) := prod_pos fun q hq => by
      have := hQ q (mem_powerset.mp (mem_filter.mp hT).1 hq)
      exact_mod_cast this.pos
    have big : (M : ℝ) < ∏ q ∈ T, (q : ℝ) := by
      rw [cast]
      exact_mod_cast not_le.mp hT'
    have e : ∏ q ∈ T, characterWeight m q * (q : ℝ) ^ l / q =
        (∏ q ∈ T, (q : ℝ)) ^ l * ∏ q ∈ T, characterWeight m q / q := by
      rw [prod_rpow, ← prod_mul_distrib]
      exact prod_congr rfl fun q _ => by ring
    rw [e, ← mul_assoc]
    have one : 1 ≤ (M : ℝ) ^ (-l) * (∏ q ∈ T, (q : ℝ)) ^ l := by
      rw [Real.rpow_neg (by linarith), ← div_eq_inv_mul, ← Real.div_rpow pos.le (by linarith)]
      · exact Real.one_le_rpow ((one_le_div (by linarith)).mpr big.le) hl
    have nn : 0 ≤ ∏ q ∈ T, characterWeight m q / q := prod_nonneg fun q _ => by
      have := characterWeight_nonneg m q
      positivity
    nlinarith

end
end B0141
