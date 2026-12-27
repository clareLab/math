module

public import B0141.SelbergUpperBound
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0141
open Finset
open scoped Classical
noncomputable section

variable {P : Finset ℕ} {g : ℕ → ℝ} {ξ : ℝ}

def sieveProduct (P : Finset ℕ) (g : ℕ → ℝ) : ℝ := ∏ q ∈ P, (1 - g q)

def selbergMass (P : Finset ℕ) (g : ℕ → ℝ) (ξ : ℝ) : ℝ := sieveProduct P g * selbergSum P g ξ

def sieveSet (g : ℕ → ℝ) (n : ℕ) : Finset ℕ := (range n).filter fun q => q.Prime ∧ 0 < g q

def intervalProduct (g : ℕ → ℝ) (a b : ℕ) : ℝ := ∏ q ∈ (Ico a b).filter Nat.Prime, (1 - g q)

theorem selbergTerm_nonneg {p : ℕ} (h0 : 0 ≤ g p) (h1 : g p < 1) : 0 ≤ selbergTerm g p :=
  div_nonneg h0 (by linarith)

theorem selbergSum_eq (P : Finset ℕ) (g : ℕ → ℝ) (ξ : ℝ) :
    selbergSum P g ξ = ∑ T ∈ P.powerset,
      if ∏ p ∈ T, (p : ℝ) < ξ then ∏ p ∈ T, selbergTerm g p else 0 := by
  rw [selbergSum, divisorsBelow, sum_filter]

theorem sieveProduct_nonneg (hg : ∀ q ∈ P, 0 ≤ g q ∧ g q < 1) : 0 ≤ sieveProduct P g :=
  prod_nonneg fun q hq => by linarith [(hg q hq).2]

theorem sieveProduct_mul_prod (hg : ∀ q ∈ P, 0 ≤ g q ∧ g q < 1) :
    sieveProduct P g * ∏ q ∈ P, (1 + selbergTerm g q) = 1 := by
  rw [sieveProduct, ← prod_mul_distrib]
  exact prod_eq_one fun q hq => one_sub_mul_one_add_selbergTerm (hg q hq).2

theorem selbergSum_le (hg : ∀ q ∈ P, 0 ≤ g q ∧ g q < 1) (ξ : ℝ) :
    selbergSum P g ξ ≤ ∏ q ∈ P, (1 + selbergTerm g q) := by
  rw [prod_one_add, selbergSum]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun T hT _ =>
    prod_nonneg fun q hq => selbergTerm_nonneg (hg q (mem_powerset.mp hT hq)).1
      (hg q (mem_powerset.mp hT hq)).2

theorem selbergSum_nonneg (hg : ∀ q ∈ P, 0 ≤ g q ∧ g q < 1) (ξ : ℝ) :
    0 ≤ selbergSum P g ξ :=
  sum_nonneg fun _ hT => prod_nonneg fun q hq =>
    selbergTerm_nonneg (hg q (mem_powerset.mp (mem_filter.mp hT).1 hq)).1
      (hg q (mem_powerset.mp (mem_filter.mp hT).1 hq)).2

theorem selbergMass_nonneg (hg : ∀ q ∈ P, 0 ≤ g q ∧ g q < 1) (ξ : ℝ) :
    0 ≤ selbergMass P g ξ :=
  mul_nonneg (sieveProduct_nonneg hg) (selbergSum_nonneg hg ξ)

theorem selbergMass_le_one (hg : ∀ q ∈ P, 0 ≤ g q ∧ g q < 1) (ξ : ℝ) :
    selbergMass P g ξ ≤ 1 := by
  rw [selbergMass, ← sieveProduct_mul_prod hg]
  exact mul_le_mul_of_nonneg_left (selbergSum_le hg ξ) (sieveProduct_nonneg hg)

theorem selbergMass_mono (hg : ∀ q ∈ P, 0 ≤ g q ∧ g q < 1) {ξ ξ' : ℝ} (h : ξ ≤ ξ') :
    selbergMass P g ξ ≤ selbergMass P g ξ' := by
  refine mul_le_mul_of_nonneg_left ?_ (sieveProduct_nonneg hg)
  rw [selbergSum_eq, selbergSum_eq]
  refine sum_le_sum fun T hT => ?_
  have nn : 0 ≤ ∏ p ∈ T, selbergTerm g p := prod_nonneg fun q hq =>
    selbergTerm_nonneg (hg q (mem_powerset.mp hT hq)).1 (hg q (mem_powerset.mp hT hq)).2
  split_ifs with a b
  · exact le_rfl
  · exact absurd (a.trans_le h) b
  · exact nn
  · exact le_rfl

theorem selbergMass_eq_one (hg : ∀ q ∈ P, 0 ≤ g q ∧ g q < 1) (hP : ∀ q ∈ P, 1 ≤ q)
    (h : ∏ q ∈ P, (q : ℝ) < ξ) : selbergMass P g ξ = 1 := by
  rw [selbergMass, ← sieveProduct_mul_prod hg, prod_one_add, selbergSum_eq]
  congr 1
  refine sum_congr rfl fun T hT => ?_
  rw [ite_eq_left ((prod_le_prod_of_subset_of_le hP (mem_powerset.mp hT) subset_rfl).trans_lt h)]

theorem selbergSum_insert {p : ℕ} (hp : p ∉ P) (p0 : 0 < p) :
    selbergSum (insert p P) g ξ = selbergSum P g ξ + selbergTerm g p * selbergSum P g (ξ / p) := by
  rw [selbergSum_eq, selbergSum_eq, selbergSum_eq, powerset_insert, sum_union, mul_sum]
  · congr 1
    rw [sum_image]
    · refine sum_congr rfl fun T hT => ?_
      have pT : p ∉ T := fun h => hp (mem_powerset.mp hT h)
      rw [prod_insert pT, prod_insert pT]
      have iff : ((p:ℝ) * ∏ x ∈ T, (x:ℝ) < ξ) ↔ (∏ x ∈ T, (x:ℝ) < ξ / p) := by
        rw [lt_div_iff₀ (by exact_mod_cast p0), mul_comm]
      by_cases h : (p:ℝ) * ∏ x ∈ T, (x:ℝ) < ξ
      · rw [ite_eq_left h, ite_eq_left (iff.mp h)]
      · rw [ite_eq_right h, ite_eq_right (fun h' => h (iff.mpr h')), mul_zero]
    · intro T hT T' hT' e
      have pT : p ∉ T := fun h => hp (mem_powerset.mp hT h)
      have pT' : p ∉ T' := fun h => hp (mem_powerset.mp hT' h)
      rw [← erase_insert pT, ← erase_insert pT']
      exact congrArg (fun S => S.erase p) e
  · refine disjoint_left.mpr fun T h1 h2 => ?_
    obtain ⟨U, _, rfl⟩ := mem_image.mp h2
    exact hp (mem_powerset.mp h1 (mem_insert_self p U))

theorem selbergMass_insert {p : ℕ} (hp : p ∉ P) (p0 : 0 < p) (hg : g p < 1) :
    selbergMass (insert p P) g ξ =
      (1 - g p) * selbergMass P g ξ + g p * selbergMass P g (ξ / p) := by
  have e : (1 - g p) * selbergTerm g p = g p := by
    unfold selbergTerm
    field_simp [show 1 - g p ≠ 0 by linarith]
  rw [selbergMass, selbergMass, selbergMass, selbergSum_insert hp p0, sieveProduct, prod_insert hp,
    ← sieveProduct]
  linear_combination (sieveProduct P g * selbergSum P g (ξ / p)) * e

theorem prod_rpow (T : Finset ℕ) (l : ℝ) : (∏ q ∈ T, (q : ℝ)) ^ l = ∏ q ∈ T, (q : ℝ) ^ l := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    rw [prod_insert ha, prod_insert ha,
      Real.mul_rpow (Nat.cast_nonneg _) (prod_nonneg fun _ _ => Nat.cast_nonneg _), ih]

theorem one_sub_selbergMass_le (hg : ∀ q ∈ P, 0 ≤ g q ∧ g q < 1) (_hP : ∀ q ∈ P, 0 < q)
    {l : ℝ} (hl : 0 ≤ l) (hξ : 0 < ξ) :
    1 - selbergMass P g ξ ≤ ξ ^ (-l) * ∏ q ∈ P, (1 + g q * ((q : ℝ) ^ l - 1)) := by
  have hT : ∀ T ∈ P.powerset, 0 ≤ ∏ p ∈ T, selbergTerm g p := fun T hT => prod_nonneg
    fun q hq => selbergTerm_nonneg (hg q (mem_powerset.mp hT hq)).1 (hg q (mem_powerset.mp hT hq)).2
  have one : 1 = sieveProduct P g * ∑ T ∈ P.powerset, ∏ p ∈ T, selbergTerm g p := by
    rw [← prod_one_add, sieveProduct_mul_prod hg]
  have diff : 1 - selbergMass P g ξ = sieveProduct P g * ∑ T ∈ P.powerset,
      if ∏ p ∈ T, (p : ℝ) < ξ then 0 else ∏ p ∈ T, selbergTerm g p := by
    rw [selbergMass, selbergSum_eq]
    nth_rewrite 1 [one]
    rw [← mul_sub, ← sum_sub_distrib]
    congr 1
    refine sum_congr rfl fun T _ => ?_
    split_ifs <;> ring
  have bound : ∑ T ∈ P.powerset, (if ∏ p ∈ T, (p : ℝ) < ξ then 0 else ∏ p ∈ T, selbergTerm g p) ≤
      ξ ^ (-l) * ∑ T ∈ P.powerset, ∏ q ∈ T, ((q : ℝ) ^ l * selbergTerm g q) := by
    rw [mul_sum]
    refine sum_le_sum fun T hT' => ?_
    have pos : ∀ q ∈ T, (0 : ℝ) ≤ q := fun q _ => Nat.cast_nonneg q
    have e : ξ ^ (-l) * ∏ q ∈ T, ((q : ℝ) ^ l * selbergTerm g q) =
        ((∏ q ∈ T, (q : ℝ)) / ξ) ^ l * ∏ p ∈ T, selbergTerm g p := by
      rw [prod_mul_distrib, ← prod_rpow T l, Real.div_rpow (prod_nonneg pos) hξ.le,
        Real.rpow_neg hξ.le]
      ring
    rw [e]
    split_ifs with h
    · exact mul_nonneg (Real.rpow_nonneg (div_nonneg (prod_nonneg pos) hξ.le) _) (hT T hT')
    · push Not at h
      have : 1 ≤ ((∏ q ∈ T, (q : ℝ)) / ξ) ^ l :=
        Real.one_le_rpow ((one_le_div hξ).mpr h) hl
      nlinarith [hT T hT']
  rw [diff]
  refine (mul_le_mul_of_nonneg_left bound (sieveProduct_nonneg hg)).trans_eq ?_
  rw [← prod_one_add, sieveProduct, mul_left_comm, ← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun q hq => ?_
  have : 1 - g q ≠ 0 := by linarith [(hg q hq).2]
  unfold selbergTerm
  field_simp
  ring

theorem exp_sub_one_le {t : ℝ} (_ht : 0 ≤ t) : Real.exp t - 1 ≤ t * Real.exp t := by
  have h := Real.add_one_le_exp (-t)
  have e : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos t]

theorem one_sub_selbergMass_le_exp (hg : ∀ q ∈ P, 0 ≤ g q ∧ g q < 1) (hP : ∀ q ∈ P, 0 < q)
    {w c A : ℝ} (hw : 1 < w) (hc : 0 ≤ c) (hq : ∀ q ∈ P, (q : ℝ) < w)
    (hA : ∑ q ∈ P, g q * Real.log q ≤ A * Real.log w) (hξ : 0 < ξ) :
    1 - selbergMass P g ξ ≤ Real.exp (-(c * Real.log ξ / Real.log w) + c * Real.exp c * A) := by
  have lw := Real.log_pos hw
  set l := c / Real.log w with hl
  have l0 : 0 ≤ l := div_nonneg hc lw.le
  refine (one_sub_selbergMass_le hg hP l0 hξ).trans ?_
  have first : ξ ^ (-l) = Real.exp (-(c * Real.log ξ / Real.log w)) := by
    rw [Real.rpow_def_of_pos hξ, hl]
    congr 1
    ring
  have term : ∀ q ∈ P, g q * ((q : ℝ) ^ l - 1) ≤ g q * (l * Real.exp c * Real.log q) := by
    intro q hqP
    have q0 : (0 : ℝ) < q := by exact_mod_cast hP q hqP
    have lq := Real.log_natCast_nonneg q
    have small : l * Real.log q ≤ c := by
      rw [hl, div_mul_eq_mul_div, div_le_iff₀ lw]
      exact mul_le_mul_of_nonneg_left (Real.log_le_log q0 (hq q hqP).le) hc
    have e : (q : ℝ) ^ l = Real.exp (l * Real.log q) := by
      rw [Real.rpow_def_of_pos q0, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (hg q hqP).1
    rw [e]
    have t0 : 0 ≤ l * Real.log q := mul_nonneg l0 lq
    calc Real.exp (l * Real.log q) - 1 ≤ l * Real.log q * Real.exp (l * Real.log q) :=
          exp_sub_one_le t0
      _ ≤ l * Real.log q * Real.exp c := by gcongr
      _ = l * Real.exp c * Real.log q := by ring
  have prod_le : ∏ q ∈ P, (1 + g q * ((q : ℝ) ^ l - 1)) ≤
      Real.exp (∑ q ∈ P, g q * ((q : ℝ) ^ l - 1)) := by
    rw [Real.exp_sum]
    refine prod_le_prod₀ (fun q hqP => ?_) fun q _ => ?_
    · have q1 : (1 : ℝ) ≤ q := by exact_mod_cast hP q hqP
      have : 0 ≤ (q : ℝ) ^ l - 1 := by linarith [Real.one_le_rpow q1 l0]
      nlinarith [(hg q hqP).1]
    · linarith [Real.add_one_le_exp (g q * ((q : ℝ) ^ l - 1))]
  have sum_le : ∑ q ∈ P, g q * ((q : ℝ) ^ l - 1) ≤ c * Real.exp c * A := by
    refine (sum_le_sum term).trans ?_
    have e : ∑ q ∈ P, g q * (l * Real.exp c * Real.log q) =
        l * Real.exp c * ∑ q ∈ P, g q * Real.log q := by
      rw [mul_sum]
      exact sum_congr rfl fun q _ => by ring
    rw [e]
    have nn : 0 ≤ l * Real.exp c := mul_nonneg l0 (Real.exp_pos c).le
    calc l * Real.exp c * ∑ q ∈ P, g q * Real.log q ≤ l * Real.exp c * (A * Real.log w) :=
          mul_le_mul_of_nonneg_left hA nn
      _ = c * Real.exp c * A := by rw [hl]; field_simp
  rw [first, Real.exp_add]
  refine mul_le_mul_of_nonneg_left (prod_le.trans (Real.exp_le_exp.mpr sum_le)) (Real.exp_pos _).le

theorem sieveSet_succ (g : ℕ → ℝ) (n : ℕ) :
    sieveSet g (n + 1) = if n.Prime ∧ 0 < g n then insert n (sieveSet g n) else sieveSet g n := by
  unfold sieveSet
  rw [range_add_one, filter_insert]

theorem not_mem_sieveSet (g : ℕ → ℝ) (n : ℕ) : n ∉ sieveSet g n := fun h =>
  (lt_irrefl n) (mem_range.mp (mem_filter.mp h).1)

theorem mem_sieveSet {n q : ℕ} : q ∈ sieveSet g n ↔ q < n ∧ q.Prime ∧ 0 < g q := by
  rw [sieveSet, mem_filter, mem_range]

theorem sieveSet_prop (g1 : ∀ q, q.Prime → g q < 1) (n : ℕ) :
    ∀ q ∈ sieveSet g n, 0 ≤ g q ∧ g q < 1 := fun q hq => by
  obtain ⟨_, pr, pos⟩ := mem_sieveSet.mp hq
  exact ⟨pos.le, g1 q pr⟩

theorem sieveSet_pos (n : ℕ) : ∀ q ∈ sieveSet g n, 0 < q := fun _ hq =>
  (mem_sieveSet.mp hq).2.1.pos

theorem primes_Ico_succ {a n : ℕ} (h : a ≤ n) :
    (Ico a (n + 1)).filter Nat.Prime =
      if n.Prime then insert n ((Ico a n).filter Nat.Prime) else (Ico a n).filter Nat.Prime := by
  rw [Nat.Ico_succ_right_eq_insert_Ico h, filter_insert]

theorem primes_Ico_left {b n : ℕ} (h : b < n) (hb : b.Prime) :
    (Ico b n).filter Nat.Prime = insert b ((Ico (b + 1) n).filter Nat.Prime) := by
  ext q
  simp only [mem_filter, mem_Ico, mem_insert]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    rcases eq_or_lt_of_le h1 with e | e
    · exact Or.inl e.symm
    · exact Or.inr ⟨⟨e, h2⟩, h3⟩
  · rintro (e | ⟨⟨h1, h2⟩, h3⟩)
    · subst e
      exact ⟨⟨le_rfl, h⟩, hb⟩
    · exact ⟨⟨by omega, h2⟩, h3⟩

theorem intervalProduct_self (g : ℕ → ℝ) (a : ℕ) : intervalProduct g a a = 1 := by
  simp [intervalProduct]

theorem intervalProduct_succ {a n : ℕ} (h : a ≤ n) :
    intervalProduct g a (n + 1) = intervalProduct g a n * (if n.Prime then 1 - g n else 1) := by
  unfold intervalProduct
  rw [primes_Ico_succ h]
  split_ifs with hn
  · rw [prod_insert (fun m => (lt_irrefl n) (mem_Ico.mp (mem_filter.mp m).1).2), mul_comm]
  · rw [mul_one]

theorem intervalProduct_left {b n : ℕ} (h : b < n) :
    intervalProduct g b n = (if b.Prime then 1 - g b else 1) * intervalProduct g (b + 1) n := by
  unfold intervalProduct
  split_ifs with hb
  · rw [primes_Ico_left h hb, prod_insert fun m => by
      have := (mem_Ico.mp (mem_filter.mp m).1).1; omega]
  · rw [one_mul]
    congr 1
    ext q
    simp only [mem_filter, mem_Ico]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨⟨?_, h2⟩, h3⟩
      rcases eq_or_lt_of_le h1 with e | e
      · exact absurd (e ▸ h3) hb
      · exact e
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨by omega, h2⟩, h3⟩

theorem intervalProduct_nonneg (g1 : ∀ q, q.Prime → g q < 1) (a b : ℕ) :
    0 ≤ intervalProduct g a b :=
  prod_nonneg fun q hq => by linarith [g1 q (mem_filter.mp hq).2]

theorem intervalProduct_le_one (g0 : ∀ q, 0 ≤ g q) (g1 : ∀ q, q.Prime → g q < 1) (a b : ℕ) :
    intervalProduct g a b ≤ 1 :=
  prod_le_one₀ (fun q hq => by linarith [g1 q (mem_filter.mp hq).2]) fun q _ => by
    linarith [g0 q]

theorem one_sub_selbergMass_unroll (g0 : ∀ q, 0 ≤ g q) (g1 : ∀ q, q.Prime → g q < 1)
    {m n : ℕ} (h : m ≤ n) (ξ : ℝ) :
    1 - selbergMass (sieveSet g n) g ξ =
      intervalProduct g m n * (1 - selbergMass (sieveSet g m) g ξ) +
      ∑ p ∈ (Ico m n).filter Nat.Prime,
        g p * intervalProduct g (p + 1) n * (1 - selbergMass (sieveSet g p) g (ξ / p)) := by
  induction n, h using Nat.le_induction with
  | base => simp [intervalProduct_self]
  | succ n hmn ih =>
    have notmem : n ∉ (Ico m n).filter Nat.Prime := fun m' =>
      (lt_irrefl n) (mem_Ico.mp (mem_filter.mp m').1).2
    have fac : ∀ c : ℝ, (∀ p ∈ (Ico m n).filter Nat.Prime,
        intervalProduct g (p + 1) (n + 1) = intervalProduct g (p + 1) n * c) →
        ∑ p ∈ (Ico m n).filter Nat.Prime, g p * intervalProduct g (p + 1) (n + 1) *
          (1 - selbergMass (sieveSet g p) g (ξ / p)) =
        c * ∑ p ∈ (Ico m n).filter Nat.Prime, g p * intervalProduct g (p + 1) n *
          (1 - selbergMass (sieveSet g p) g (ξ / p)) := by
      intro c hc
      rw [mul_sum]
      refine sum_congr rfl fun p hp => ?_
      rw [hc p hp]
      ring
    have ip : ∀ p ∈ (Ico m n).filter Nat.Prime, intervalProduct g (p + 1) (n + 1) =
        intervalProduct g (p + 1) n * (if n.Prime then 1 - g n else 1) := fun p hp =>
      intervalProduct_succ (mem_Ico.mp (mem_filter.mp hp).1).2
    by_cases hn : n.Prime
    · simp only [ite_eq_left hn] at ip
      have e1 : (Ico m (n + 1)).filter Nat.Prime = insert n ((Ico m n).filter Nat.Prime) := by
        rw [primes_Ico_succ hmn, ite_eq_left hn]
      have e2 : intervalProduct g m (n + 1) = intervalProduct g m n * (1 - g n) := by
        rw [intervalProduct_succ hmn, ite_eq_left hn]
      rw [e1, e2, sum_insert notmem, fac _ ip, intervalProduct_self]
      by_cases gp : 0 < g n
      · have e3 : sieveSet g (n + 1) = insert n (sieveSet g n) := by
          rw [sieveSet_succ, ite_eq_left ⟨hn, gp⟩]
        rw [e3, selbergMass_insert (not_mem_sieveSet g n) hn.pos (g1 n hn)]
        linear_combination (1 - g n) * ih
      · have g00 : g n = 0 := le_antisymm (not_lt.mp gp) (g0 n)
        have e3 : sieveSet g (n + 1) = sieveSet g n := by
          rw [sieveSet_succ, ite_eq_right (fun h => gp h.2)]
        rw [e3, g00]
        linear_combination ih
    · simp only [ite_eq_right hn] at ip
      have e1 : (Ico m (n + 1)).filter Nat.Prime = (Ico m n).filter Nat.Prime := by
        rw [primes_Ico_succ hmn, ite_eq_right hn]
      have e2 : intervalProduct g m (n + 1) = intervalProduct g m n := by
        rw [intervalProduct_succ hmn, ite_eq_right hn, mul_one]
      have e3 : sieveSet g (n + 1) = sieveSet g n := by
        rw [sieveSet_succ, ite_eq_right (fun h => hn h.1)]
      rw [e1, e2, e3, fac _ ip]
      linear_combination ih

theorem sum_mul_intervalProduct (_g1 : ∀ q, q.Prime → g q < 1) {a b n : ℕ} (hab : a ≤ b)
    (hbn : b ≤ n) :
    ∑ p ∈ (Ico a b).filter Nat.Prime, g p * intervalProduct g (p + 1) n =
      intervalProduct g b n - intervalProduct g a n := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    have bn : b < n := by omega
    by_cases hb : b.Prime
    · rw [primes_Ico_succ hab, ite_eq_left hb,
        sum_insert fun m => (lt_irrefl b) (mem_Ico.mp (mem_filter.mp m).1).2, ih bn.le,
        intervalProduct_left bn, ite_eq_left hb]
      ring
    · rw [primes_Ico_succ hab, ite_eq_right hb, ih bn.le, intervalProduct_left bn, ite_eq_right hb]
      ring

theorem sieveProduct_succ (g0 : ∀ q, 0 ≤ g q) (n : ℕ) :
    sieveProduct (sieveSet g (n + 1)) g =
      sieveProduct (sieveSet g n) g * (if n.Prime then 1 - g n else 1) := by
  rw [sieveSet_succ]
  split_ifs with h hn hn
  · rw [sieveProduct, prod_insert (not_mem_sieveSet g n), mul_comm]
    rfl
  · exact absurd h.1 hn
  · have : g n = 0 := le_antisymm (not_lt.mp fun p => h ⟨hn, p⟩) (g0 n)
    rw [this]
    ring
  · ring

theorem sieveProduct_eq_mul (g0 : ∀ q, 0 ≤ g q) {a b : ℕ} (h : a ≤ b) :
    sieveProduct (sieveSet g b) g = sieveProduct (sieveSet g a) g * intervalProduct g a b := by
  induction b, h using Nat.le_induction with
  | base => rw [intervalProduct_self, mul_one]
  | succ b hab ih =>
    rw [sieveProduct_succ g0, ih, intervalProduct_succ hab]
    ring

theorem sum_mul_sieveProduct (g0 : ∀ q, 0 ≤ g q) (n : ℕ) :
    ∑ p ∈ sieveSet g n, g p * sieveProduct (sieveSet g p) g =
      1 - sieveProduct (sieveSet g n) g := by
  induction n with
  | zero => simp [sieveSet, sieveProduct]
  | succ n ih =>
    rw [sieveProduct_succ g0, sieveSet_succ]
    split_ifs with h hn hn
    · rw [sum_insert (not_mem_sieveSet g n), ih]
      ring
    · exact absurd h.1 hn
    · have : g n = 0 := le_antisymm (not_lt.mp fun p => h ⟨hn, p⟩) (g0 n)
      rw [ih, this]
      ring
    · rw [ih]
      ring

end
end B0141
