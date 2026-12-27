module

public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0141
open Finset
open scoped Classical
noncomputable section

variable {ι : Type*} {s : Finset ι} {g : ι → ℝ}

def bonferroniSum (s : Finset ι) (g : ι → ℝ) (k : ℕ) : ℝ :=
  ∑ t ∈ s.powerset, if t.card ≤ k then (-1)^t.card * ∏ i ∈ t, g i else 0

def elementarySymmetric (s : Finset ι) (g : ι → ℝ) (m : ℕ) : ℝ :=
  ∑ t ∈ s.powerset, if t.card = m then ∏ i ∈ t, g i else 0

theorem bonferroniSum_empty (g : ι → ℝ) (k : ℕ) : bonferroniSum ∅ g k = 1 := by
  simp [bonferroniSum]

theorem elementarySymmetric_empty (g : ι → ℝ) (m : ℕ) :
    elementarySymmetric ∅ g (m+1) = 0 := by
  simp [elementarySymmetric]

theorem elementarySymmetric_zero (s : Finset ι) (g : ι → ℝ) : elementarySymmetric s g 0 = 1 := by
  unfold elementarySymmetric
  rw [sum_eq_single_of_mem ∅ (empty_mem_powerset s)]
  · simp
  · intro t _ ht
    rw [ite_eq_right (by rwa [card_eq_zero])]

theorem card_insert_of_subset {a : ι} {t : Finset ι} (ha : a ∉ s) (ht : t ∈ s.powerset) :
    (insert a t).card = t.card + 1 :=
  card_insert_of_notMem fun h => ha (mem_powerset.mp ht h)

theorem prod_insert_of_subset {a : ι} {t : Finset ι} (ha : a ∉ s) (ht : t ∈ s.powerset) :
    ∏ i ∈ insert a t, g i = g a * ∏ i ∈ t, g i :=
  prod_insert fun h => ha (mem_powerset.mp ht h)

theorem bonferroniSum_insert {a : ι} (ha : a ∉ s) (k : ℕ) :
    bonferroniSum (insert a s) g (k+1) = bonferroniSum s g (k+1) - g a * bonferroniSum s g k := by
  unfold bonferroniSum
  rw [sum_powerset_insert ha, sub_eq_add_neg, mul_sum, ← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun t ht => ?_
  rw [card_insert_of_subset ha ht, prod_insert_of_subset ha ht]
  by_cases h : t.card ≤ k
  · rw [ite_eq_left (by omega), ite_eq_left h]
    ring
  · rw [ite_eq_right (by omega), ite_eq_right h]
    ring

theorem bonferroniSum_insert_zero {a : ι} (ha : a ∉ s) :
    bonferroniSum (insert a s) g 0 = bonferroniSum s g 0 := by
  unfold bonferroniSum
  rw [sum_powerset_insert ha]
  have : ∑ t ∈ s.powerset, (if (insert a t).card ≤ 0 then
      (-1)^(insert a t).card * ∏ i ∈ insert a t, g i else 0) = 0 := by
    refine sum_eq_zero fun t ht => ?_
    rw [card_insert_of_subset ha ht, ite_eq_right (by omega)]
  rw [this, add_zero]

theorem bonferroniSum_zero (s : Finset ι) (g : ι → ℝ) : bonferroniSum s g 0 = 1 := by
  induction s using Finset.induction_on with
  | empty => exact bonferroniSum_empty g 0
  | insert a s ha ih => rw [bonferroniSum_insert_zero ha, ih]

theorem elementarySymmetric_insert {a : ι} (ha : a ∉ s) (m : ℕ) :
    elementarySymmetric (insert a s) g (m+1) =
      elementarySymmetric s g (m+1) + g a * elementarySymmetric s g m := by
  unfold elementarySymmetric
  rw [sum_powerset_insert ha, mul_sum]
  congr 1
  refine sum_congr rfl fun t ht => ?_
  rw [card_insert_of_subset ha ht, prod_insert_of_subset ha ht]
  by_cases h : t.card = m
  · rw [ite_eq_left (by omega), ite_eq_left h]
  · rw [ite_eq_right (by omega), ite_eq_right h, mul_zero]

theorem elementarySymmetric_nonneg (h0 : ∀ i ∈ s, 0 ≤ g i) (m : ℕ) :
    0 ≤ elementarySymmetric s g m :=
  sum_nonneg fun t ht => by
    split
    · exact prod_nonneg fun i hi => h0 i (mem_powerset.mp ht hi)
    · exact le_rfl

theorem bonferroni (h0 : ∀ i ∈ s, 0 ≤ g i) (h1 : ∀ i ∈ s, g i ≤ 1) (k : ℕ) :
    0 ≤ (-1)^k * (bonferroniSum s g k - ∏ i ∈ s, (1 - g i)) ∧
      (-1)^k * (bonferroniSum s g k - ∏ i ∈ s, (1 - g i)) ≤ elementarySymmetric s g (k+1) := by
  induction s using Finset.induction_on generalizing k with
  | empty => simp [bonferroniSum_empty, elementarySymmetric_empty]
  | insert a s ha ih =>
    have h0' : ∀ i ∈ s, 0 ≤ g i := fun i hi => h0 i (mem_insert_of_mem hi)
    have h1' : ∀ i ∈ s, g i ≤ 1 := fun i hi => h1 i (mem_insert_of_mem hi)
    have ga0 := h0 a (mem_insert_self a s)
    have ga1 := h1 a (mem_insert_self a s)
    have ih' := ih h0' h1'
    rw [prod_insert ha]
    rcases k with _|k
    · have P0 : 0 ≤ ∏ i ∈ s, (1 - g i) := prod_nonneg fun i hi => by linarith [h1' i hi]
      have P1 : ∏ i ∈ s, (1 - g i) ≤ 1 :=
        prod_le_one₀ (fun i hi => by linarith [h1' i hi]) (fun i hi => by linarith [h0' i hi])
      have e := ih' 0
      rw [bonferroniSum_zero] at e ⊢
      rw [show (0:ℕ)+1 = 0+1 from rfl, elementarySymmetric_insert ha 0,
        elementarySymmetric_zero]
      simp only [pow_zero, one_mul] at e ⊢
      have q1 := mul_nonneg ga0 P0
      have q2 := mul_nonneg ga0 (sub_nonneg.mpr P1)
      constructor <;> nlinarith [e.1, e.2, q1, q2]
    · rw [bonferroniSum_insert ha, elementarySymmetric_insert ha (k+1)]
      obtain ⟨l1, u1⟩ := ih' (k+1)
      obtain ⟨l0, u0⟩ := ih' k
      have eq : (-1:ℝ)^(k+1) * (bonferroniSum s g (k+1) - g a * bonferroniSum s g k -
          (1 - g a) * ∏ i ∈ s, (1 - g i)) =
          (-1)^(k+1) * (bonferroniSum s g (k+1) - ∏ i ∈ s, (1 - g i)) +
            g a * ((-1)^k * (bonferroniSum s g k - ∏ i ∈ s, (1 - g i))) := by
        rw [pow_succ]
        ring
      rw [eq]
      constructor
      · exact add_nonneg l1 (mul_nonneg ga0 l0)
      · exact add_le_add u1 (mul_le_mul_of_nonneg_left u0 ga0)

theorem bonferroniSum_le (h0 : ∀ i ∈ s, 0 ≤ g i) (h1 : ∀ i ∈ s, g i ≤ 1) {k : ℕ}
    (even : Even k) :
    bonferroniSum s g k ≤ ∏ i ∈ s, (1 - g i) + elementarySymmetric s g (k+1) := by
  have := (bonferroni h0 h1 k).2
  rw [even.neg_one_pow, one_mul] at this
  linarith

theorem prod_le_bonferroniSum (h0 : ∀ i ∈ s, 0 ≤ g i) (h1 : ∀ i ∈ s, g i ≤ 1) {k : ℕ}
    (even : Even k) :
    ∏ i ∈ s, (1 - g i) ≤ bonferroniSum s g k := by
  have := (bonferroni h0 h1 k).1
  rw [even.neg_one_pow, one_mul] at this
  linarith

theorem pow_add_ge (S x : ℝ) (hS : 0 ≤ S) (hx : 0 ≤ x) (m : ℕ) :
    S^(m+1) + (m+1)*x*S^m ≤ (S+x)^(m+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have p1 := pow_nonneg hS m
    have key : (S+x)^(m+1+1) - (S^(m+1+1) + ((m+1:ℕ)+1:ℝ)*x*S^(m+1)) =
        (S+x)*((S+x)^(m+1) - (S^(m+1) + (m+1)*x*S^m)) + (m+1)*x^2*S^m := by
      push_cast
      ring
    have a := mul_nonneg (add_nonneg hS hx) (sub_nonneg.mpr ih)
    have c : 0 ≤ ((m:ℝ)+1)*x^2*S^m := by positivity
    push_cast at key ⊢
    linarith

theorem elementarySymmetric_le (h0 : ∀ i ∈ s, 0 ≤ g i) (m : ℕ) :
    (m.factorial:ℝ) * elementarySymmetric s g m ≤ (∑ i ∈ s, g i)^m := by
  induction s using Finset.induction_on generalizing m with
  | empty =>
    rcases m with _|m
    · simp [elementarySymmetric_zero]
    · simp [elementarySymmetric_empty]
  | insert a s ha ih =>
    have h0' : ∀ i ∈ s, 0 ≤ g i := fun i hi => h0 i (mem_insert_of_mem hi)
    have ga0 := h0 a (mem_insert_self a s)
    have S0 : 0 ≤ ∑ i ∈ s, g i := sum_nonneg h0'
    rw [sum_insert ha]
    rcases m with _|m
    · simp [elementarySymmetric_zero]
    rw [elementarySymmetric_insert ha m]
    have i1 := ih h0' (m+1)
    have i0 := ih h0' m
    have fac : ((m+1).factorial:ℝ) = ((m:ℝ)+1)*(m.factorial:ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have big := pow_add_ge (∑ i ∈ s, g i) (g a) S0 ga0 m
    have t := mul_le_mul_of_nonneg_left i0 (mul_nonneg (by positivity : (0:ℝ) ≤ m+1) ga0)
    rw [fac] at i1 ⊢
    rw [add_comm (g a)]
    linarith

theorem bonferroniSum_le_exp (h0 : ∀ i ∈ s, 0 ≤ g i) (h1 : ∀ i ∈ s, g i ≤ 1) {k : ℕ}
    (even : Even k) :
    bonferroniSum s g k ≤
      Real.exp (-∑ i ∈ s, g i) + (∑ i ∈ s, g i)^(k+1) / ((k+1).factorial:ℝ) := by
  refine (bonferroniSum_le h0 h1 even).trans (add_le_add ?_ ?_)
  · calc ∏ i ∈ s, (1 - g i) ≤ ∏ i ∈ s, Real.exp (-g i) :=
          prod_le_prod₀ (fun i hi => by linarith [h1 i hi]) fun i _ => by
            linarith [Real.add_one_le_exp (-g i)]
      _ = Real.exp (-∑ i ∈ s, g i) := by rw [← sum_neg_distrib, Real.exp_sum]
  · rw [le_div_iff₀ (by positivity), mul_comm]
    exact elementarySymmetric_le h0 (k+1)

end
end B0141
