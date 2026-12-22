module

public import B0018.DivisorWeights
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0018
open Finset Nat ArithmeticFunction
open scoped ArithmeticFunction.Moebius

abbrev Pair := ℕ × ℕ
def rows (D : ℕ) := Icc 1 D ×ˢ Icc 1 D
def value (D : ℕ) (u : Pair) : ℚ := coef D u.1 * coef D u.2
def period (u : Pair) := Nat.lcm u.1 u.2

def mean (D : ℕ) := ∑ u ∈ rows D, value D u / (period u : ℚ)

variable {D d e : ℕ} {u : Pair}

theorem period_bounds (hu : u ∈ rows D) : 0 < period u ∧ period u ≤ D^2 := by
  obtain ⟨hd, he⟩ := mem_product.mp hu
  obtain ⟨a, b⟩ := mem_Icc.mp hd
  obtain ⟨c, f⟩ := mem_Icc.mp he
  rw [period, sq]
  exact ⟨Nat.lcm_pos a c, (Nat.lcm_le_mul a c).trans (Nat.mul_le_mul b f)⟩

theorem variation (D : ℕ) :
    ∑ u ∈ rows D, |value D u| ≤ (D:ℚ)^4 := by
  have one (u : Pair) (_ : u ∈ rows D) : |value D u| ≤ (D:ℚ)^2 := by
    rw [value, abs_mul, sq]
    exact mul_le_mul (coef_bound D _) (coef_bound D _) (abs_nonneg _) (Nat.cast_nonneg _)
  apply (sum_le_sum one).trans
  rw [sum_const, nsmul_eq_mul, rows, card_product]
  simp
  ring_nf
  exact le_rfl

private def layer (D k d : ℕ) : ℚ := if k ∣ d then coef D d / (d:ℚ) else 0

private theorem overlap (hd : d ∈ Icc 1 D) (he : e ∈ Icc 1 D) :
    value D (d, e) / (period (d, e) : ℚ) =
      ∑ k ∈ Icc 1 D, (k.totient : ℚ) * layer D k d * layer D k e := by
  have pd := (mem_Icc.mp hd).1
  have pe := (mem_Icc.mp he).1
  have pos := Nat.gcd_pos_of_pos_left e pd
  have keep : (Icc 1 D).filter (fun k => k ∣ d ∧ k ∣ e) = (d.gcd e).divisors := by
    ext k
    rw [mem_filter, mem_divisors, ← Nat.dvd_gcd_iff]
    exact ⟨fun h => ⟨h.2, pos.ne'⟩, fun h => ⟨mem_Icc.mpr
      ⟨Nat.pos_of_dvd_of_pos h.1 pos, (Nat.le_of_dvd pd (h.1.trans (Nat.gcd_dvd_left d e))).trans
        (mem_Icc.mp hd).2⟩, h.1⟩⟩
  have act (k) : (k.totient : ℚ) * layer D k d * layer D k e =
      if k ∣ d ∧ k ∣ e then (k.totient : ℚ) * (coef D d/d) * (coef D e/e) else 0 := by
    by_cases a : k ∣ d <;> by_cases b : k ∣ e <;> simp [layer, a, b]
  rw [sum_congr rfl (fun k _ => act k), ← sum_filter, keep, ← sum_mul, ← sum_mul, ← Nat.cast_sum,
    Nat.sum_totient]
  have dp : (0:ℚ) < d := by exact_mod_cast pd
  have ep : (0:ℚ) < e := by exact_mod_cast pe
  have lp : (0:ℚ) < Nat.lcm d e := by exact_mod_cast Nat.lcm_pos pd pe
  have prod : (d.gcd e : ℚ) * Nat.lcm d e = (d:ℚ)*e := by exact_mod_cast Nat.gcd_mul_lcm d e
  change coef D d * coef D e / (Nat.lcm d e : ℚ) = _
  field_simp
  linear_combination -coef D d * coef D e * prod

theorem mean_eq (D : ℕ) :
    mean D = ∑ k ∈ Icc 1 D, (k.totient : ℚ) * ((μ k : ℚ) / k)^2 := by
  unfold mean rows
  rw [sum_product]
  calc
    _ = ∑ d ∈ Icc 1 D, ∑ e ∈ Icc 1 D, ∑ k ∈ Icc 1 D,
        (k.totient : ℚ) * layer D k d * layer D k e :=
      sum_congr rfl fun _ hd => sum_congr rfl fun _ he => overlap hd he
    _ = ∑ k ∈ Icc 1 D, ∑ d ∈ Icc 1 D, ∑ e ∈ Icc 1 D,
        (k.totient : ℚ) * layer D k d * layer D k e := by
      conv_lhs => arg 2; ext d; rw [sum_comm]
      rw [sum_comm]
    _ = _ := by
      apply sum_congr rfl
      intro k hk
      rw [← multiples hk, sq, ← mul_assoc]
      simp only [← mul_sum, ← sum_mul, layer]

theorem mean_bounds (D : ℕ) : 0 ≤ mean D ∧ mean D ≤ squarefreeHarmonic D := by
  rw [mean_eq]
  constructor
  · exact sum_nonneg fun k _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  apply sum_le_sum
  intro k hk
  have pos : (0:ℚ) < k := by exact_mod_cast (mem_Icc.mp hk).1
  have le : (k.totient : ℚ) ≤ k := by exact_mod_cast Nat.totient_le k
  apply (mul_le_mul_of_nonneg_right le (sq_nonneg _)).trans
  exact le_of_eq (by field_simp)

end B0018
