module

public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Data.Nat.Totient
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0018
open Finset Nat ArithmeticFunction
open scoped ArithmeticFunction.Moebius

def squarefreeHarmonic (D : ℕ) : ℚ := ∑ t ∈ Icc 1 D, (μ t : ℚ)^2 / t

def coefTerm (d t : ℕ) : ℚ :=
  if d ∣ t then (μ (t/d) : ℚ) * (μ t : ℚ) / t else 0

def coef (D d : ℕ) : ℚ := d * ∑ t ∈ Icc 1 D, coefTerm d t

variable {D k d t : ℕ}

theorem coef_one (D : ℕ) : coef D 1 = squarefreeHarmonic D := by
  simp [coef, squarefreeHarmonic, coefTerm, sq]

theorem coef_bound (D d : ℕ) : |coef D d| ≤ D := by
  unfold coef
  rw [mul_sum]
  have one (t) (ht : t ∈ Icc 1 D) : |(d:ℚ) * coefTerm d t| ≤ 1 := by
    have pos : (0:ℚ) < t := by exact_mod_cast (mem_Icc.mp ht).1
    unfold coefTerm
    split
    · rename_i dv
      rw [← mul_div_assoc, abs_div, abs_of_pos pos, div_le_iff₀ pos, one_mul, abs_mul,
        Nat.abs_cast, abs_mul]
      have h := mul_le_mul (show |(μ (t/d) : ℚ)| ≤ 1 by exact_mod_cast abs_moebius_le_one)
        (show |(μ t : ℚ)| ≤ 1 by exact_mod_cast abs_moebius_le_one) (abs_nonneg _) zero_le_one
      rw [one_mul] at h
      exact (mul_le_of_le_one_right (Nat.cast_nonneg _) h).trans
        (by exact_mod_cast Nat.le_of_dvd (mem_Icc.mp ht).1 dv)
    simp
  exact (abs_sum_le_sum_abs ..).trans ((sum_le_sum one).trans (by simp))

private theorem invert (k : ℕ) (ht : t ∈ Icc 1 D) :
    (∑ d ∈ Icc 1 D, if k ∣ d then coefTerm d t else 0) =
      if t = k then (μ t : ℚ)/t else 0 := by
  have pos := (mem_Icc.mp ht).1
  let f (n : ℕ) : ℚ := if n = k then 1 else 0
  let g (n : ℕ) : ℚ := if k ∣ n then 1 else 0
  have identity (n) (hn : 0 < n) : ∑ i ∈ n.divisors, f i = g n := by
    simp [f, g, mem_divisors, hn.ne']
  have eq := sum_eq_iff_sum_mul_moebius_eq.mp identity t pos
  rw [Nat.sum_divisorsAntidiagonal' (fun a b => (μ a : ℚ) * g b)] at eq
  have sub : t.divisors ⊆ Icc 1 D := by
    intro i hi
    exact mem_Icc.mpr ⟨pos_of_mem_divisors hi,
      (Nat.le_of_dvd pos (dvd_of_mem_divisors hi)).trans (mem_Icc.mp ht).2⟩
  have outside (i) (_ : i ∈ Icc 1 D) (no : i ∉ t.divisors) :
      (if k ∣ i then coefTerm i t else 0) = 0 := by
    simp [coefTerm, show ¬i ∣ t from fun dv => no (mem_divisors.mpr ⟨dv, by omega⟩)]
  rw [← sum_subset sub outside]
  calc
    _ = (∑ i ∈ t.divisors, (μ (t/i) : ℚ)*g i)*((μ t : ℚ)/t) := by
      rw [sum_mul]
      apply sum_congr rfl
      intro i hi
      by_cases dv : k ∣ i <;> simp [g, coefTerm, dvd_of_mem_divisors hi, dv, mul_div_assoc]
    _ = _ := by rw [eq]; simp [f, ite_mul]

theorem multiples (hk : k ∈ Icc 1 D) :
    (∑ d ∈ Icc 1 D, if k ∣ d then coef D d / (d:ℚ) else 0) = (μ k : ℚ) / k := by
  calc
    _ = ∑ d ∈ Icc 1 D, ∑ t ∈ Icc 1 D, if k ∣ d then coefTerm d t else 0 := by
      apply sum_congr rfl
      intro d hd
      have nz : (d:ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt (show 0 < d from (mem_Icc.mp hd).1))
      by_cases dv : k ∣ d <;> simp [dv, coef, nz]
    _ = _ := by
      rw [sum_comm, sum_congr rfl (fun _ ht => invert k ht), sum_ite_eq']
      simp [hk]

end B0018
