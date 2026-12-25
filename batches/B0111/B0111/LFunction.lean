module

public import B0111.Statements.Main
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

@[expose] public section

noncomputable section

namespace B0111

open Complex
open scoped ComplexConjugate

variable {q : ℕ}

theorem natCast_cpow_mul_cpow (hq : 0 < q) (a b : ℂ) :
    (q : ℂ) ^ a * (q : ℂ) ^ b = (q : ℂ) ^ (a + b) :=
  (cpow_add _ _ (by exact_mod_cast hq.ne')).symm

theorem cpow_mul_lFunction (hq : 0 < q) (s : ℂ) :
    (q : ℂ) ^ s * ((1 - (q : ℂ) ^ (3 / 4 - s)) * (1 - (q : ℂ) ^ (1 / 4 - s))) =
      (q : ℂ) ^ s - (q : ℂ) ^ (3 / 4 : ℂ) - (q : ℂ) ^ (1 / 4 : ℂ) + (q : ℂ) ^ (1 - s) := by
  have e1 : (q : ℂ) ^ s * (q : ℂ) ^ (3 / 4 - s) = (q : ℂ) ^ (3 / 4 : ℂ) := by
    rw [natCast_cpow_mul_cpow hq]
    ring_nf
  have e2 : (q : ℂ) ^ s * (q : ℂ) ^ (1 / 4 - s) = (q : ℂ) ^ (1 / 4 : ℂ) := by
    rw [natCast_cpow_mul_cpow hq]
    ring_nf
  have e3 : (q : ℂ) ^ s * (q : ℂ) ^ (3 / 4 - s) * (q : ℂ) ^ (1 / 4 - s) =
      (q : ℂ) ^ (1 - s) := by
    rw [e1, natCast_cpow_mul_cpow hq]
    ring_nf
  linear_combination -e1 - e2 + e3

theorem lFunction_functional_equation (hq : 0 < q) (s : ℂ) :
    (q : ℂ) ^ s * ((1 - (q : ℂ) ^ (3 / 4 - s)) * (1 - (q : ℂ) ^ (1 / 4 - s))) =
      (q : ℂ) ^ (1 - s) *
        ((1 - (q : ℂ) ^ (3 / 4 - (1 - s))) * (1 - (q : ℂ) ^ (1 / 4 - (1 - s)))) := by
  rw [cpow_mul_lFunction hq, cpow_mul_lFunction hq, sub_sub_cancel]
  ring

theorem lFunction_differentiable (hq : 0 < q) :
    Differentiable ℂ fun s : ℂ => (1 - (q : ℂ) ^ (3 / 4 - s)) * (1 - (q : ℂ) ^ (1 / 4 - s)) := by
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have h : ∀ c : ℂ, Differentiable ℂ fun s : ℂ => (q : ℂ) ^ (c - s) := fun c =>
    ((differentiable_const c).sub differentiable_id).const_cpow (Or.inl hq0)
  exact ((differentiable_const 1).sub (h _)).mul ((differentiable_const 1).sub (h _))

theorem natCast_cpow_conj (w : ℂ) : (q : ℂ) ^ conj w = conj ((q : ℂ) ^ w) := by
  have harg : (q : ℂ).arg ≠ Real.pi := by
    rw [← ofReal_natCast, arg_ofReal_of_nonneg (Nat.cast_nonneg q)]
    exact Real.pi_ne_zero.symm
  rw [cpow_conj _ _ harg, Complex.conj_natCast]

theorem lFunction_conj (s : ℂ) :
    (1 - (q : ℂ) ^ (3 / 4 - conj s)) * (1 - (q : ℂ) ^ (1 / 4 - conj s)) =
      conj ((1 - (q : ℂ) ^ (3 / 4 - s)) * (1 - (q : ℂ) ^ (1 / 4 - s))) := by
  have e : ∀ c : ℂ, conj c = c → (q : ℂ) ^ (c - conj s) = conj ((q : ℂ) ^ (c - s)) :=
    fun c hc => by rw [← natCast_cpow_conj, map_sub, hc]
  have h3 : conj (3 / 4 : ℂ) = 3 / 4 := by rw [map_div₀, Complex.conj_ofNat, Complex.conj_ofNat]
  have h1 : conj (1 / 4 : ℂ) = 1 / 4 := by rw [map_div₀, map_one, Complex.conj_ofNat]
  rw [e _ h3, e _ h1, map_mul, map_sub, map_sub, map_one]

theorem natCast_cpow_eq_one_iff (hq : 1 < q) (w : ℂ) :
    (q : ℂ) ^ w = 1 ↔ ∃ k : ℤ, w = 2 * Real.pi * I * k / Real.log q := by
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have hlog : (Real.log q : ℂ) ≠ 0 := by
    have : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq)
    exact_mod_cast this.ne'
  have hl : log (q : ℂ) = (Real.log q : ℂ) := by
    rw [← ofReal_natCast, ← ofReal_log (Nat.cast_nonneg q)]
  rw [cpow_def_of_ne_zero hq0, Complex.exp_eq_one_iff, hl]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    field_simp
    linear_combination hn
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [hk]
    field_simp

theorem lFunction_eq_zero_iff (hq : 1 < q) (s : ℂ) :
    (1 - (q : ℂ) ^ (3 / 4 - s)) * (1 - (q : ℂ) ^ (1 / 4 - s)) = 0 ↔
      ∃ k : ℤ, s = 3 / 4 + 2 * Real.pi * I * k / Real.log q ∨
        s = 1 / 4 + 2 * Real.pi * I * k / Real.log q := by
  rw [mul_eq_zero, sub_eq_zero, sub_eq_zero, eq_comm, eq_comm (a := (1 : ℂ)),
    natCast_cpow_eq_one_iff hq, natCast_cpow_eq_one_iff hq]
  constructor
  · rintro (⟨k, hk⟩ | ⟨k, hk⟩)
    · refine ⟨-k, Or.inl ?_⟩
      rw [Int.cast_neg]
      linear_combination -hk
    · refine ⟨-k, Or.inr ?_⟩
      rw [Int.cast_neg]
      linear_combination -hk
  · rintro ⟨k, hk | hk⟩
    · refine Or.inl ⟨-k, ?_⟩
      rw [Int.cast_neg]
      linear_combination -hk
    · refine Or.inr ⟨-k, ?_⟩
      rw [Int.cast_neg]
      linear_combination -hk

theorem natCast_cpow_sub (hq : 0 < q) (c : ℝ) (s : ℂ) :
    (q : ℂ) ^ ((c : ℂ) - s) = (((q : ℝ) ^ c : ℝ) : ℂ) * (q : ℂ) ^ (-s) := by
  rw [sub_eq_add_neg, cpow_add _ _ (by exact_mod_cast hq.ne'), ofReal_cpow (Nat.cast_nonneg q),
    ofReal_natCast]

end B0111
