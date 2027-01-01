module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace B0198.Arithmetic

def PowerSaving (n : ℕ) (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 1 ≤ Y →
    |f Y - a * Y| ≤ C * Y ^ (1 - 1 / (n : ℝ))

variable {n : ℕ} {f g : ℝ → ℝ} {a b : ℝ}

theorem powerSaving_of_div (h : ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 1 ≤ Y →
    |f Y / Y - a| ≤ C / Y ^ (1 / (n : ℝ))) : PowerSaving n f a := by
  obtain ⟨C, hc, he⟩ := h
  refine ⟨C, hc, fun Y hy => ?_⟩
  have hp := one_pos.trans_le hy
  have hl := he Y hy
  rw [div_sub' hp.ne', mul_comm Y a, abs_div, abs_of_pos hp, div_le_iff₀ hp] at hl
  rwa [Real.rpow_sub hp, Real.rpow_one, ← mul_div_assoc, mul_div_right_comm]

theorem PowerSaving.scale (h : PowerSaving n f a) (hb : 1 ≤ b) :
    PowerSaving n (fun Y => f (Y * b)) (a * b) := by
  obtain ⟨C, hc, he⟩ := h
  have hp := one_pos.trans_le hb
  refine ⟨C * b ^ (1 - 1 / (n : ℝ)), by positivity, fun Y hy => ?_⟩
  have hl := he (Y * b) (one_le_mul_of_one_le_of_one_le hy hb)
  rw [Real.mul_rpow (one_pos.trans_le hy).le hp.le, mul_comm (Y ^ _), ← mul_assoc C,
    ← mul_assoc a, mul_right_comm a] at hl
  exact hl

theorem PowerSaving.div (h : PowerSaving n f a) (hb : 0 < b)
    (he : ∀ Y, 1 ≤ Y → g Y * b = f Y) : PowerSaving n g (a / b) := by
  obtain ⟨C, hc, hl⟩ := h
  refine ⟨C / b, div_pos hc hb, fun Y hy => ?_⟩
  have hh := div_le_div_of_nonneg_right (hl Y hy) hb.le
  rwa [← he Y hy, ← abs_of_pos hb, ← abs_div, abs_of_pos hb, sub_div,
    mul_div_cancel_right₀ _ hb.ne', mul_div_right_comm, mul_div_right_comm C] at hh

theorem powerSaving_sum {ι : Type*} [Fintype ι] {F : ι → ℝ → ℝ}
    (h : ∀ i, PowerSaving n (F i) a) :
    PowerSaving n (fun Y => ∑ i, F i Y) (Fintype.card ι * a) := by
  unfold PowerSaving at h
  choose C hc he using h
  refine ⟨(∑ i, C i) + 1,
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ => (hc i).le) one_pos, fun Y hy => ?_⟩
  have hp := one_pos.trans_le hy
  have ht := (Finset.abs_sum_le_sum_abs (fun i => F i Y - a * Y) Finset.univ).trans
    (Finset.sum_le_sum fun i _ => he i Y hy)
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    ← mul_assoc, ← Finset.sum_mul] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (by positivity))

end B0198.Arithmetic
