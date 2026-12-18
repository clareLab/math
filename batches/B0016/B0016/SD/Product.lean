module

public import B0016.Defs.Distr
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

namespace B0016

open Finset

section Basic

variable {α β : Type} [Fintype α] [Fintype β]

theorem tvd_nonneg (p q : α → ℝ) : 0 ≤ tvd p q := by
  unfold tvd
  positivity

theorem tvd_self (p : α → ℝ) : tvd p p = 0 := by
  simp [tvd]

theorem tvd_comm (p q : α → ℝ) : tvd p q = tvd q p := by
  unfold tvd
  congr 1
  exact sum_congr rfl fun a _ => abs_sub_comm _ _

theorem tvd_triangle (p q r : α → ℝ) : tvd p r ≤ tvd p q + tvd q r := by
  unfold tvd
  have h : ∑ a, |p a - r a| ≤ ∑ a, (|p a - q a| + |q a - r a|) :=
    sum_le_sum fun a _ => abs_sub_le _ _ _
  rw [sum_add_distrib] at h
  linarith

theorem tvd_le_one {p q : α → ℝ} (hp : IsDistr p) (hq : IsDistr q) : tvd p q ≤ 1 := by
  unfold tvd
  have h : ∑ a, |p a - q a| ≤ ∑ a, (p a + q a) := by
    refine sum_le_sum fun a _ => abs_le.2 ⟨?_, ?_⟩
    · linarith [hp.1 a]
    · linarith [hq.1 a]
  rw [sum_add_distrib, hp.2, hq.2] at h
  linarith

theorem tvd_comp_equiv (e : β ≃ α) (p q : α → ℝ) : tvd (p ∘ e) (q ∘ e) = tvd p q := by
  unfold tvd
  congr 1
  exact e.sum_comp fun a => |p a - q a|

theorem fid_comp_equiv (e : β ≃ α) (p q : α → ℝ) : fid (p ∘ e) (q ∘ e) = fid p q := by
  unfold fid
  exact e.sum_comp fun a => √(p a * q a)

theorem fid_nonneg (p q : α → ℝ) : 0 ≤ fid p q := by
  unfold fid
  positivity

theorem fid_le_one {p q : α → ℝ} (hp : IsDistr p) (hq : IsDistr q) : fid p q ≤ 1 := by
  unfold fid
  have h : ∑ a, √(p a * q a) ≤ ∑ a, (p a + q a) / 2 := by
    refine sum_le_sum fun a _ => ?_
    refine Real.sqrt_le_iff.mpr ⟨by linarith [hp.1 a, hq.1 a], ?_⟩
    nlinarith [sq_nonneg (p a - q a)]
  rw [← sum_div, sum_add_distrib, hp.2, hq.2] at h
  linarith

end Basic

section Product

variable {α β : Type} [Fintype α] [Fintype β]

theorem tvd_prodDistr_ge_left {p p' : α → ℝ} {q q' : β → ℝ} (hq : IsDistr q) (hq' : IsDistr q') :
    tvd p p' ≤ tvd (prodDistr p q) (prodDistr p' q') := by
  simp only [tvd, prodDistr, Fintype.sum_prod_type]
  have h : ∑ a, |p a - p' a| ≤ ∑ a, ∑ b, |p a * q b - p' a * q' b| := by
    refine sum_le_sum fun a _ => ?_
    have e : p a - p' a = ∑ b, (p a * q b - p' a * q' b) := by
      rw [sum_sub_distrib, ← mul_sum, ← mul_sum, hq.2, hq'.2, mul_one, mul_one]
    rw [e]
    exact abs_sum_le_sum_abs _ _
  linarith

theorem tvd_prodDistr_ge_right {p p' : α → ℝ} {q q' : β → ℝ} (hp : IsDistr p) (hp' : IsDistr p') :
    tvd q q' ≤ tvd (prodDistr p q) (prodDistr p' q') := by
  simp only [tvd, prodDistr, Fintype.sum_prod_type_right]
  have h : ∑ b, |q b - q' b| ≤ ∑ b, ∑ a, |p a * q b - p' a * q' b| := by
    refine sum_le_sum fun b _ => ?_
    have e : q b - q' b = ∑ a, (p a * q b - p' a * q' b) := by
      rw [sum_sub_distrib, ← sum_mul, ← sum_mul, hp.2, hp'.2, one_mul, one_mul]
    rw [e]
    exact abs_sum_le_sum_abs _ _
  linarith

theorem tvd_prodDistr_ge_max {p p' : α → ℝ} {q q' : β → ℝ} (hp : IsDistr p) (hp' : IsDistr p')
    (hq : IsDistr q) (hq' : IsDistr q') :
    max (tvd p p') (tvd q q') ≤ tvd (prodDistr p q) (prodDistr p' q') :=
  max_le (tvd_prodDistr_ge_left hq hq') (tvd_prodDistr_ge_right hp hp')

theorem tvd_prodDistr_le {p p' : α → ℝ} {q q' : β → ℝ} (hp' : IsDistr p') (hq : IsDistr q) :
    tvd (prodDistr p q) (prodDistr p' q') ≤ tvd p p' + tvd q q' := by
  simp only [tvd, prodDistr, Fintype.sum_prod_type]
  have key : ∀ a b, |p a * q b - p' a * q' b| ≤
      |p a - p' a| * q b + p' a * |q b - q' b| := by
    intro a b
    calc |p a * q b - p' a * q' b| = |(p a - p' a) * q b + p' a * (q b - q' b)| := by
          congr 1
          ring
      _ ≤ |(p a - p' a) * q b| + |p' a * (q b - q' b)| := abs_add_le _ _
      _ = |p a - p' a| * q b + p' a * |q b - q' b| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (hq.1 b), abs_of_nonneg (hp'.1 a)]
  have hsum : ∑ a, ∑ b, (|p a - p' a| * q b + p' a * |q b - q' b|) =
      ∑ a, |p a - p' a| + ∑ b, |q b - q' b| := by
    simp_rw [sum_add_distrib]
    congr 1
    · refine sum_congr rfl fun a _ => ?_
      rw [← mul_sum, hq.2, mul_one]
    · simp_rw [← mul_sum]
      rw [← sum_mul, hp'.2, one_mul]
  have h := sum_le_sum fun a (_ : a ∈ univ) => sum_le_sum fun b (_ : b ∈ univ) => key a b
  rw [hsum] at h
  linarith

theorem fid_prodDistr {p p' : α → ℝ} {q q' : β → ℝ} (hp : IsDistr p) (hp' : IsDistr p') :
    fid (prodDistr p q) (prodDistr p' q') = fid p p' * fid q q' := by
  simp only [fid, prodDistr, Fintype.sum_prod_type]
  rw [Fintype.sum_mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [← Real.sqrt_mul (mul_nonneg (hp.1 a) (hp'.1 a))]
  congr 1
  ring

end Product

section Fidelity

variable {α : Type} [Fintype α]

theorem one_sub_fid_le_tvd {p q : α → ℝ} (hp : IsDistr p) (hq : IsDistr q) :
    1 - fid p q ≤ tvd p q := by
  have key : ∀ a, |p a - q a| / 2 = (p a + q a) / 2 - min (p a) (q a) := by
    intro a
    rcases le_total (p a) (q a) with h | h
    · rw [abs_of_nonpos (by linarith), min_eq_left h]
      ring
    · rw [abs_of_nonneg (by linarith), min_eq_right h]
      ring
  have hmin : ∀ a, min (p a) (q a) ≤ √(p a * q a) := by
    intro a
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    have h0 : 0 ≤ min (p a) (q a) := le_min (hp.1 a) (hq.1 a)
    rw [sq]
    exact mul_le_mul (min_le_left _ _) (min_le_right _ _) h0 (hp.1 a)
  have htvd : tvd p q = ∑ a, ((p a + q a) / 2 - min (p a) (q a)) := by
    unfold tvd
    rw [sum_div]
    exact sum_congr rfl fun a _ => key a
  rw [htvd, sum_sub_distrib, ← sum_div, sum_add_distrib, hp.2, hq.2]
  unfold fid
  have h := sum_le_sum fun a (_ : a ∈ univ) => hmin a
  linarith

theorem tvd_le_sqrt_one_sub_fid_sq {p q : α → ℝ} (hp : IsDistr p) (hq : IsDistr q) :
    tvd p q ≤ √(1 - fid p q ^ 2) := by
  have hF : fid p q = ∑ a, √(p a) * √(q a) :=
    sum_congr rfl fun a _ => Real.sqrt_mul (hp.1 a) _
  have hsq : ∀ a, |√(p a) - √(q a)| ^ 2 = p a + q a - 2 * (√(p a) * √(q a)) := by
    intro a
    have h1 := Real.sq_sqrt (hp.1 a)
    have h2 := Real.sq_sqrt (hq.1 a)
    rw [sq_abs]
    linear_combination h1 + h2
  have hsq' : ∀ a, (√(p a) + √(q a)) ^ 2 = p a + q a + 2 * (√(p a) * √(q a)) := by
    intro a
    have h1 := Real.sq_sqrt (hp.1 a)
    have h2 := Real.sq_sqrt (hq.1 a)
    linear_combination h1 + h2
  have hA : ∑ a, |√(p a) - √(q a)| ^ 2 = 2 - 2 * fid p q := by
    simp_rw [hsq]
    rw [sum_sub_distrib, sum_add_distrib, hp.2, hq.2,
      ← mul_sum, hF]
    ring
  have hB : ∑ a, (√(p a) + √(q a)) ^ 2 = 2 + 2 * fid p q := by
    simp_rw [hsq']
    rw [sum_add_distrib, sum_add_distrib, hp.2, hq.2,
      ← mul_sum, hF]
    ring
  have habs : ∀ a, |p a - q a| = |√(p a) - √(q a)| * (√(p a) + √(q a)) := by
    intro a
    have h1 := Real.sq_sqrt (hp.1 a)
    have h2 := Real.sq_sqrt (hq.1 a)
    have e : p a - q a = (√(p a) - √(q a)) * (√(p a) + √(q a)) := by
      linear_combination h2 - h1
    rw [e, abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  have cs : (∑ a, |√(p a) - √(q a)| * (√(p a) + √(q a))) ^ 2 ≤
      (∑ a, |√(p a) - √(q a)| ^ 2) * ∑ a, (√(p a) + √(q a)) ^ 2 :=
    sum_mul_sq_le_sq_mul_sq _ _ _
  rw [hA, hB] at cs
  have hS : ∑ a, |p a - q a| = ∑ a, |√(p a) - √(q a)| * (√(p a) + √(q a)) :=
    sum_congr rfl fun a _ => habs a
  refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
  unfold tvd
  rw [hS, div_pow]
  have e4 : (2 - 2 * fid p q) * (2 + 2 * fid p q) = 4 * (1 - fid p q ^ 2) := by ring
  have e2 : (2 : ℝ) ^ 2 = 4 := by norm_num
  rw [e2]
  linarith

end Fidelity

end B0016
