module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

namespace B0156

open Finset

variable {h : ℕ} {p e : ℕ → ℝ} {κ : ℝ}

lemma sq_sub_ge_of_pos {a b t : ℝ} (ht : 0 < t) :
    a ^ 2 * (1 - t) + b ^ 2 * (1 - 1 / t) ≤ (a - b) ^ 2 := by
  have h1 : 0 ≤ (t * a - b) ^ 2 / t := div_nonneg (sq_nonneg _) ht.le
  have h2 : (a - b) ^ 2 - (a ^ 2 * (1 - t) + b ^ 2 * (1 - 1 / t)) = (t * a - b) ^ 2 / t := by
    field_simp
    ring
  linarith

lemma flux_term_le (G : ℕ → ℝ) (hp : ∀ j < h + 1, 0 < p j) (he : ∀ m < h, 0 < e (m + 1))
    (he0 : e 0 = 0) (heh : e (h + 1) = 0) (hG0 : G 0 = 0) (hGh : G (h + 1) = 0)
    {j : ℕ} (hj : j < h + 1) :
    (G j ^ 2 * (1 - e (j + 1) / e j) + G (j + 1) ^ 2 * (1 - e j / e (j + 1))) / p j ≤
      (G j - G (j + 1)) ^ 2 / p j := by
  refine (div_le_div_iff_of_pos_right (hp j hj)).mpr ?_
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [hG0, he0]
    simp
  rcases (Nat.lt_succ_iff.mp hj).lt_or_eq with hjh | rfl
  · have h1 : 0 < e j := by
      obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
      exact he m (by omega)
    have h2 : 0 < e (j + 1) := he j hjh
    have := sq_sub_ge_of_pos (a := G j) (b := G (j + 1)) (div_pos h2 h1)
    rwa [one_div_div] at this
  · rw [hGh, heh]
    simp

theorem flux_bound (G : ℕ → ℝ) (hp : ∀ j < h + 1, 0 < p j) (he : ∀ m < h, 0 < e (m + 1))
    (he0 : e 0 = 0) (heh : e (h + 1) = 0)
    (hcurv : ∀ m < h, κ ≤ e (m + 1) / p (m + 1) - e (m + 1 + 1) / p (m + 1) +
      e (m + 1) / p m - e m / p m)
    (hG0 : G 0 = 0) (hGh : G (h + 1) = 0) :
    κ * ∑ m ∈ range h, G (m + 1) ^ 2 / e (m + 1) ≤
      ∑ j ∈ range (h + 1), (G j - G (j + 1)) ^ 2 / p j := by
  have h1 := sum_le_sum fun j hj => flux_term_le G hp he he0 heh hG0 hGh (mem_range.mp hj)
  refine le_trans ?_ h1
  have A1 : ∑ j ∈ range (h + 1), G j ^ 2 * (1 - e (j + 1) / e j) / p j =
      ∑ m ∈ range h, G (m + 1) ^ 2 * (1 - e (m + 1 + 1) / e (m + 1)) / p (m + 1) := by
    rw [sum_range_succ', hG0]
    simp
  have A2 : ∑ j ∈ range (h + 1), G (j + 1) ^ 2 * (1 - e j / e (j + 1)) / p j =
      ∑ m ∈ range h, G (m + 1) ^ 2 * (1 - e m / e (m + 1)) / p m := by
    rw [sum_range_succ, hGh]
    simp
  have A3 : ∑ j ∈ range (h + 1), (G j ^ 2 * (1 - e (j + 1) / e j) +
      G (j + 1) ^ 2 * (1 - e j / e (j + 1))) / p j =
      ∑ j ∈ range (h + 1), G j ^ 2 * (1 - e (j + 1) / e j) / p j +
        ∑ j ∈ range (h + 1), G (j + 1) ^ 2 * (1 - e j / e (j + 1)) / p j := by
    rw [← sum_add_distrib]
    simp only [add_div]
  rw [A3, A1, A2, ← sum_add_distrib, mul_sum]
  refine sum_le_sum fun m hm => ?_
  have hm' := mem_range.mp hm
  have hem := he m hm'
  have hp1 := hp (m + 1) (by omega)
  have hp0 := hp m (by omega)
  have hem' := hem.ne'
  have hp1' := hp1.ne'
  have hp0' := hp0.ne'
  have key : G (m + 1) ^ 2 * (1 - e (m + 1 + 1) / e (m + 1)) / p (m + 1) +
      G (m + 1) ^ 2 * (1 - e m / e (m + 1)) / p m = G (m + 1) ^ 2 / e (m + 1) *
      (e (m + 1) / p (m + 1) - e (m + 1 + 1) / p (m + 1) + e (m + 1) / p m - e m / p m) := by
    field_simp
    ring
  rw [key]
  have := mul_le_mul_of_nonneg_left (hcurv m hm') (div_nonneg (sq_nonneg (G (m + 1))) hem.le)
  linarith

theorem poincare_real (hp : ∀ j < h + 1, 0 < p j) (he : ∀ m < h, 0 < e (m + 1))
    (he0 : e 0 = 0) (heh : e (h + 1) = 0) (hκ : 0 ≤ κ)
    (hcurv : ∀ m < h, κ ≤ e (m + 1) / p (m + 1) - e (m + 1 + 1) / p (m + 1) +
      e (m + 1) / p m - e m / p m)
    (f : ℕ → ℝ) (hf : ∑ j ∈ range (h + 1), p j * f j = 0) :
    κ * ∑ j ∈ range (h + 1), p j * f j ^ 2 ≤
      ∑ m ∈ range h, e (m + 1) * (f (m + 1) - f m) ^ 2 := by
  set G : ℕ → ℝ := fun m => -∑ i ∈ range m, p i * f i with hG
  have hG0 : G 0 = 0 := by simp [hG]
  have hGh : G (h + 1) = 0 := by simp [hG, hf]
  have hstep : ∀ j, p j * f j = G j - G (j + 1) := fun j => by
    simp only [hG, sum_range_succ]
    ring
  have hS1 : ∑ j ∈ range (h + 1), p j * f j ^ 2 =
      ∑ j ∈ range (h + 1), (G j - G (j + 1)) ^ 2 / p j := sum_congr rfl fun j hj => by
    have hpj := (hp j (mem_range.mp hj)).ne'
    rw [← hstep]
    field_simp
  have hS2 : ∑ j ∈ range (h + 1), p j * f j ^ 2 =
      ∑ m ∈ range h, G (m + 1) * (f (m + 1) - f m) := by
    have h3 : ∑ j ∈ range (h + 1), p j * f j ^ 2 =
        ∑ j ∈ range (h + 1), (f j * G j - f j * G (j + 1)) := sum_congr rfl fun j _ => by
      rw [← mul_sub, ← hstep]
      ring
    rw [h3, sum_sub_distrib, sum_range_succ' (fun j => f j * G j),
      sum_range_succ (fun j => f j * G (j + 1)), hG0, hGh, mul_zero, mul_zero, add_zero,
      add_zero, ← sum_sub_distrib]
    exact sum_congr rfl fun m _ => by ring
  have hF := flux_bound G hp he he0 heh hcurv hG0 hGh
  rw [← hS1] at hF
  have hCS : (∑ j ∈ range (h + 1), p j * f j ^ 2) ^ 2 ≤
      (∑ m ∈ range h, G (m + 1) ^ 2 / e (m + 1)) *
        ∑ m ∈ range h, e (m + 1) * (f (m + 1) - f m) ^ 2 := by
    have e1 : ∀ m ∈ range h, G (m + 1) * (f (m + 1) - f m) =
        (G (m + 1) / Real.sqrt (e (m + 1))) * (Real.sqrt (e (m + 1)) * (f (m + 1) - f m)) :=
      fun m hm => by
        have := (Real.sqrt_pos.mpr (he m (mem_range.mp hm))).ne'
        field_simp
    have e2 : ∀ m ∈ range h, (G (m + 1) / Real.sqrt (e (m + 1))) ^ 2 =
        G (m + 1) ^ 2 / e (m + 1) := fun m hm => by
      rw [div_pow, Real.sq_sqrt (he m (mem_range.mp hm)).le]
    have e3 : ∀ m ∈ range h, (Real.sqrt (e (m + 1)) * (f (m + 1) - f m)) ^ 2 =
        e (m + 1) * (f (m + 1) - f m) ^ 2 := fun m hm => by
      rw [mul_pow, Real.sq_sqrt (he m (mem_range.mp hm)).le]
    rw [hS2, sum_congr rfl e1, ← sum_congr rfl e2, ← sum_congr rfl e3]
    exact sum_mul_sq_le_sq_mul_sq _ _ _
  have hE0 : 0 ≤ ∑ m ∈ range h, e (m + 1) * (f (m + 1) - f m) ^ 2 :=
    sum_nonneg fun m hm => mul_nonneg (he m (mem_range.mp hm)).le (sq_nonneg _)
  have hS0 : 0 ≤ ∑ j ∈ range (h + 1), p j * f j ^ 2 :=
    sum_nonneg fun j hj => mul_nonneg (hp j (mem_range.mp hj)).le (sq_nonneg _)
  set S := ∑ j ∈ range (h + 1), p j * f j ^ 2
  set E := ∑ m ∈ range h, e (m + 1) * (f (m + 1) - f m) ^ 2
  set T := ∑ m ∈ range h, G (m + 1) ^ 2 / e (m + 1)
  have h4 : κ * S ^ 2 ≤ S * E := by
    calc κ * S ^ 2 ≤ κ * (T * E) := mul_le_mul_of_nonneg_left hCS hκ
      _ = (κ * T) * E := by ring
      _ ≤ S * E := mul_le_mul_of_nonneg_right hF hE0
  rcases hS0.eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]
    exact hE0
  · have h5 : S * (κ * S) ≤ S * E := by nlinarith
    exact le_of_mul_le_mul_left h5 hpos

theorem poincare_complex (hp : ∀ j < h + 1, 0 < p j) (he : ∀ m < h, 0 < e (m + 1))
    (he0 : e 0 = 0) (heh : e (h + 1) = 0) (hκ : 0 ≤ κ)
    (hcurv : ∀ m < h, κ ≤ e (m + 1) / p (m + 1) - e (m + 1 + 1) / p (m + 1) +
      e (m + 1) / p m - e m / p m)
    (f : ℕ → ℂ) (hf : ∑ j ∈ range (h + 1), (p j : ℂ) * f j = 0) :
    κ * ∑ j ∈ range (h + 1), p j * Complex.normSq (f j) ≤
      ∑ m ∈ range h, e (m + 1) * Complex.normSq (f (m + 1) - f m) := by
  have hre : ∑ j ∈ range (h + 1), p j * (f j).re = 0 := by
    have := congrArg Complex.re hf
    simpa [Complex.re_sum] using this
  have him : ∑ j ∈ range (h + 1), p j * (f j).im = 0 := by
    have := congrArg Complex.im hf
    simpa [Complex.im_sum] using this
  have h1 := poincare_real hp he he0 heh hκ hcurv (fun j => (f j).re) hre
  have h2 := poincare_real hp he he0 heh hκ hcurv (fun j => (f j).im) him
  have L : ∑ j ∈ range (h + 1), p j * Complex.normSq (f j) =
      ∑ j ∈ range (h + 1), p j * (f j).re ^ 2 + ∑ j ∈ range (h + 1), p j * (f j).im ^ 2 := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j _ => by
      rw [Complex.normSq_apply]
      ring
  have R : ∑ m ∈ range h, e (m + 1) * Complex.normSq (f (m + 1) - f m) =
      ∑ m ∈ range h, e (m + 1) * ((f (m + 1)).re - (f m).re) ^ 2 +
        ∑ m ∈ range h, e (m + 1) * ((f (m + 1)).im - (f m).im) ^ 2 := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun m _ => by
      rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
      ring
  rw [L, R]
  linarith

end B0156
