module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

namespace B0165

open Finset Classical

noncomputable section

variable {L R : Type} [Fintype L] [Fintype R]

theorem mul_add_mul_le_sqrt (a b c d : ℝ) :
    a * b + c * d ≤ √(a ^ 2 + c ^ 2) * √(b ^ 2 + d ^ 2) := by
  rw [← Real.sqrt_mul (by positivity)]
  exact (le_abs_self _).trans (Real.abs_le_sqrt (by nlinarith [sq_nonneg (a * d - b * c)]))

theorem sum_sq_ite_add (f : L → ℝ) (P : L → Prop) [DecidablePred P] :
    ∑ x, (if P x then f x else 0) ^ 2 + ∑ x, (if P x then 0 else f x) ^ 2 = ∑ x, f x ^ 2 := by
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  split_ifs <;> ring

theorem sum_sq_ite_le (f : L → ℝ) (P : L → Prop) [DecidablePred P] :
    ∑ x, (if P x then f x else 0) ^ 2 ≤ ∑ x, f x ^ 2 := by
  refine sum_le_sum fun x _ => ?_
  split_ifs
  · exact le_rfl
  · nlinarith [sq_nonneg (f x)]

theorem abs_sum_rectangle_le (S : L → R → ℝ) {lam : ℝ}
    (hS : ∀ (f : L → ℝ) (g : R → ℝ),
      |∑ x, ∑ y, S x y * f x * g y| ≤ lam * √(∑ x, f x ^ 2) * √(∑ y, g y ^ 2))
    (hlam : 0 ≤ lam) (f : L → ℝ) (g : R → ℝ) (P : L → Prop) (Q : R → Prop) [DecidablePred P]
    [DecidablePred Q] :
    |∑ x, ∑ y, S x y * (if P x then f x else 0) * (if Q y then g y else 0)| ≤
      lam * √(∑ x, f x ^ 2) * √(∑ y, g y ^ 2) := by
  refine (hS _ _).trans ?_
  have h1 := Real.sqrt_le_sqrt (sum_sq_ite_le f P)
  have h2 := Real.sqrt_le_sqrt (sum_sq_ite_le g Q)
  exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hlam) h2 (Real.sqrt_nonneg _)
    (mul_nonneg hlam (Real.sqrt_nonneg _))

theorem abs_sum_index_lt_le (S : L → R → ℝ) {lam : ℝ}
    (hS : ∀ (f : L → ℝ) (g : R → ℝ),
      |∑ x, ∑ y, S x y * f x * g y| ≤ lam * √(∑ x, f x ^ 2) * √(∑ y, g y ^ 2))
    (hlam : 0 ≤ lam) (h : ℕ) :
    ∀ (i : L → ℕ) (j : R → ℕ), (∀ x, i x ≤ 2 ^ h) → (∀ y, j y ≤ 2 ^ h) →
      ∀ (f : L → ℝ) (g : R → ℝ),
        |∑ x, ∑ y, (if j y < i x then S x y * f x * g y else 0)| ≤
          (h + 1) * lam * √(∑ x, f x ^ 2) * √(∑ y, g y ^ 2) := by
  induction h with
  | zero =>
    intro i j hi hj f g
    have e : ∑ x, ∑ y, (if j y < i x then S x y * f x * g y else 0) =
        ∑ x, ∑ y, S x y * (if i x = 1 then f x else 0) * (if j y = 0 then g y else 0) := by
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      have hx : i x ≤ 1 := by simpa using hi x
      have hy : j y ≤ 1 := by simpa using hj y
      by_cases h1 : i x = 1 <;> by_cases h2 : j y = 0
      · rw [ite_eq_left (show j y < i x by omega), ite_eq_left h1, ite_eq_left h2]
      · rw [ite_eq_right (show ¬ j y < i x by omega), ite_eq_right h2, mul_zero]
      · rw [ite_eq_right (show ¬ j y < i x by omega), ite_eq_right h1, mul_zero, zero_mul]
      · rw [ite_eq_right (show ¬ j y < i x by omega), ite_eq_right h1, mul_zero, zero_mul]
    rw [e, Nat.cast_zero, zero_add, one_mul]
    exact abs_sum_rectangle_le S hS hlam f g (fun x => i x = 1) (fun y => j y = 0)
  | succ h ih =>
    intro i j hi hj f g
    have h2 : (2 : ℕ) ^ (h + 1) = 2 * 2 ^ h := by rw [pow_succ]; ring
    set H : ℕ := 2 ^ h with hH
    let f₁ : L → ℝ := fun x => if i x ≤ H then f x else 0
    let f₂ : L → ℝ := fun x => if i x ≤ H then 0 else f x
    let g₁ : R → ℝ := fun y => if j y < H then g y else 0
    let g₂ : R → ℝ := fun y => if j y < H then 0 else g y
    have e : ∑ x, ∑ y, (if j y < i x then S x y * f x * g y else 0) =
        ∑ x, ∑ y, (if min (j y) H < min (i x) H then S x y * f₁ x * g₁ y else 0) +
        ∑ x, ∑ y, (if j y - H < i x - H then S x y * f₂ x * g₂ y else 0) +
        ∑ x, ∑ y, S x y * f₂ x * g₁ y := by
      rw [← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      rw [← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun y _ => ?_
      have hix : i x ≤ 2 * H := h2 ▸ hi x
      have hjy : j y ≤ 2 * H := h2 ▸ hj y
      simp only [f₁, f₂, g₁, g₂]
      split_ifs <;> first | ring1 | (exfalso; omega)
    rw [e]
    have b1 := ih (fun x => min (i x) H) (fun y => min (j y) H) (fun x => min_le_right _ _)
      (fun y => min_le_right _ _) f₁ g₁
    have b2 := ih (fun x => i x - H) (fun y => j y - H)
      (fun x => by have := h2 ▸ hi x; omega) (fun y => by have := h2 ▸ hj y; omega) f₂ g₂
    beta_reduce at b1 b2
    have b3 := hS f₂ g₁
    have kf : ∑ x, f₁ x ^ 2 + ∑ x, f₂ x ^ 2 = ∑ x, f x ^ 2 := sum_sq_ite_add f (fun x => i x ≤ H)
    have kg : ∑ y, g₁ y ^ 2 + ∑ y, g₂ y ^ 2 = ∑ y, g y ^ 2 := sum_sq_ite_add g (fun y => j y < H)
    have n1 : 0 ≤ ∑ x, f₁ x ^ 2 := sum_nonneg fun x _ => sq_nonneg (f₁ x)
    have n2 : 0 ≤ ∑ x, f₂ x ^ 2 := sum_nonneg fun x _ => sq_nonneg (f₂ x)
    have n3 : 0 ≤ ∑ y, g₁ y ^ 2 := sum_nonneg fun y _ => sq_nonneg (g₁ y)
    have n4 : 0 ≤ ∑ y, g₂ y ^ 2 := sum_nonneg fun y _ => sq_nonneg (g₂ y)
    have hF := mul_add_mul_le_sqrt (√(∑ x, f₁ x ^ 2)) (√(∑ y, g₁ y ^ 2)) (√(∑ x, f₂ x ^ 2))
      (√(∑ y, g₂ y ^ 2))
    rw [Real.sq_sqrt n1, Real.sq_sqrt n2, Real.sq_sqrt n3, Real.sq_sqrt n4, kf, kg] at hF
    have hf₂ : √(∑ x, f₂ x ^ 2) ≤ √(∑ x, f x ^ 2) := Real.sqrt_le_sqrt (by linarith)
    have hg₁ : √(∑ y, g₁ y ^ 2) ≤ √(∑ y, g y ^ 2) := Real.sqrt_le_sqrt (by linarith)
    have t1 : ((h : ℝ) + 1) * lam * (√(∑ x, f₁ x ^ 2) * √(∑ y, g₁ y ^ 2) +
        √(∑ x, f₂ x ^ 2) * √(∑ y, g₂ y ^ 2)) ≤
        ((h : ℝ) + 1) * lam * (√(∑ x, f x ^ 2) * √(∑ y, g y ^ 2)) :=
      mul_le_mul_of_nonneg_left hF (by positivity)
    have t2 : √(∑ x, f₂ x ^ 2) * √(∑ y, g₁ y ^ 2) ≤ √(∑ x, f x ^ 2) * √(∑ y, g y ^ 2) :=
      mul_le_mul hf₂ hg₁ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have t3 := mul_le_mul_of_nonneg_left t2 hlam
    refine (abs_add_le _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
    push_cast
    nlinarith [b1, b2, b3, t1, t3]

theorem abs_sum_cut_le (S : L → R → ℝ) {lam : ℝ}
    (hS : ∀ (f : L → ℝ) (g : R → ℝ),
      |∑ x, ∑ y, S x y * f x * g y| ≤ lam * √(∑ x, f x ^ 2) * √(∑ y, g y ^ 2))
    (hlam : 0 ≤ lam) (C : Finset ℝ) (h : ℕ) (hC : C.card ≤ 2 ^ h) (c : L → ℝ) (d : R → ℝ)
    (f : L → ℝ) (g : R → ℝ) :
    |∑ x, ∑ y, (if ∃ r ∈ C, d y ≤ r ∧ r ≤ c x then S x y * f x * g y else 0)| ≤
      (h + 1) * lam * √(∑ x, f x ^ 2) * √(∑ y, g y ^ 2) := by
  have e : ∀ x y, (∃ r ∈ C, d y ≤ r ∧ r ≤ c x) ↔
      (C.filter (· < d y)).card < (C.filter (· ≤ c x)).card := by
    intro x y
    constructor
    · rintro ⟨r, hr, h1, h2⟩
      apply card_lt_card
      refine ⟨fun s hs => ?_, fun hsub => ?_⟩
      · simp only [mem_filter] at hs ⊢
        exact ⟨hs.1, by linarith [hs.2]⟩
      · have := hsub (mem_filter.2 ⟨hr, h2⟩)
        simp only [mem_filter] at this
        linarith [this.2]
    · intro hlt
      obtain ⟨r, hr, hr'⟩ := exists_mem_notMem_of_card_lt_card hlt
      simp only [mem_filter, not_and, not_lt] at hr hr'
      exact ⟨r, hr.1, hr' hr.1, hr.2⟩
  have e' : ∑ x, ∑ y, (if ∃ r ∈ C, d y ≤ r ∧ r ≤ c x then S x y * f x * g y else 0) =
      ∑ x, ∑ y, (if (C.filter (· < d y)).card < (C.filter (· ≤ c x)).card then
        S x y * f x * g y else 0) :=
    sum_congr rfl fun x _ => sum_congr rfl fun y _ => if_congr (e x y) rfl rfl
  rw [e']
  exact abs_sum_index_lt_le S hS hlam h (fun x => (C.filter (· ≤ c x)).card)
    (fun y => (C.filter (· < d y)).card) (fun x => (card_filter_le _ _).trans hC)
    (fun y => (card_filter_le _ _).trans hC) f g

end

end B0165
