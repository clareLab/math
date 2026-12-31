module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Complex.Basic

public section

namespace B0198.Arithmetic

open Finset
open scoped Classical ComplexConjugate

variable {T : Type*} {r : ℕ}

theorem weighted_square (t : Finset T) (f : Fin r → T → ℂ) (u : Fin r → ℂ) (W : T → ℝ) :
    ((∑ x ∈ t, W x * ‖∑ i, u i * f i x‖ ^ 2 : ℝ) : ℂ) =
      ∑ i, ∑ j, u i * conj (u j) * ∑ x ∈ t, (W x : ℂ) * (f i x * conj (f j x)) := by
  push_cast
  conv_rhs => rw [sum_comm]
  simp only [← Complex.mul_conj', map_sum, map_mul, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intros
  ring

theorem weighted_rectangle {s t : Finset T} (hst : s ⊆ t) (f : Fin r → T → ℂ)
    (u : Fin r → ℂ) (v : T → ℂ) (W : T → ℝ)
    (hu : ∀ i, ‖u i‖ ≤ 1) (hv : ∀ x ∈ s, ‖v x‖ ≤ 1)
    (hw : ∀ x, W x ∈ Set.Icc (0 : ℝ) 1) (hs : ∀ x ∈ s, W x = 1)
    (hf : ∀ i x, ‖f i x‖ ≤ 1) {J : ℝ} (hj : 0 ≤ J)
    (ho : ∀ i j, i ≠ j → ‖∑ x ∈ t, (W x : ℂ) * (f i x * conj (f j x))‖ ≤ J) :
    ‖∑ i, ∑ x ∈ s, u i * v x * f i x‖ ^ 2 ≤ s.card * (r * (t.card : ℝ) + (r : ℝ) ^ 2 * J) := by
  let g (x) := ∑ i, u i * f i x
  have he : ∑ x ∈ t, W x * ‖g x‖ ^ 2 ≤ r * (t.card : ℝ) + (r : ℝ) ^ 2 * J := by
    refine le_trans (le_abs_self _) ?_
    rw [← Real.norm_eq_abs, ← Complex.norm_real]
    unfold g
    rw [weighted_square]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _i : Fin r, ((t.card : ℝ) + r * J) := by
        apply sum_le_sum
        intro i _
        refine (norm_sum_le _ _).trans ?_
        calc
          _ ≤ ∑ j : Fin r, ((if j = i then (t.card : ℝ) else 0) + J) := by
            apply sum_le_sum
            intro j _
            rw [norm_mul, norm_mul, RCLike.norm_conj]
            refine (mul_le_of_le_one_left (norm_nonneg _)
              ((mul_le_of_le_one_left (norm_nonneg _) (hu i)).trans (hu j))).trans ?_
            split
            · subst j
              refine (norm_sum_le _ _).trans (le_trans ?_ (le_add_of_nonneg_right hj))
              rw [← mul_one (t.card : ℝ), ← nsmul_eq_mul, ← sum_const]
              apply sum_le_sum
              intro x _
              rw [norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real,
                Real.norm_eq_abs, abs_of_nonneg (hw x).1]
              exact (mul_le_of_le_one_left (by positivity) (hw x).2).trans
                ((mul_le_of_le_one_left (norm_nonneg _) (hf i x)).trans (hf i x))
            · rw [zero_add]
              exact ho i j (Ne.symm ‹j ≠ i›)
          _ = _ := by simp [sum_add_distrib]
      _ = _ := by simp; ring
  have hh : ∑ x ∈ s, ‖g x‖ ^ 2 ≤ ∑ x ∈ t, W x * ‖g x‖ ^ 2 := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hst
      (fun x _ _ => mul_nonneg (hw x).1 (sq_nonneg _)))
    exact sum_le_sum fun x hx => by rw [hs x hx, one_mul]
  have hl : ‖∑ i, ∑ x ∈ s, u i * v x * f i x‖ ≤ ∑ x ∈ s, ‖g x‖ := by
    rw [sum_comm]
    refine (norm_sum_le _ _).trans (sum_le_sum fun x hx => ?_)
    simp_rw [mul_comm (u _) (v x), mul_assoc, ← mul_sum]
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hv x hx)
  refine (pow_le_pow_left₀ (norm_nonneg _) hl 2).trans ?_
  exact sq_sum_le_card_mul_sum_sq.trans
    (mul_le_mul_of_nonneg_left (hh.trans he) (Nat.cast_nonneg _))

end B0198.Arithmetic
