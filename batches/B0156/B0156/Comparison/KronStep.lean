module

public import B0156.Basic.Loewner
public import B0156.Comparison.Octopus
public import B0156.Comparison.PermutationAction
public import B0156.Graph.KronReduction

@[expose] public section

namespace B0156

open Matrix Equiv Finset
open scoped MatrixOrder ComplexOrder

variable {n : ℕ}

section Generic

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {w : Fin n → Fin n → ℝ} (k : Fin n)
  (T : Fin n → Fin n → M)

lemma sum_kronStep_smul (hw : IsWeight w) (hT : ∀ x, T x x = 0) :
    ∑ x, ∑ y, (kronStep w k x y : ℂ) • T x y =
      ∑ x, ∑ y, (if x ≠ k ∧ y ≠ k then (w x y : ℂ) • T x y else 0) +
        ∑ x, ∑ y, ((w k x * w k y / degree w k : ℝ) : ℂ) • T x y := by
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  unfold kronStep
  by_cases hx : x = k
  · simp [hx, hw.2.2]
  by_cases hy : y = k
  · simp [hy, hw.2.2]
  by_cases hxy : x = y
  · simp [hxy, hT]
  rw [ite_eq_right (show ¬ (x = k ∨ y = k ∨ x = y) by tauto),
    ite_eq_left (show x ≠ k ∧ y ≠ k from ⟨hx, hy⟩), hw.1 x k, Complex.ofReal_add, add_smul]

lemma sum_weight_smul (hw : IsWeight w) (hT : ∀ x, T x x = 0) (hTs : ∀ x y, T x y = T y x) :
    ∑ x, ∑ y, (w x y : ℂ) • T x y =
      ∑ x, ∑ y, (if x ≠ k ∧ y ≠ k then (w x y : ℂ) • T x y else 0) +
        (∑ y, (w k y : ℂ) • T k y + ∑ y, (w k y : ℂ) • T k y) := by
  have e : ∀ x y, (w x y : ℂ) • T x y =
      (if x ≠ k ∧ y ≠ k then (w x y : ℂ) • T x y else 0) +
        ((if x = k then (w k y : ℂ) • T k y else 0) +
          (if y = k then (w k x : ℂ) • T k x else 0)) := by
    intro x y
    by_cases hx : x = k <;> by_cases hy : y = k
    · simp [hx, hy, hT]
    · simp [hx, hy]
    · simp [hx, hy, hw.1 x k, hTs x k]
    · simp [hx, hy]
  rw [sum_congr rfl fun x _ => sum_congr rfl fun y _ => e x y]
  simp only [sum_add_distrib]
  congr 1
  congr 1
  · rw [Fintype.sum_eq_single k fun x hx => by simp [hx]]
    simp
  · refine sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_eq_single k fun y hy => by simp [hy]]
    simp

end Generic

noncomputable def transpositionForm (w : Fin n → Fin n → ℝ) : Operator n :=
  ∑ x, ∑ y, (w x y : ℂ) • (1 - permOperator (swap x y))

lemma permOperator_swap_self (x : Fin n) : permOperator (swap x x) = 1 := by
  rw [swap_self]
  exact map_one permOperator

lemma octopus_permOperator {w : Fin n → Fin n → ℝ} (hw : IsWeight w) (k : Fin n) :
    ∑ x, ∑ y, ((w k x * w k y / degree w k : ℝ) : ℂ) • (1 - permOperator (swap x y)) ≤
      ∑ y, (w k y : ℂ) • (1 - permOperator (swap k y)) +
        ∑ y, (w k y : ℂ) • (1 - permOperator (swap k y)) := by
  by_cases hd : degree w k = 0
  · have hz : ∀ y, w k y = 0 := fun y =>
      (sum_eq_zero_iff_of_nonneg fun y _ => hw.2.1 k y).mp hd y (mem_univ y)
    simp [hz]
  have hpos : 0 < degree w k := lt_of_le_of_ne (degree_nonneg hw k) (Ne.symm hd)
  have hoct := octopus_inequality permOperator isUnitaryRepresentation_permOperator
    (w k) (hw.2.1 k) k (hw.2.2 k)
  have h4 := smul_le_smul_of_nonneg_real hoct (inv_nonneg.mpr hpos.le)
  have e3 : (((degree w k)⁻¹ : ℝ) : ℂ) • ∑ y, ∑ z, ((w k y * w k z : ℝ) : ℂ) •
      (1 - permOperator (swap y z)) =
      ∑ x, ∑ y, ((w k x * w k y / degree w k : ℝ) : ℂ) • (1 - permOperator (swap x y)) := by
    rw [smul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [smul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [smul_smul, ← Complex.ofReal_mul, div_eq_inv_mul]
  have e4 : (((degree w k)⁻¹ : ℝ) : ℂ) • (((2 * ∑ y, w k y : ℝ) : ℂ) •
      ∑ y, (w k y : ℂ) • (1 - permOperator (swap k y))) =
      ∑ y, (w k y : ℂ) • (1 - permOperator (swap k y)) +
        ∑ y, (w k y : ℂ) • (1 - permOperator (swap k y)) := by
    rw [smul_smul, ← Complex.ofReal_mul, ← two_smul ℂ]
    congr 1
    have : (degree w k)⁻¹ * (2 * ∑ y, w k y) = 2 := by
      simp only [degree] at hd ⊢
      rw [mul_left_comm, inv_mul_cancel₀ hd, mul_one]
    rw [this]
    norm_num
  rw [← e3, ← e4]
  exact h4

lemma transpositionForm_kronStep_le {w : Fin n → Fin n → ℝ} (hw : IsWeight w) (k : Fin n) :
    transpositionForm (kronStep w k) ≤ transpositionForm w := by
  have hT : ∀ x, (1 - permOperator (swap x x) : Operator n) = 0 := fun x => by
    rw [permOperator_swap_self, sub_self]
  have hTs : ∀ x y, (1 - permOperator (swap x y) : Operator n) = 1 - permOperator (swap y x) :=
    fun x y => by rw [swap_comm]
  unfold transpositionForm
  rw [sum_kronStep_smul k (fun x y => (1 - permOperator (swap x y) : Operator n)) hw hT,
    sum_weight_smul k (fun x y => (1 - permOperator (swap x y) : Operator n)) hw hT hTs]
  have h := octopus_permOperator hw k
  rw [Matrix.le_iff] at h ⊢
  rw [add_sub_add_left_eq_sub]
  exact h

lemma transpositionForm_kronReduction_le {w : Fin n → Fin n → ℝ} (hw : IsWeight w)
    (L : List (Fin n)) : transpositionForm (kronReduction w L) ≤ transpositionForm w := by
  induction L generalizing w with
  | nil => exact le_refl _
  | cons k L ih =>
    rw [kronReduction_cons]
    exact (ih (isWeight_kronStep hw k)).trans (transpositionForm_kronStep_le hw k)

lemma transpositionForm_kronReductionTo_le {w : Fin n → Fin n → ℝ} (hw : IsWeight w)
    (B : Finset (Fin n)) : transpositionForm (kronReductionTo w B) ≤ transpositionForm w :=
  transpositionForm_kronReduction_le hw _

end B0156
