module

public import B0154.Graph.Matching
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi

@[expose] public section

namespace B0154

open Finset Classical

noncomputable section

variable {α : Type} [Fintype α] {m : ℕ}

def piWeight (π : α → ℝ) (x : Fin m → α) : ℝ := ∏ i, π (x i)

omit [Fintype α] in
theorem piWeight_nonneg {π : α → ℝ} (hπ : ∀ a, 0 ≤ π a) (x : Fin m → α) :
    0 ≤ piWeight π x :=
  prod_nonneg fun i _ => hπ (x i)

theorem sum_piWeight_mul_prod (π : α → ℝ) (φ : Fin m → α → ℝ) :
    ∑ x : Fin m → α, piWeight π x * ∏ i, φ i (x i) = ∏ i, ∑ a, π a * φ i a := by
  rw [prod_univ_sum, Fintype.piFinset_univ]
  refine sum_congr rfl fun x _ => ?_
  rw [piWeight, ← prod_mul_distrib]

theorem sum_piWeight {π : α → ℝ} (hπ1 : ∑ a, π a = 1) :
    ∑ x : Fin m → α, piWeight π x = 1 := by
  have h := sum_piWeight_mul_prod π (fun (_ : Fin m) (_ : α) => (1 : ℝ))
  simp only [prod_const_one, mul_one, hπ1] at h
  exact h

theorem sum_piWeight_mul_apply {π : α → ℝ} (hπ1 : ∑ a, π a = 1) (k : Fin m) (φ : α → ℝ) :
    ∑ x : Fin m → α, piWeight π x * φ (x k) = ∑ a, π a * φ a := by
  set ψ : Fin m → α → ℝ := fun i a => if i = k then φ a else 1 with hψ
  have h := sum_piWeight_mul_prod π ψ
  have h1 : ∀ x : Fin m → α, ∏ i, ψ i (x i) = φ (x k) := fun x => by
    simp only [hψ]
    rw [prod_ite_eq']
    simp
  have h2 : ∀ i, ∑ a, π a * ψ i a = if i = k then ∑ a, π a * φ a else 1 := fun i => by
    by_cases hi : i = k <;> simp [hψ, hi, hπ1]
  simp only [h1, h2] at h
  rw [h, prod_ite_eq']
  simp

theorem sum_piWeight_mul_apply_mul_apply {π : α → ℝ} (hπ1 : ∑ a, π a = 1) {k k' : Fin m}
    (hk : k ≠ k') (φ ψ : α → ℝ) :
    ∑ x : Fin m → α, piWeight π x * (φ (x k) * ψ (x k')) =
      (∑ a, π a * φ a) * ∑ a, π a * ψ a := by
  set χ : Fin m → α → ℝ := fun i a => (if i = k then φ a else 1) * (if i = k' then ψ a else 1)
    with hχ
  have h := sum_piWeight_mul_prod π χ
  have h1 : ∀ x : Fin m → α, ∏ i, χ i (x i) = φ (x k) * ψ (x k') := fun x => by
    simp only [hχ]
    rw [prod_mul_distrib, prod_ite_eq', prod_ite_eq']
    simp
  have h2 : ∀ i, ∑ a, π a * χ i a =
      (if i = k then ∑ a, π a * φ a else 1) * (if i = k' then ∑ a, π a * ψ a else 1) :=
    fun i => by
      by_cases hi : i = k
      · simp [hχ, hi, hk]
      · by_cases hi' : i = k' <;> simp [hχ, hi, hi', hπ1, hk.symm]
  simp only [h1, h2] at h
  rw [h, prod_mul_distrib, prod_ite_eq', prod_ite_eq']
  simp

theorem sum_piWeight_mul_sq_le {π : α → ℝ} (hπ : ∀ a, 0 ≤ π a) (hπ1 : ∑ a, π a = 1)
    (f : α → ℝ) (hf0 : ∀ a, 0 ≤ f a) (hf1 : ∀ a, f a ≤ 1) :
    ∑ x : Fin m → α, piWeight π x * (∑ j, f (x j)) ^ 2 ≤
      m * (∑ a, π a * f a) + (m : ℝ) ^ 2 * (∑ a, π a * f a) ^ 2 := by
  set D := ∑ a, π a * f a with hD
  have hD0 : 0 ≤ D := sum_nonneg fun a _ => mul_nonneg (hπ a) (hf0 a)
  have key : ∀ j j' : Fin m, ∑ x : Fin m → α, piWeight π x * (f (x j) * f (x j')) ≤
      (if j = j' then D else 0) + D ^ 2 := by
    intro j j'
    by_cases h : j = j'
    · subst h
      rw [ite_eq_left rfl]
      calc ∑ x : Fin m → α, piWeight π x * (f (x j) * f (x j))
          ≤ ∑ x : Fin m → α, piWeight π x * f (x j) :=
            sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
              (by nlinarith [hf0 (x j), hf1 (x j)]) (piWeight_nonneg hπ x)
        _ = D := sum_piWeight_mul_apply hπ1 j f
        _ ≤ D + D ^ 2 := by nlinarith [sq_nonneg D]
    · rw [ite_eq_right h, sum_piWeight_mul_apply_mul_apply hπ1 h, zero_add, sq]
  calc ∑ x : Fin m → α, piWeight π x * (∑ j, f (x j)) ^ 2
      = ∑ j : Fin m, ∑ j' : Fin m, ∑ x : Fin m → α, piWeight π x * (f (x j) * f (x j')) := by
        simp_rw [sq, sum_mul_sum, mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun j _ => ?_
        rw [sum_comm]
    _ ≤ ∑ j : Fin m, ∑ j' : Fin m, ((if j = j' then D else 0) + D ^ 2) :=
        sum_le_sum fun j _ => sum_le_sum fun j' _ => key j j'
    _ = m * D + (m : ℝ) ^ 2 * D ^ 2 := by
        simp only [sum_add_distrib, sum_ite_eq, mem_univ, ite_true, sum_const, card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        ring

end

end B0154
