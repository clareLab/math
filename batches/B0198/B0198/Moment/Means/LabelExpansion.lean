module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fintype.Pi

@[expose] public section

noncomputable section

namespace B0198.Moment.Means

open Finset

def expansionCoefficient (t : Finset ℕ) : ℂ := -(-1) ^ t.card * ∏ i ∈ t, ((2 : ℂ)⁻¹) ^ i

theorem norm_expansionCoefficient_le (t : Finset ℕ) : ‖expansionCoefficient t‖ ≤ 1 := by
  unfold expansionCoefficient
  rw [norm_mul, norm_neg, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_prod]
  refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
  rw [norm_pow, norm_inv]
  have : ‖(2 : ℂ)‖ = 2 := by simp
  rw [this]
  exact pow_le_one₀ (by norm_num) (by norm_num)

theorem prod_one_sub_eq (s : Finset ℕ) (n : ℂ) :
    ∏ i ∈ s, (1 - n * ((2 : ℂ)⁻¹) ^ i) =
      ∑ t ∈ s.powerset, (-1) ^ t.card * (∏ i ∈ t, ((2 : ℂ)⁻¹) ^ i) * n ^ t.card := by
  have h : ∏ i ∈ s, (1 - n * ((2 : ℂ)⁻¹) ^ i) =
      ∏ i ∈ s, (1 + (-n) * ((2 : ℂ)⁻¹) ^ i) :=
    Finset.prod_congr rfl fun i _ => by ring
  rw [h, Finset.prod_one_add]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, neg_pow]
  ring

theorem prod_one_sub_eq_zero {d e : ℕ} (he : e ≤ d) :
    ∏ i ∈ Finset.range (d + 1), (1 - ((2 ^ e : ℕ) : ℂ) * ((2 : ℂ)⁻¹) ^ i) = 0 := by
  refine Finset.prod_eq_zero (i := e) (Finset.mem_range.mpr (by omega)) ?_
  push_cast
  rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero _ (by norm_num)), sub_self]

theorem indicator_eq_sum_powerset (d n : ℕ) (hn : n = 0 ∨ ∃ e ≤ d, n = 2 ^ e) :
    (if 0 < n then (1 : ℂ) else 0) = ∑ t ∈ (Finset.range (d + 1)).powerset.erase ∅,
      expansionCoefficient t * (n : ℂ) ^ t.card := by
  have hsum := prod_one_sub_eq (Finset.range (d + 1)) (n : ℂ)
  rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset _)] at hsum
  simp only [Finset.card_empty, pow_zero, Finset.prod_empty, mul_one] at hsum
  have key : (if 0 < n then (1 : ℂ) else 0) =
      1 - ∏ i ∈ Finset.range (d + 1), (1 - (n : ℂ) * ((2 : ℂ)⁻¹) ^ i) := by
    rcases hn with rfl | ⟨e, he, rfl⟩
    · simp
    · have hp : 0 < 2 ^ e := by positivity
      simp only [hp, ↓reduceIte]
      have := prod_one_sub_eq_zero (d := d) he
      push_cast at this ⊢
      rw [this, sub_zero]
  rw [key, hsum]
  unfold expansionCoefficient
  rw [sub_add_cancel_left, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  ring

theorem card_pow_eq_sum {α : Type} [DecidableEq α] (Λ L : Finset α) (hL : L ⊆ Λ) (m : ℕ) :
    ((L.card : ℕ) : ℂ) ^ m = ∑ ℓ ∈ Fintype.piFinset (fun _ : Fin m => Λ),
      ∏ r, (if ℓ r ∈ L then (1 : ℂ) else 0) := by
  have h : ((L.card : ℕ) : ℂ) = ∑ a ∈ Λ, (if a ∈ L then (1 : ℂ) else 0) := by
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hL]
  rw [h, Finset.sum_pow']

theorem sum_powerset_pow (s : Finset ℕ) (K : ℝ) :
    ∑ t ∈ s.powerset, K ^ t.card = (1 + K) ^ s.card := by
  have := Finset.prod_one_add (f := fun _ : ℕ => K) s
  rw [Finset.prod_const] at this
  rw [this]
  exact Finset.sum_congr rfl fun t _ => by rw [Finset.prod_const]

end B0198.Moment.Means
