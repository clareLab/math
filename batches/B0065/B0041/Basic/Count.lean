module

public import B0041.Statements.Main
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Prod

@[expose] public section

namespace B0041

open Finset Statements

theorem card_filter_prod {α β : Type*} [Fintype α] [Fintype β] (q : α × β → Prop)
    [DecidablePred q] :
    ((univ : Finset (α × β)).filter q).card = ∑ a, (univ.filter fun b => q (a, b)).card := by
  rw [card_filter, ← univ_product_univ, sum_product]
  exact sum_congr rfl fun a _ => (card_filter _ _).symm

variable {X : Type*} [Fintype X] [DecidableEq X] {d : ℕ}

theorem defectCount_eq_sum (s : Fin d → Equiv.Perm X) :
    defectCount s = ∑ i : Fin d, ∑ j : Fin d,
      if i < j then (univ.filter fun x => s i (s j x) ≠ s j (s i x)).card else 0 := by
  unfold defectCount
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter, Fintype.sum_prod_type_right]
  simp only [Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases h : i < j
  · simp only [h, true_and, ↓reduceIte]
    exact (card_filter _ _).symm
  · simp [h]

theorem changeCount_eq_sum (s t : Fin d → Equiv.Perm X) :
    changeCount s t = ∑ i : Fin d, (univ.filter fun x => s i x ≠ t i x).card := by
  unfold changeCount
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter_prod]

theorem sum_lt_eq_choose (d : ℕ) :
    ∑ i : Fin d, ∑ j : Fin d, (if i < j then 1 else 0) = d.choose 2 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.sum_univ_succ, lt_self_iff_false, ↓reduceIte, Fin.succ_pos,
      Fin.not_lt_zero, Fin.succ_lt_succ_iff, zero_add, ih, sum_const, card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
    rw [show (d + 1).choose 2 = d.choose 1 + d.choose 2 from Nat.choose_succ_succ d 1,
      Nat.choose_one_right]

end B0041
