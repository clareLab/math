module

public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace B0167

open Finset

noncomputable section

def avgSub (n m : ℕ) (F : Finset (Fin n) → ℝ) : ℝ :=
  (∑ B ∈ powersetCard m (univ : Finset (Fin n)), F B) / n.choose m

variable {n m : ℕ}

theorem avgSub_le {F G : Finset (Fin n) → ℝ}
    (h : ∀ B ∈ powersetCard m (univ : Finset (Fin n)), F B ≤ G B) :
    avgSub n m F ≤ avgSub n m G := by
  unfold avgSub
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum h) (Nat.cast_nonneg _)

theorem avgSub_add (F G : Finset (Fin n) → ℝ) :
    avgSub n m (fun B => F B + G B) = avgSub n m F + avgSub n m G := by
  unfold avgSub
  rw [Finset.sum_add_distrib, add_div]

theorem avgSub_mul_left (c : ℝ) (F : Finset (Fin n) → ℝ) :
    avgSub n m (fun B => c * F B) = c * avgSub n m F := by
  unfold avgSub
  rw [← Finset.mul_sum, mul_div_assoc]

theorem avgSub_sum {ι : Type} (s : Finset ι) (F : Finset (Fin n) → ι → ℝ) :
    avgSub n m (fun B => ∑ i ∈ s, F B i) = ∑ i ∈ s, avgSub n m (fun B => F B i) := by
  unfold avgSub
  rw [Finset.sum_comm, Finset.sum_div]

theorem avgSub_const (hmn : m ≤ n) (c : ℝ) : avgSub n m (fun _ => c) = c := by
  unfold avgSub
  have hC : (0 : ℝ) < n.choose m := by exact_mod_cast Nat.choose_pos hmn
  rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  rw [mul_div_cancel_left₀ _ hC.ne']

theorem avgSub_nonneg {F : Finset (Fin n) → ℝ} (h : ∀ B, 0 ≤ F B) : 0 ≤ avgSub n m F := by
  unfold avgSub
  exact div_nonneg (Finset.sum_nonneg fun B _ => h B) (Nat.cast_nonneg _)

theorem avgSub_min_le (hmn : m ≤ n) (c : ℝ) (F : Finset (Fin n) → ℝ) :
    avgSub n m (fun B => min c (F B)) ≤ min c (avgSub n m F) := by
  refine le_min ?_ ?_
  · calc avgSub n m (fun B => min c (F B)) ≤ avgSub n m (fun _ => c) :=
          avgSub_le fun B _ => min_le_left _ _
      _ = c := avgSub_const hmn c
  · exact avgSub_le fun B _ => min_le_right _ _

end

end B0167
