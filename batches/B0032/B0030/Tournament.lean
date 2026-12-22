module

public import B0030.Collapse
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

@[expose] public section

namespace B0030
open Finset Function

variable {I : Type} [DecidableEq I]

def Covers (s : Cells I) (j : I) : Prop := ∀ b, (j, b) ∈ s

omit [DecidableEq I] in
theorem one_side_of_not_covers {s : Cells I} {j : I} (h : ¬ Covers s j) :
    ∃ b, ∀ e ∈ s, e.1 = j → e.2 = b := by
  unfold Covers at h
  push Not at h
  obtain ⟨b, absent⟩ := h
  refine ⟨!b, ?_⟩
  rintro ⟨i, a⟩ hit rfl
  change a = !b
  have ne : a ≠ b := by rintro rfl; contradiction
  cases a <;> cases b <;> first | rfl | contradiction

theorem tournament_bound [Fintype I] [Nonempty I] (t : I → Cells I) (k : ℕ)
    (hcard : ∀ i, (t i).card ≤ k) (own : ∀ i, ∃ b, (i, b) ∈ t i)
    (edges : ∀ i j, i ≠ j → Covers (t i) j ∨ Covers (t j) i) :
    2 * (Fintype.card I / 2) + 1 ≤ k := by
  classical
  let row := fun i => (univ.erase i).filter (Covers (t i))
  have tight (i) : 2 * (row i).card + 1 ≤ k := by
    obtain ⟨b, hb⟩ := own i
    have sub : row i ×ˢ (univ : Finset Bool) ⊆ (t i).erase (i, b) := by
      rintro ⟨j, a⟩ h
      have ⟨hj, both⟩ := mem_filter.mp (mem_product.mp h).1
      exact mem_erase.mpr ⟨fun eq => (mem_erase.mp hj).1 (congrArg Prod.fst eq), both a⟩
    have size := card_le_card sub
    rw [card_product, card_univ, Fintype.card_bool, card_erase_of_mem hb] at size
    have := hcard i
    have := card_pos.mpr (show (t i).Nonempty from ⟨_, hb⟩)
    omega
  let edge := fun i j => if j ∈ row i then (1 : ℕ) else 0
  have count (i : I) : ∑ j : I, (if j ≠ i then 1 else 0 : ℕ) ≤
      ∑ j, (edge i j + edge j i) := by
    apply sum_le_sum
    intro j _
    by_cases eq : j = i
    · simp [eq]
    rcases edges i j (Ne.symm eq) with forward | backward
    · simp [edge, row, eq, forward]
    · simp [edge, row, eq, Ne.symm eq, backward]
  have total := sum_le_sum (s := univ) (fun i _ => count i)
  simp only [sum_boole, filter_ne', card_erase_of_mem (mem_univ _), card_univ,
    sum_const_nat (fun _ _ => rfl), sum_add_distrib] at total
  have swap : (∑ i, ∑ j, edge j i) = ∑ i, ∑ j, edge i j := sum_comm
  rw [swap, ← two_mul, Finset.mul_sum] at total
  have level (i : I) : ∑ j, edge i j = (row i).card := by simp [edge]
  by_contra! small
  have less (i : I) : 2 * (∑ j, edge i j) < Fintype.card I - 1 := by
    rw [level]
    have := tight i
    omega
  have all := sum_lt_sum_of_nonempty (s := univ) univ_nonempty (fun i _ => less i)
  rw [sum_const_nat (fun _ _ => rfl), card_univ] at all
  exact total.not_gt all

end B0030
