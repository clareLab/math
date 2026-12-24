module

public import B0086.LinearSearch
public import Mathlib.Data.Fin.Rev

@[expose] public section

namespace B0086

universe v

namespace DecisionTree

variable {K : Type v} [Field K] [Fintype K] {d : ℕ}

theorem linearSearchTree_cost_add (ι : K ≃ Fin (Fintype.card K)) (x : Fin d → K) :
    (linearSearchTree ι).cost x + (linearSearchTree (ι.trans Fin.revPerm)).cost x =
      d * (Fintype.card K - 1) := by
  have h : ∀ i, (ι (x i) : ℕ) + ((ι.trans Fin.revPerm) (x i) : ℕ) = Fintype.card K - 1 := by
    intro i
    rw [Equiv.trans_apply, Fin.revPerm_apply, Fin.val_rev]
    have := (ι (x i)).isLt
    omega
  rw [(linearSearchTree_spec ι x).2, (linearSearchTree_spec _ x).2, ← Finset.sum_add_distrib,
    Finset.sum_congr rfl fun i _ => h i]
  simp

theorem card_filter_min_linearSearchTree (ι : K ≃ Fin (Fintype.card K)) (m : ℕ) :
    (Finset.univ.filter fun x : Fin d → K =>
        min ((linearSearchTree ι).cost x)
          ((linearSearchTree (ι.trans Fin.revPerm)).cost x) ≤ m).card =
      min (Fintype.card K ^ d) (2 * boundedSumCount (Fintype.card K) d m) := by
  classical
  have h₀ := card_filter_linearSearchTree (d := d) ι m
  have h₁ := card_filter_linearSearchTree (d := d) (ι.trans Fin.revPerm) m
  set A := Finset.univ.filter fun x : Fin d → K => (linearSearchTree ι).cost x ≤ m with hA
  set B := Finset.univ.filter fun x : Fin d → K =>
    (linearSearchTree (ι.trans Fin.revPerm)).cost x ≤ m with hB
  have hunion : (Finset.univ.filter fun x : Fin d → K =>
      min ((linearSearchTree ι).cost x) ((linearSearchTree (ι.trans Fin.revPerm)).cost x) ≤ m) =
      A ∪ B := by
    ext x
    simp [hA, hB, min_le_iff]
  rw [hunion]
  have hinter := Finset.card_union_add_card_inter A B
  rw [h₀, h₁] at hinter
  rcases lt_or_ge (2 * m) (d * (Fintype.card K - 1)) with h | h
  · have hempty : A ∩ B = ∅ := by
      ext x
      simp only [hA, hB, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false, not_and, not_le]
      intro hx
      have := linearSearchTree_cost_add ι x
      omega
    rw [hempty, Finset.card_empty, add_zero] at hinter
    have hle := Finset.card_le_univ (A ∪ B)
    rw [Fintype.card_fun, Fintype.card_fin] at hle
    rw [min_eq_right (by omega)]
    omega
  · have huniv : A ∪ B = Finset.univ := by
      ext x
      simp only [hA, hB, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have := linearSearchTree_cost_add ι x
      omega
    rw [huniv, card_univ_fun] at hinter ⊢
    rw [min_eq_left (by omega)]

end DecisionTree

end B0086
