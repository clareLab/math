module

public import Mathlib.Algebra.Group.Action.Defs
public import B0180.Statements.Main
public import B0180.Lower.Count
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring

@[expose] public section

open B0041 B0041.Statements

namespace B0180

open Finset B0180.Statements Equiv

def transpositionTuple (d m : ℕ) : Fin d → Perm (Fin 3) := fun i =>
  if i.1 < m then swap 0 1 else if i.1 < 2 * m then swap 1 2 else 1

theorem swap_mul_swap_ne : swap (0 : Fin 3) 1 * swap 1 2 ≠ swap 1 2 * swap 0 1 := by
  decide

theorem transpositionTuple_commute {d m : ℕ} {i j : Fin d}
    (h : ¬(i.1 < m ∧ m ≤ j.1 ∧ j.1 < 2 * m)) (hij : i < j) :
    transpositionTuple d m i * transpositionTuple d m j =
      transpositionTuple d m j * transpositionTuple d m i := by
  have hij' : i.1 < j.1 := hij
  unfold transpositionTuple
  by_cases hi : i.1 < m
  · by_cases hj : j.1 < m
    · simp [hi, hj]
    · by_cases hj2 : j.1 < 2 * m
      · exact absurd ⟨hi, by omega, hj2⟩ h
      · simp [hi, hj, hj2]
  · by_cases hj : j.1 < m
    · omega
    · by_cases hi2 : i.1 < 2 * m
      · by_cases hj2 : j.1 < 2 * m
        · simp [hi, hj, hi2, hj2]
        · simp [hi, hj, hi2, hj2]
      · have hj2 : ¬j.1 < 2 * m := by omega
        simp [hi, hj, hi2, hj2]

theorem card_filter_lt_fin {d m : ℕ} (hm : m ≤ d) : #{i : Fin d | i.1 < m} = m := by
  rw [Fin.card_filter_val_lt]
  omega

theorem card_filter_mid_fin {d m : ℕ} (hm : 2 * m ≤ d) :
    #{i : Fin d | m ≤ i.1 ∧ i.1 < 2 * m} = m := by
  have h : (univ.filter fun i : Fin d => m ≤ i.1 ∧ i.1 < 2 * m) =
      (univ.filter fun i : Fin d => i.1 < 2 * m) \ (univ.filter fun i : Fin d => i.1 < m) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_sdiff]
    omega
  rw [h, card_sdiff_of_subset, card_filter_lt_fin hm, card_filter_lt_fin (by omega)]
  · omega
  · intro i
    simp only [mem_filter, mem_univ, true_and]
    omega

theorem defectCount_transpositionTuple {d m : ℕ} (hm : 2 * m ≤ d) :
    defectCount (transpositionTuple d m) ≤ 3 * m ^ 2 := by
  rw [defectCount_eq_card]
  calc #{p : Fin 3 × Fin d × Fin d | p.2.1 < p.2.2 ∧
        transpositionTuple d m p.2.1 (transpositionTuple d m p.2.2 p.1) ≠
          transpositionTuple d m p.2.2 (transpositionTuple d m p.2.1 p.1)}
      ≤ #((univ : Finset (Fin 3)) ×ˢ ((univ.filter fun i : Fin d => i.1 < m) ×ˢ
          (univ.filter fun i : Fin d => m ≤ i.1 ∧ i.1 < 2 * m))) := by
        apply card_le_card
        intro p hp
        simp only [mem_filter, mem_univ, true_and] at hp
        simp only [mem_product, mem_univ, mem_filter, true_and]
        by_contra hc
        apply hp.2
        have := transpositionTuple_commute (d := d) (m := m) (i := p.2.1) (j := p.2.2)
          (fun h' => hc ⟨h'.1, h'.2⟩) hp.1
        rw [← Perm.mul_apply, this, Perm.mul_apply]
    _ = 3 * m ^ 2 := by
        rw [card_product, card_product, card_univ, Fintype.card_fin, card_filter_lt_fin
          (by omega), card_filter_mid_fin hm]
        ring

theorem two_mul_le_changeCount {d m : ℕ} (hm : 2 * m ≤ d) (t : Fin d → Perm (Fin 3))
    (ht : PairwiseCommuting t) : 2 * m ≤ changeCount (transpositionTuple d m) t := by
  rw [changeCount_eq_sum_filter]
  have key : (∀ i : Fin d, i.1 < m → t i ≠ swap 0 1) ∨
      (∀ j : Fin d, m ≤ j.1 ∧ j.1 < 2 * m → t j ≠ swap 1 2) := by
    by_contra hc
    push Not at hc
    obtain ⟨⟨i, -, hi⟩, ⟨j, -, hj⟩⟩ := hc
    have := ht i j
    rw [hi, hj] at this
    exact swap_mul_swap_ne this
  rcases key with key | key
  · calc 2 * m = ∑ i ∈ ({i : Fin d | i.1 < m} : Finset _), 2 := by
          rw [sum_const, card_filter_lt_fin (by omega), smul_eq_mul, mul_comm]
      _ ≤ ∑ i ∈ ({i : Fin d | i.1 < m} : Finset _),
          #{x | transpositionTuple d m i x ≠ t i x} := by
          apply sum_le_sum
          intro i hi
          simp only [mem_filter, mem_univ, true_and] at hi
          apply two_le_card_ne
          have hs : transpositionTuple d m i = swap 0 1 := by simp [transpositionTuple, hi]
          rw [hs]
          exact fun h' => key i hi h'.symm
      _ ≤ ∑ i, #{x | transpositionTuple d m i x ≠ t i x} :=
          sum_le_sum_of_subset (subset_univ _)
  · calc 2 * m = ∑ i ∈ ({i : Fin d | m ≤ i.1 ∧ i.1 < 2 * m} : Finset _), 2 := by
          rw [sum_const, card_filter_mid_fin hm, smul_eq_mul, mul_comm]
      _ ≤ ∑ i ∈ ({i : Fin d | m ≤ i.1 ∧ i.1 < 2 * m} : Finset _),
          #{x | transpositionTuple d m i x ≠ t i x} := by
          apply sum_le_sum
          intro i hi
          simp only [mem_filter, mem_univ, true_and] at hi
          apply two_le_card_ne
          have hs : transpositionTuple d m i = swap 1 2 := by
            have h1 : ¬i.1 < m := by omega
            simp [transpositionTuple, h1, hi.2]
          rw [hs]
          exact fun h' => key i hi h'.symm
      _ ≤ ∑ i, #{x | transpositionTuple d m i x ≠ t i x} :=
          sum_le_sum_of_subset (subset_univ _)

theorem lower_bound_transpositions (d m C : ℕ) (hmd : 2 * m ≤ d)
    (hC : ValidConstant d C) : (2 * m) ^ d ≤ C * 3 ^ (d - 1) * (3 * m ^ 2) := by
  obtain ⟨t, ht, hE⟩ := hC 3 (transpositionTuple d m)
  calc (2 * m) ^ d ≤ changeCount (transpositionTuple d m) t ^ d :=
        Nat.pow_le_pow_left (two_mul_le_changeCount hmd t ht) d
    _ ≤ C * 3 ^ (d - 1) * defectCount (transpositionTuple d m) := hE
    _ ≤ C * 3 ^ (d - 1) * (3 * m ^ 2) :=
        Nat.mul_le_mul_left _ (defectCount_transpositionTuple hmd)

end B0180
