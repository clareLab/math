module

public import B0154.Graph.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace B0154

open Finset

noncomputable section

theorem ruzsaSzemerediGraphAvg_of_ruzsaSzemerediGraph {N : ℕ} {k s : ℝ}
    (H : RuzsaSzemerediGraph N k s) : RuzsaSzemerediGraphAvg N k s := by
  obtain ⟨E, col, hE, hk, hs⟩ := H
  refine ⟨E, col, hE, hk, ?_⟩
  have h := card_eq_sum_card_fiberwise (f := col) (s := E) (t := E.image col)
    fun e he => mem_image_of_mem col he
  calc s * ((E.image col).card : ℝ) = ∑ _i ∈ E.image col, s := by
        rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ i ∈ E.image col, ((E.filter fun e => col e = i).card : ℝ) := sum_le_sum hs
    _ = E.card := by rw [h, Nat.cast_sum]

theorem exists_subset_card_mul_sum_ge {ι : Type} [DecidableEq ι] (w : ι → ℝ) (d : ℕ) :
    ∀ (n : ℕ) (K : Finset ι), K.card = n → d ≤ n → ∃ T ⊆ K, T.card = d ∧
      (∑ i ∈ K, w i) * d ≤ (∑ i ∈ T, w i) * n := by
  rcases Nat.eq_zero_or_pos d with hd0 | hd0
  · intro n K _ _
    exact ⟨∅, empty_subset _, by rw [card_empty, hd0], by simp [hd0]⟩
  intro n
  induction n with
  | zero =>
    intro K hK hd
    exact absurd hd (by omega)
  | succ n ih =>
    intro K hK hd
    rcases Nat.eq_or_lt_of_le hd with h | h
    · exact ⟨K, subset_rfl, by omega, by rw [h]⟩
    · have hne : K.Nonempty := by
        rw [← card_pos]
        omega
      obtain ⟨i₀, hi₀, hmin⟩ := exists_min_image K w hne
      have hK' : (K.erase i₀).card = n := by
        rw [card_erase_of_mem hi₀, hK]
        omega
      obtain ⟨T, hT, hTd, hsum⟩ := ih (K.erase i₀) hK' (by omega)
      refine ⟨T, hT.trans (erase_subset _ _), hTd, ?_⟩
      have hsplit := add_sum_erase K w hi₀
      have hmin' : (n : ℝ) * w i₀ ≤ ∑ i ∈ K.erase i₀, w i := by
        have := card_nsmul_le_sum (K.erase i₀) w (w i₀) fun i hi => hmin i (mem_of_mem_erase hi)
        rwa [hK', nsmul_eq_mul] at this
      have hn : (0 : ℝ) < n := by
        have : d < n + 1 := h
        have : 0 < n := by omega
        exact_mod_cast this
      push_cast
      have key : (n : ℝ) * ((∑ i ∈ K, w i) * d) ≤ (n : ℝ) * ((∑ i ∈ T, w i) * (n + 1)) := by
        rw [← hsplit]
        have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
        have h1 := mul_le_mul_of_nonneg_right hmin' hd0
        have h2 := mul_le_mul_of_nonneg_left hsum (show (0 : ℝ) ≤ n + 1 by linarith)
        linarith
      exact le_of_mul_le_mul_left key hn

end

end B0154
