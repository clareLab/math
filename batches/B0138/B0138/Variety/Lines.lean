module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace B0138

open Finset Function

variable {k : ℕ} {W : Type} [Fintype W] [DecidableEq W]

theorem pow_le_card_filter_of_lines (S : ℕ → Finset (Fin k → W)) {N : ℝ} (hN : 0 ≤ N)
    (hS : ∀ (i : ℕ) (hi : i < k), ∀ x ∈ S (i + 1),
      N ≤ #(univ.filter fun u => update x ⟨i, hi⟩ u ∈ S i)) :
    ∀ i ≤ k, ∀ x ∈ S i,
      N ^ i ≤ #((S 0).filter fun y => ∀ j : Fin k, i ≤ j.val → y j = x j) := by
  intro i
  induction i with
  | zero =>
    intro _ x hx
    have hmem : x ∈ (S 0).filter fun y => ∀ j : Fin k, 0 ≤ j.val → y j = x j :=
      mem_filter.2 ⟨hx, fun _ _ => rfl⟩
    rw [pow_zero]
    exact_mod_cast card_pos.2 ⟨x, hmem⟩
  | succ i ih =>
    intro hik x hx
    have hi : i < k := hik
    set c : Fin k := ⟨i, hi⟩ with hc
    set U := univ.filter fun u => update x c u ∈ S i with hU
    set A : W → Finset (Fin k → W) := fun u =>
      (S 0).filter fun y => ∀ j : Fin k, i ≤ j.val → y j = update x c u j with hA
    have hAU : ∀ u ∈ U, N ^ i ≤ #(A u) := fun u hu => ih hi.le _ (mem_filter.1 hu).2
    have hdisj : (U : Set W).PairwiseDisjoint A := by
      intro u _ v _ huv
      refine disjoint_left.2 fun y hyu hyv => huv ?_
      have h1 := (mem_filter.1 hyu).2 c le_rfl
      have h2 := (mem_filter.1 hyv).2 c le_rfl
      rw [update_self] at h1 h2
      exact h1.symm.trans h2
    have hsub : U.biUnion A ⊆ (S 0).filter fun y => ∀ j : Fin k, i + 1 ≤ j.val → y j = x j := by
      intro y hy
      obtain ⟨u, _, hyu⟩ := mem_biUnion.1 hy
      obtain ⟨hy0, hyj⟩ := mem_filter.1 hyu
      refine mem_filter.2 ⟨hy0, fun j hj => ?_⟩
      have hjc : j ≠ c := fun h => by
        have h' := congrArg Fin.val h
        rw [hc] at h'
        simp only at h'
        omega
      rw [hyj j (by omega), update_of_ne hjc]
    calc N ^ (i + 1) = N ^ i * N := pow_succ _ _
      _ ≤ N ^ i * #U := mul_le_mul_of_nonneg_left (hS i hi x hx) (pow_nonneg hN _)
      _ = ∑ _u ∈ U, N ^ i := by rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ u ∈ U, (#(A u) : ℝ) := sum_le_sum hAU
      _ = #(U.biUnion A) := by rw [card_biUnion hdisj, Nat.cast_sum]
      _ ≤ _ := by exact_mod_cast card_le_card hsub

theorem pow_le_card_of_lines (S : ℕ → Finset (Fin k → W)) {N : ℝ} (hN : 0 ≤ N)
    (hS : ∀ (i : ℕ) (hi : i < k), ∀ x ∈ S (i + 1),
      N ≤ #(univ.filter fun u => update x ⟨i, hi⟩ u ∈ S i))
    {x : Fin k → W} (hx : x ∈ S k) : N ^ k ≤ #(S 0) :=
  (pow_le_card_filter_of_lines S hN hS k le_rfl x hx).trans
    (by exact_mod_cast card_le_card (filter_subset _ _))

end B0138
