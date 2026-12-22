module

public import B0029.ResidueColoring.Partition
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

namespace B0029.ResidueColoring
open Finset

variable {G : ExtraSchedule} {n d m a b g v q : ℕ}

private theorem arith_bound (large : 2 ≤ m) (small : b < d) (sub : b ≤ a)
    (wide : d - 1 + v ≤ a + 2 * g) :
    v * m + 2 * (d - 1) ≤ 2 * b + (a - b) * m + g * (2 * m) := by
  have bound := Nat.mul_le_mul_right m wide
  have push := Nat.mul_le_mul_left (d - 1 - b) large
  have split_b : d - 1 - b + b + 1 = d := by omega
  have split_a : a - b + b = a := by omega
  have e : d - 1 + 1 = d := by omega
  have x : (a - b + b) * m = a * m := by rw [split_a]
  have y : (d - 1 - b + b + 1) * m = d * m := by rw [split_b]
  have z : (d - 1) * m + m = d * m := by rw [← Nat.succ_mul, show (d - 1).succ = d by omega]
  nlinarith only [push, bound, e, x, y, z, split_b]

namespace Coloring
variable {X A : Finset ℕ} (P : Coloring G n d m)

private theorem card_mul_le_sum (f : ℕ → ℕ) {S : Finset ℕ} (r : ℕ) (h : ∀ i ∈ S, r ≤ f i) :
    S.card * r ≤ ∑ i ∈ S, f i := by
  rw [← sum_const_nat (s := S) (f := fun _ => r) (fun _ _ => rfl)]
  exact sum_le_sum h

theorem le_card_interval_snd (large : 2 ≤ m) (h : P.Assigned X A)
    (need : ∀ a, 0 < a → q ≤ d + G.extra a * m ∨
      ∃ v, d - 1 + v ≤ a + 2 * G.extra a ∧ 2 * q ≤ v * m + 2 * (d - 1) + 1) :
    q ≤ (P.interval X A).2.card := by
  let U := (P.interval X A).2
  let H := P.fixed A
  let E := upperEndAt G A
  let f := fun i => 2 * (colorClass P.color U i).card
  have hs : H ⊆ A := P.sub A h.inside
  have ae : A ⊆ E := subset_upperEndAt ..
  have reserved : H.card * 2 ≤ ∑ i ∈ H, f i := by
    apply card_mul_le_sum
    intro i hi
    have low := (P.valid h i).2.2 (hs hi)
    have pos := card_pos.mpr (low.mono ((P.valid h i).1.1.trans (P.valid h i).1.2))
    unfold f U
    rw [(P.colorClass_interval h i).2]
    omega
  have active : (A \ H).card * m ≤ ∑ i ∈ A \ H, f i := by
    apply card_mul_le_sum
    intro i hi
    obtain ⟨on, off⟩ := mem_sdiff.mp hi
    have ok := (P.isIntervalFn i (h.inside on)).valid _ (colorClass_mono P.color h.sub i)
      (colorClass_nonempty.mpr (h.lower on))
    unfold f U
    rw [(P.colorClass_interval h i).2, piece, ite_eq_right off, ite_eq_left on]
    exact (P.card_class i (h.inside on)).trans ok.2.2.2
  have added : (E \ A).card * (2 * m) ≤ ∑ i ∈ E \ A, f i := by
    apply card_mul_le_sum
    intro i hi
    obtain ⟨on, off⟩ := mem_sdiff.mp hi
    have skip : i ∉ P.fixed A := fun m => off (hs m)
    unfold f U
    rw [(P.colorClass_interval h i).2, piece, ite_eq_right skip, ite_eq_right off, ite_eq_left on]
    exact Nat.mul_le_mul_left _ (P.card_class i (upperEndAt_subset_range h.inside on))
  have whole : ∑ i ∈ E, f i ≤ 2 * U.card := by
    unfold f colorClass
    rw [← mul_sum, sum_card_fiberwise_eq_card_filter]
    exact Nat.mul_le_mul_left _ (card_filter_le ..)
  have size := h.isLowerEnd
  rw [IsColorLowerEnd] at size
  have small : H.card < d := P.card_fixed _ h.inside
  have pos : 0 < A.card := by
    by_contra! no
    have empty := card_eq_zero.mp (Nat.eq_zero_of_le_zero no)
    simp [colorPreimage, empty] at size
    omega
  have hle := le_card_upperEndAt h.inside pos
  have count : G.extra A.card ≤ (E \ A).card := by
    rw [card_sdiff_of_subset ae]
    unfold E
    omega
  rw [card_sdiff_of_subset hs] at active
  have eq₁ := sum_sdiff hs (f := f)
  have eq₂ := sum_sdiff ae (f := f)
  change q ≤ U.card
  rcases need A.card pos with direct|⟨v, wide, ineq⟩
  · have full : 2 * d ≤ ∑ i ∈ A, f i := by
      unfold f colorClass
      rw [← mul_sum, sum_card_fiberwise_eq_card_filter]
      exact Nat.mul_le_mul_left _ (size.1.trans
        (card_le_card (filter_subset_filter _ (P.interval_contains h).2)))
    have more := Nat.mul_le_mul_right (2 * m) count
    rw [show G.extra A.card * (2 * m) = 2 * (G.extra A.card * m) by ring] at more
    omega
  have narrow := arith_bound large small (card_le_card hs)
    (show d - 1 + v ≤ A.card + 2 * (E \ A).card by omega)
  omega

end Coloring
end B0029.ResidueColoring
