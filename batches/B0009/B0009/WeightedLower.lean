module

public import B0009.AveragingWindow
import Mathlib.Tactic.Ring

@[expose] public section

open B0009.Statements

namespace B0009.Resolution

variable {Q : BlockCNF} {k d l z s : Nat} {D : Family} {weight : Family → Nat}
    {rule : Family → Formula → Prop}

theorem WeightedTrace.reweight (h : WeightedTrace Q k s rule weight D d l z) (other : Family → Nat)
    (a b c : Nat) (point : ∀ F, Within k s F → a * other F ≤ b * weight F + c) :
    ∃ z', WeightedTrace Q k s rule other D d l z' ∧ a*z' ≤ b*z + c*d := by
  induction h with
  | start => exact ⟨0, .start, by simp⟩
  | @next D _ _ _ _ _ _ prev act ok ih =>
    obtain ⟨x, run, le⟩ := ih
    have := point D prev.source.last
    refine ⟨_, run.next act ok, ?_⟩
    cases act <;> simp only [zero_mul, one_mul, Nat.add_zero, Nat.mul_add, Nat.mul_one] <;> omega

theorem WeightedRefutes.reweight (h : WeightedRefutes Q k s rule weight d l z)
    (other : Family → Nat)
    (a b c : Nat) (point : ∀ F, Within k s F → a * other F ≤ b * weight F + c) :
    ∃ z', WeightedRefutes Q k s rule other d l z' ∧ a*z' ≤ b*z + c*d := by
  obtain ⟨D, run, done⟩ := h
  obtain ⟨x, run', le⟩ := run.reweight other a b c point
  exact ⟨x, ⟨D, run', done⟩, le⟩

end B0009.Resolution

namespace B0009.Pebbling.Repeated.Downloads
open Finset Resolution XorPebbling Bounds

def cappedWeight (r n x : Nat) := if r < 4*x then n else x
def supportWeight (k r n : Nat) (D : Family) := cappedWeight r n (supportBound k (k+1) D.card)
def minCard (r : Nat) (D : Family) := min r D.card

variable {r n k d l z s : Nat} {hr : 0 < r} {hn : 0 < n}

theorem cappedWeight_mono (tall : r ≤ n) {x y : Nat} (le : x ≤ y) :
    cappedWeight r n x ≤ cappedWeight r n y := by
  unfold cappedWeight
  split_ifs <;> omega

theorem supportWeight_lower (hk : 0 < k) (tall : r ≤ n) (large : 3 ≤ r*n)
    (h : WeightedRefutes (problem (shape r n hr hn).graph k) k s Semantic
      (supportWeight k r n) d l z) :
    r*n*n ≤ 8*z := by
  let p := shape r n hr hn
  let L := (r*n-1)/2
  let w (D : Family) := cappedWeight r n (boundary p k D).card
  have zero (D : Family) (free : boundary p k D = ∅) : w D = 0 := by
    simp [w, free, cappedWeight]
  have hw (D : Family) (ok : Within k s D) : w D ≤ supportWeight k r n D :=
    cappedWeight_mono tall (boundary_bound hk ok.2)
  have short (a : Nat) (ha : a ≤ L) : 2*a < p.r*p.b := by
    change 2*a < r*n
    unfold L at ha
    omega
  have step (D E : Family) (a : Nat) (pass : Reach p k D E a) (ha : a ≤ L)
      (_ : Within k s D) (_ : Within k s E) :
      (refutedRows p k E).card ≤ (refutedRows p k D).card + w D + w E := by
    have alt := progress pass (short a ha)
    have cap : (refutedRows p k E).card ≤ n := refutedRows_le ..
    change _ ∨ r < _ at alt
    unfold w cappedWeight
    split_ifs <;> omega
  have le : L*n ≤ 2*z := weight_sum_lower hk h L w zero hw step
  have cmp := Nat.mul_le_mul_right n (show r*n ≤ 4*L by unfold L; omega)
  rw [Nat.mul_assoc 4] at cmp
  omega

theorem minCard_lower (tall : r ≤ n) (large : 3 ≤ r*n)
    (h : WeightedRefutes (problem (shape r n hr hn).graph 1) 1 s Semantic (minCard r) d l z) :
    r*r*n ≤ 32*z := by
  obtain ⟨x, run, bound⟩ := h.reweight (supportWeight 1 r n) r (4*n) 0 (by
    intro D _
    simp only [supportWeight, supportBound, pow_one, Nat.sub_self, pow_zero, one_mul,
      minCard, cappedWeight, Nat.add_zero]
    split
    · have a := Nat.mul_le_mul_right n (show r ≤ 4 * min r D.card by omega)
      rwa [Nat.mul_right_comm] at a
    · rw [min_eq_right (by omega : D.card ≤ r)]
      exact Nat.mul_le_mul_right _ (by omega))
  have lower := Nat.mul_le_mul_left r (supportWeight_lower (by decide : 0 < 1) tall large run)
  rw [Nat.zero_mul, Nat.add_zero, Nat.mul_assoc 4] at bound
  rw [Nat.mul_left_comm r 8, ← Nat.mul_assoc, ← Nat.mul_assoc] at lower
  apply Nat.le_of_mul_le_mul_right _ hn
  rw [Nat.mul_assoc 32, Nat.mul_comm z]
  omega

theorem restricted (tall : r ≤ n) (large : 3 ≤ r*n) (small : 4*s ≤ r)
    (h : WeightedRefutes (problem (shape r n hr hn).graph 1) 1 s Semantic card d l z) :
    r*n*n ≤ 8*z := by
  obtain ⟨x, run, bound⟩ := h.reweight (supportWeight 1 r n) 1 1 0 (by
    intro D ok
    have := ok.1
    simp [supportWeight, cappedWeight, supportBound, show ¬r < 4*D.card by omega])
  have lower := supportWeight_lower (by decide : 0 < 1) tall large run
  exact lower.trans (Nat.mul_le_mul_left 8 (show x ≤ z by simpa using bound))

end B0009.Pebbling.Repeated.Downloads
