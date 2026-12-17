module

public import B0009.SlidingCharge
import Mathlib.Tactic.Ring

@[expose] public section

open B0009.Statements

namespace B0009.Resolution

variable {Q : BlockCNF} {k d l z s : Nat} {D : Family} {fee : Family → Nat}
    {rule : Family → Formula → Prop}

theorem Meter.reprice (h : Meter Q k s rule fee D d l z) (other : Family → Nat)
    (a b c : Nat) (point : ∀ F, Within k s F → a * other F ≤ b * fee F + c) :
    ∃ z', Meter Q k s rule other D d l z' ∧ a*z' ≤ b*z + c*d := by
  induction h with
  | start => exact ⟨0, .start, by simp⟩
  | @next D _ _ _ _ _ _ prev act ok ih =>
    obtain ⟨x, run, le⟩ := ih
    have := point D prev.source.last
    refine ⟨_, run.next act ok, ?_⟩
    cases act <;> simp only [zero_mul, one_mul, Nat.add_zero, Nat.mul_add, Nat.mul_one] <;> omega

theorem Billed.reprice (h : Billed Q k s rule fee d l z) (other : Family → Nat)
    (a b c : Nat) (point : ∀ F, Within k s F → a * other F ≤ b * fee F + c) :
    ∃ z', Billed Q k s rule other d l z' ∧ a*z' ≤ b*z + c*d := by
  obtain ⟨D, run, done⟩ := h
  obtain ⟨x, run', le⟩ := run.reprice other a b c point
  exact ⟨x, ⟨D, run', done⟩, le⟩

end B0009.Resolution

namespace B0009.Pebbling.Repeated.Cost
open Finset Resolution Replay Bounds

def rate (r n x : Nat) := if r < 4*x then n else x
def toll (k r n : Nat) (D : Family) := rate r n (supportBound k (k+1) D.card)
def clipped (r : Nat) (D : Family) := min r D.card

variable {r n k d l z s : Nat} {hr : 0 < r} {hn : 0 < n}

theorem rate_mono (tall : r ≤ n) {x y : Nat} (le : x ≤ y) : rate r n x ≤ rate r n y := by
  unfold rate
  split_ifs <;> omega

theorem toll_lower (hk : 0 < k) (tall : r ≤ n) (large : 3 ≤ r*n)
    (h : Billed (problem (shape r n hr hn).graph k) k s Semantic (toll k r n) d l z) :
    r*n*n ≤ 8*z := by
  let p := shape r n hr hn
  let L := (r*n-1)/2
  let w (D : Family) := rate r n (boundary p k D).card
  have zero (D : Family) (free : boundary p k D = ∅) : w D = 0 := by
    simp [w, free, rate]
  have pay (D : Family) (ok : Within k s D) : w D ≤ toll k r n D :=
    rate_mono tall (boundary_bound hk ok.2)
  have short (a : Nat) (ha : a ≤ L) : 2*a < p.r*p.b := by
    change 2*a < r*n
    unfold L at ha
    omega
  have step (D E : Family) (a : Nat) (pass : Pass p k D E a) (ha : a ≤ L)
      (_ : Within k s D) (_ : Within k s E) :
      (lost p k E).card ≤ (lost p k D).card + w D + w E := by
    have alt := progress pass (short a ha)
    have cap : (lost p k E).card ≤ n := lost_le ..
    change _ ∨ r < _ at alt
    unfold w rate
    split_ifs <;> omega
  have le : L*n ≤ 2*z := integrate hk h L w zero pay step
  have cmp := Nat.mul_le_mul_right n (show r*n ≤ 4*L by unfold L; omega)
  rw [Nat.mul_assoc 4] at cmp
  omega

theorem clipped_lower (tall : r ≤ n) (large : 3 ≤ r*n)
    (h : Billed (problem (shape r n hr hn).graph 1) 1 s Semantic (clipped r) d l z) :
    r*r*n ≤ 32*z := by
  obtain ⟨x, run, bound⟩ := h.reprice (toll 1 r n) r (4*n) 0 (by
    intro D _
    simp only [toll, supportBound, pow_one, Nat.sub_self, pow_zero, one_mul,
      clipped, rate, Nat.add_zero]
    split
    · have a := Nat.mul_le_mul_right n (show r ≤ 4 * min r D.card by omega)
      rwa [Nat.mul_right_comm] at a
    · rw [min_eq_right (by omega : D.card ≤ r)]
      exact Nat.mul_le_mul_right _ (by omega))
  have lower := Nat.mul_le_mul_left r (toll_lower (by decide : 0 < 1) tall large run)
  rw [Nat.zero_mul, Nat.add_zero, Nat.mul_assoc 4] at bound
  rw [Nat.mul_left_comm r 8, ← Nat.mul_assoc, ← Nat.mul_assoc] at lower
  apply Nat.le_of_mul_le_mul_right _ hn
  rw [Nat.mul_assoc 32, Nat.mul_comm z]
  omega

theorem restricted (tall : r ≤ n) (large : 3 ≤ r*n) (small : 4*s ≤ r)
    (h : Billed (problem (shape r n hr hn).graph 1) 1 s Semantic card d l z) :
    r*n*n ≤ 8*z := by
  obtain ⟨x, run, bound⟩ := h.reprice (toll 1 r n) 1 1 0 (by
    intro D ok
    have := ok.1
    simp [toll, rate, supportBound, show ¬r < 4*D.card by omega])
  have lower := toll_lower (by decide : 0 < 1) tall large run
  exact lower.trans (Nat.mul_le_mul_left 8 (show x ≤ z by simpa using bound))

end B0009.Pebbling.Repeated.Cost
