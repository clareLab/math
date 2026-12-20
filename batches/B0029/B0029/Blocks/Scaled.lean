module

public import B0029.Blocks.Depth
import Mathlib.Tactic.Linarith

@[expose] public section

namespace B0029.Blocks

variable {d k n a b : ℕ}

def scaledGap (d k a : ℕ) := k - (a - d) / 2

theorem scaled_gap_fits (size : 2 * k + 2 ≤ d) (live : 0 < scaledGap d k a) :
    a + scaledGap d k a + a * scaledGap d k a ≤ d * (k + 2) := by
  let i := (a - d) / 2
  have height : scaledGap d k a + i=k := by unfold scaledGap at *; unfold i; omega
  have upper : a + 1 ≤ d + 2 * i + 2 := by unfold i; omega
  have grow := Nat.mul_le_mul_right (scaledGap d k a + 1) upper
  have decrease := Nat.mul_le_mul_right i size
  have balance := congrArg (fun x => (d + 2 * i + 2) * x) height
  nlinarith [Nat.zero_le (i * i)]

theorem scaled_gap_tie (size : 2 * k + 2 ≤ d) (lt : a < b) (live : 0 < scaledGap d k b)
    (tie : scaledGap d k b = scaledGap d k a) :
    a * (scaledGap d k a + 2) ≤ d * (k + 2) + 1 := by
  let i := (a - d) / 2
  have height : scaledGap d k a + i=k := by unfold scaledGap at *; unfold i; omega
  have upper : a ≤ d + 2 * i := by unfold scaledGap at *; unfold i; omega
  have grow := Nat.mul_le_mul_right (scaledGap d k a + 2) upper
  have decrease := Nat.mul_le_mul_right i size
  have balance := congrArg (fun x => (d + 2 * i) * x) height
  by_cases zero : i = 0
  · rw [zero, Nat.add_zero] at height
    rw [height]
    exact (Nat.mul_le_mul_right _ (by omega : a ≤ d)).trans (Nat.le_succ _)
  nlinarith [Nat.mul_le_mul_right i (show 1 ≤ i by omega)]

def adjustable (size : 2 * k + 2 ≤ d) : Spacing where
  period := d * (k + 2)
  lift := scaledGap d k
  positive := Nat.mul_pos (by omega) (by omega)
  decreasing := by intros; unfold scaledGap; omega
  rising := by intros; unfold scaledGap; omega
  fits := scaled_gap_fits size
  tie := scaled_gap_tie size

theorem scaled (size : 2 * k + 2 ≤ d) (le : d ≤ n) :
    Reaches n d (d + k * (n / (d * (k + 2)))) := by
  have pos : 0 < d := by omega
  let m := n / (d * (k + 2))
  have room : m * (d * (k + 2)) ≤ n := Nat.div_mul_le_self ..
  by_cases big : 2 ≤ m
  · obtain ⟨P⟩ := layout_exists (adjustable size) pos (by omega : 0 < m) room
    apply P.reaches
    intro X A h
    apply P.height big h
    intro a _
    by_cases small : a ≤ d
    · left
      change d + k * m ≤ d + scaledGap d k a * m
      rw [show scaledGap d k a = k by unfold scaledGap; omega]
    right
    refine ⟨2 * k + 1, ?_, ?_⟩
    · change _ ≤ a + 2 * scaledGap d k a
      unfold scaledGap
      omega
    change 2 * (d + k * m) ≤ (2 * k + 1) * m + 2 * (d - 1) + 1
    nlinarith [Nat.sub_add_cancel pos]
  have small : n ≤ d ^ 2 + 5 * d + 2 := by
    have mul := Nat.mul_pos pos (by omega : 0 < k + 2)
    have h := (Nat.div_lt_iff_lt_mul mul).mp (show n / (d * (k + 2)) < 2 from Nat.lt_of_not_ge big)
    nlinarith [Nat.mul_le_mul_left d size]
  apply lower (range_sharp pos le small).1
  unfold target
  apply Nat.add_le_add_left
  apply (Nat.le_div_iff_mul_le (by omega)).mpr
  change k * m * (d + 1) ≤ n - d
  have lt_two (t : ℕ) (lt : t < 2) : t = 0 ∨ t = 1 := by omega
  rcases lt_two m (Nat.lt_of_not_ge big) with zero|one
  · simp [zero]
  rw [one, Nat.one_mul] at room
  rw [one, Nat.mul_one]
  nlinarith [Nat.sub_add_cancel le]

end B0029.Blocks
