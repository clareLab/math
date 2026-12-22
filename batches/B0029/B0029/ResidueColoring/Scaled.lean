module

public import B0029.ResidueColoring.Linear
import Mathlib.Tactic.Linarith

@[expose] public section

namespace B0029.ResidueColoring

variable {d k n a b : ℕ}

def scaledExtra (d k a : ℕ) := k - (a - d) / 2

theorem scaledExtra_bound (size : 2 * k + 2 ≤ d) (hpos : 0 < scaledExtra d k a) :
    a + scaledExtra d k a + a * scaledExtra d k a ≤ d * (k + 2) := by
  let i := (a - d) / 2
  have height : scaledExtra d k a + i=k := by unfold scaledExtra at *; unfold i; omega
  have upper : a + 1 ≤ d + 2 * i + 2 := by unfold i; omega
  have grow := Nat.mul_le_mul_right (scaledExtra d k a + 1) upper
  have decrease := Nat.mul_le_mul_right i size
  have balance := congrArg (fun x => (d + 2 * i + 2) * x) height
  nlinarith [Nat.zero_le (i * i)]

theorem scaledExtra_bound_of_eq (size : 2 * k + 2 ≤ d) (lt : a < b) (hpos : 0 < scaledExtra d k b)
    (tie : scaledExtra d k b = scaledExtra d k a) :
    a * (scaledExtra d k a + 2) ≤ d * (k + 2) + 1 := by
  let i := (a - d) / 2
  have height : scaledExtra d k a + i=k := by unfold scaledExtra at *; unfold i; omega
  have upper : a ≤ d + 2 * i := by unfold scaledExtra at *; unfold i; omega
  have grow := Nat.mul_le_mul_right (scaledExtra d k a + 2) upper
  have decrease := Nat.mul_le_mul_right i size
  have balance := congrArg (fun x => (d + 2 * i) * x) height
  by_cases zero : i = 0
  · rw [zero, Nat.add_zero] at height
    rw [height]
    exact (Nat.mul_le_mul_right _ (by omega : a ≤ d)).trans (Nat.le_succ _)
  nlinarith [Nat.mul_le_mul_right i (show 1 ≤ i by omega)]

def scaledSchedule (size : 2 * k + 2 ≤ d) : ExtraSchedule where
  modulus := d * (k + 2)
  extra := scaledExtra d k
  modulus_pos := Nat.mul_pos (by omega) (by omega)
  extra_anti := by intros; unfold scaledExtra; omega
  add_extra_mono := by intros; unfold scaledExtra; omega
  extra_bound := scaledExtra_bound size
  extra_bound_of_eq := scaledExtra_bound_of_eq size

theorem hasPartition_scaled (size : 2 * k + 2 ≤ d) (le : d ≤ n) :
    HasPartition n d (d + k * (n / (d * (k + 2)))) := by
  have pos : 0 < d := by omega
  let m := n / (d * (k + 2))
  have hle : m * (d * (k + 2)) ≤ n := Nat.div_mul_le_self ..
  by_cases big : 2 ≤ m
  · obtain ⟨P⟩ := coloring_nonempty (scaledSchedule size) pos (by omega : 0 < m) hle
    apply P.hasPartition
    intro X A h
    apply P.le_card_interval_snd big h
    intro a _
    by_cases small : a ≤ d
    · left
      change d + k * m ≤ d + scaledExtra d k a * m
      rw [show scaledExtra d k a = k by unfold scaledExtra; omega]
    right
    refine ⟨2 * k + 1, ?_, ?_⟩
    · change _ ≤ a + 2 * scaledExtra d k a
      unfold scaledExtra
      omega
    change 2 * (d + k * m) ≤ (2 * k + 1) * m + 2 * (d - 1) + 1
    nlinarith [Nat.sub_add_cancel pos]
  have small : n ≤ d ^ 2 + 5 * d + 2 := by
    have mul := Nat.mul_pos pos (by omega : 0 < k + 2)
    have h := (Nat.div_lt_iff_lt_mul mul).mp (show n / (d * (k + 2)) < 2 from Nat.lt_of_not_ge big)
    nlinarith [Nat.mul_le_mul_left d size]
  apply hasPartition_mono (hasPartition_optimalQ_of_le pos le small)
  unfold optimalQ
  apply Nat.add_le_add_left
  apply (Nat.le_div_iff_mul_le (by omega)).mpr
  change k * m * (d + 1) ≤ n - d
  have lt_two (t : ℕ) (lt : t < 2) : t = 0 ∨ t = 1 := by omega
  rcases lt_two m (Nat.lt_of_not_ge big) with zero|one
  · simp [zero]
  rw [one, Nat.one_mul] at hle
  rw [one, Nat.mul_one]
  nlinarith [Nat.sub_add_cancel le]

end B0029.ResidueColoring
