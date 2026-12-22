module

public import B0029.ResidueColoring.Scaled
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0029.ResidueColoring

variable {d n r : ℕ}

theorem exists_params (two : 2 ≤ d) (r : ℕ) :
    ∃ k m : ℕ, 2 * k + 2 ≤ d ∧ m * (d * (k + 2)) ≤ d + (d + 1) * r ∧
      d * r ≤ d * (k * m) + 5 * r + 2 * d ∨
      k = 0 ∧ m = 0 ∧ d * r ≤ 5 * r + 2 * d := by
  have pos : 0 < d := by omega
  let c := r / d
  let u := r + 1 + c
  let m := 2 * r / d + 1
  let t := u / m
  have mp : 0 < m := Nat.succ_pos _
  have small : m * d ≤ 2 * r + d := by
    unfold m
    rw [Nat.succ_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self ..) _
  have big : 2 * r < m * d := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _)
  have short : r < (c + 1) * d := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _)
  have extra : c + 1 ≤ m := Nat.succ_le_succ (Nat.div_le_div_right (by omega))
  have cap : 2 * t ≤ d + 2 := by
    have fill : t * m ≤ u := Nat.div_mul_le_self ..
    apply Nat.le_of_mul_le_mul_right _ mp
    unfold u at fill
    nlinarith
  have poor : u < (t + 1) * m := (Nat.div_lt_iff_lt_mul mp).mp (Nat.lt_succ_self _)
  let k := t - 2
  have excess : d * r ≤ d * (k * m) + 5 * r + 2 * d := by
    have left : r + c + 2 ≤ k * m + 3 * m := by
      have l := Nat.mul_le_mul_right m (show t + 1 ≤ k + 3 by unfold k; omega)
      unfold u at poor
      nlinarith
    have bound := Nat.mul_le_mul_left d left
    nlinarith only [bound, small, short]
  by_cases low : t < 2
  · have zero : k = 0 := by unfold k; omega
    exact ⟨0, 0, .inr ⟨rfl, rfl, by simpa [zero] using excess⟩⟩
  refine ⟨k, m, .inl ⟨by unfold k; omega, ?_, excess⟩⟩
  rw [show k + 2 = t by unfold k; omega]
  have fill : m * t ≤ u := by rw [Nat.mul_comm]; exact Nat.div_mul_le_self ..
  have cover : c * d ≤ r := Nat.div_mul_le_self ..
  have fit := Nat.mul_le_mul_left d fill
  unfold u at fit
  nlinarith only [fit, cover]

theorem approximation (pos : 0 < d) (le : d ≤ n) :
    ∃ q, HasPartition n d q ∧ d * (optimalQ n d - q) ≤ 5 * ((n - d) / (d + 1)) + 2 * d := by
  let r := (n - d) / (d + 1)
  have base : d + (d + 1) * r ≤ n := by
    rw [Nat.mul_comm (d + 1)]
    have fit : r * (d + 1) ≤ n - d := Nat.div_mul_le_self ..
    omega
  by_cases two : 2 ≤ d
  · obtain ⟨k, m, ⟨size, hle, need⟩|⟨rfl, rfl, need⟩⟩ := exists_params two r
    · have cover := hasPartition_scaled size le
      have enough : m ≤ n / (d * (k + 2)) :=
        (Nat.le_div_iff_mul_le (Nat.mul_pos pos (by omega))).mpr (hle.trans base)
      have good := hasPartition_mono cover (Nat.add_le_add_left (Nat.mul_le_mul_left k enough) d)
      refine ⟨d + k * m, good, ?_⟩
      change d * (d + r - (d + k * m)) ≤ 5 * r + 2 * d
      rw [Nat.add_sub_add_left, Nat.mul_sub]
      omega
    have cover := hasPartition_scaled (k := 0) two le
    refine ⟨d, hasPartition_mono cover (Nat.le_add_right ..), ?_⟩
    simpa only [optimalQ, Nat.add_sub_cancel_left] using need
  have one : d = 1 := by omega
  subst d
  refine ⟨(n + 1) / 2, Words.One.hasPartition_one _ le, ?_⟩
  unfold optimalQ
  omega

end B0029.ResidueColoring
