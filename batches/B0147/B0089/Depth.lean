module

public import B0089.Interval
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0089

open B0009 B0009.Statements B0009.Resolution B0009.Pebbling B0009.Pebbling.XorPebbling
  B0009.Pebbling.Repeated B0009.Pebbling.Repeated.Bounds B0009.Pebbling.Repeated.Downloads
  Finset

def finalDepth (A m k s : Nat) := m * (8*A*m*(supportBound k (k+1) s + 1))

variable {r n k s A m : Nat}

theorem final_segment_interval (ha : 0 < A) (hm : 0 < m) (hk : 0 < k) (hr : 0 < r)
    (hn : 0 < n) (hheight : finalDepth A m k s ≤ n)
    (T : Statements.Refutation (problem (shape r n hr hn).graph k) k s Semantic)
    (hdownloads : T.downloads T.last ≤ A * (n*r)) :
    ∃ a b H, SupportInterval T (n - finalDepth A m k s) a b H ∧ m*(r-H.card) ≤ 2*r ∧
      (supportBound k (k+1) s + 1)*r ≤ T.downloads b - T.downloads a := by
  let S := supportBound k (k+1) s + 1
  let W := 8*A*m*S
  let q := A*n/W+1
  let p := shape r n hr hn
  have ps : 0 < S := Nat.succ_pos _
  have pw : 0 < W := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 8) ha) hm) ps
  have tail : 0 < finalDepth A m k s := Nat.mul_pos hm pw
  have upper : W ≤ A*n :=
    (Nat.le_mul_of_pos_left W hm).trans (hheight.trans (Nat.le_mul_of_pos_left _ ha))
  have cover : A*n ≤ q*W := by
    have := Nat.mod_add_div (A*n) W
    have := Nat.mod_lt (A*n) pw
    unfold q
    rw [Nat.succ_mul, Nat.mul_comm (A*n/W)]
    omega
  have bound : q*W ≤ 2*(A*n) := by
    have := Nat.div_mul_le_self (A*n) W
    unfold q
    rw [Nat.succ_mul]
    omega
  have time : T.downloads T.last ≤ q*(W*r) :=
    hdownloads.trans (by rw [← Nat.mul_assoc, ← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ cover)
  have size : levelStep p k s (S*r) ≤ 3*S*r := by
    change S*r + 2*supportBound k (k+1) s*r + 1 ≤ _
    unfold S
    rw [Nat.mul_assoc 2, Nat.mul_assoc 3, Nat.succ_mul]
    omega
  have large : q * (m * levelStep p k s (S*r)) < n*r := by
    have h : 8*A*(q * (m * levelStep p k s (S*r))) < 8*A*(n*r) := by
      calc
        _ ≤ 8*A*(q*(m*(3*S*r))) := Nat.mul_le_mul_left _
          (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ size))
        _ = 3*(q*W)*r := by unfold W; ring
        _ ≤ 3*(2*(A*n))*r := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ bound)
        _ = 6*(A*(n*r)) := by ring
        _ < 8*(A*(n*r)) := Nat.mul_lt_mul_of_pos_right (by decide)
          (Nat.mul_pos ha (Nat.mul_pos hn hr))
        _ = _ := by ring
    exact Nat.lt_of_mul_lt_mul_left h
  obtain ⟨a,b,H,keep,long,miss⟩ := exists_supportInterval (T := T) hk hm
    (show n - finalDepth A m k s < n by omega) time large
  change r - H.card ≤ W*r / (n - (n - finalDepth A m k s)) + r/m at miss
  rw [Nat.sub_sub_self hheight] at miss
  have left : m*(W*r/finalDepth A m k s) ≤ r := by
    apply Nat.le_of_mul_le_mul_right _ pw
    rw [Nat.mul_right_comm, Nat.mul_comm r W]
    rw [show m*W = finalDepth A m k s from rfl, Nat.mul_comm (finalDepth A m k s)]
    exact Nat.div_mul_le_self ..
  have le := Nat.mul_le_mul_left m miss
  rw [Nat.mul_add] at le
  have := Nat.mul_div_le r m
  exact ⟨a,b,H,keep,by omega,long⟩

end B0089
