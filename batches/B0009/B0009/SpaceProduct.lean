module

public import B0009.GrowingCache
import Mathlib.Tactic.Ring

@[expose] public section

open B0009.Statements

namespace B0009.Pebbling.Repeated
open Finset Resolution Replay

namespace Bounds

def shape (r n : Nat) (hr : 0 < r) (hn : 0 < n) : Shape :=
  ⟨r, n, n, hr, hn, hn⟩

variable {r n s k d l t : Nat} {hr : 0 < r} {hn : 0 < n}

theorem size (hr : 0 < r) (hn : 0 < n) :
    (shape r n hr hn).vertices.card = 2*r*n := by
  rw [Shape.size]
  change r*n+n*r = _
  ring

theorem product (hs : 0 < s) (wide : 4*s ≤ r) (tall : r ≤ n)
    (play : Complete (shape r n hr hn).graph s t) : r*n*n ≤ 16*s*t := by
  let q := (n-1)/(2*s)
  let L := (r-2*s)*n-1
  have fit : q*(2*s) < n := by
    have := Nat.div_mul_le_self (n-1) (2*s)
    unfold q
    omega
  have cover : n ≤ 4*s*q := by
    have round := Nat.mod_add_div (n-1) (2*s)
    have small := Nat.mod_lt (n-1) (show 0 < 2*s by omega)
    rw [show 4*s*q = 2*(2*s*q) by ring]
    unfold q
    omega
  have large : r*n ≤ 4*L := by
    have a := Nat.mul_le_mul_right n (show r ≤ 2*(r-2*s) by omega)
    rw [Nat.mul_assoc] at a
    have b : n ≤ (r-2*s)*n := Nat.le_mul_of_pos_left _ (by omega)
    unfold L
    omega
  have slow : q*L < t := (shape r n hr hn).time_lower play (by change 2*s < r; omega) q fit
  calc
    _ ≤ 4*L * (4*s*q) := Nat.mul_le_mul large cover
    _ = 16*s*(q*L) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ slow.le

theorem lower (hk : 0 < k) (wide : 4 * budget k s ≤ r) (tall : r ≤ n)
    (h : Refutes (problem (shape r n hr hn).graph k) k s Semantic d l) :
    r*n*n ≤ 64 * budget k s * d ∧ d ≤ l := by
  obtain ⟨t, play, time, _⟩ := xor_strategy hk (Limits.apart k _)
    (fun _ _ => Limits.row_card ..) h
  refine ⟨?_, source_downloads h⟩
  calc
    _ ≤ 16 * budget k s * t := product (by unfold budget; omega) wide tall play
    _ ≤ 16 * budget k s * (4*d) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

theorem resolution_lower (hs : 0 < s) (wide : 12*s ≤ r) (tall : r ≤ n)
    (h : Refutes (problem (shape r n hr hn).graph 1) 1 s Semantic d l) :
    r*n*n ≤ 192*s*d ∧ d ≤ l := by
  have le : budget 1 s ≤ 3*s := by simp [budget, supportBound]; omega
  obtain ⟨lb, dl⟩ := lower (by decide : 0 < 1) (by omega) tall h
  exact ⟨lb.trans (Nat.mul_le_mul_right _ (by omega)), dl⟩

end Bounds
end B0009.Pebbling.Repeated
