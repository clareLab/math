module

public import B0018.ShortDenominators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0018
open Finset Nat
variable {n C Q h : ℕ} {S : Finset Pair}

theorem exceptional_count (pc : 0 < C) (room : C^2*Q^4 ≤ n)
    (level : Q = C^2*(2^h)^18)
    (live : ∀ z ∈ S, BandPoint n C z.1 z.2 ∧ ¬ WideTangent h Q z) :
    h^2*S.card ≤ 12*n := by
  have pq : 0 < Q := by rw [level]; positivity
  have small : Q ≤ n := by
    refine le_trans ?_ room
    exact (Nat.le_self_pow (by decide : 4 ≠ 0) Q).trans
      (Nat.le_mul_of_pos_left _ (by positivity))
  have gap : 2*(n/Q)+1 ≤ 3*(n/Q) := by
    have := Nat.div_pos small pq
    omega
  calc
    _ ≤ (2^h)^2 * (4*C^2*(2^h)^8 * ((2^h)^8 * (3*(n/Q)))) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 2)
        ((short_count pq live).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ gap)))
    _ = 12*(Q*(n/Q)) := by rw [level]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_div_le ..)

theorem dyadic_band_bound (pc : 0 < C) (room : C^10*(2^h)^72 ≤ n)
    (live : ∀ z ∈ S, BandPoint n C z.1 z.2 ∧ RoughPair (2^h) z) :
    h^2*S.card ≤ 3276*n := by
  classical
  let Q := C^2*(2^h)^18
  have area : C^2*Q^4 ≤ n := by
    unfold Q
    convert room using 1
    ring
  have good : h^2*(S.filter (WideTangent h Q)).card ≤ 3264*n := by
    apply wide_tangent_count area
    intro z hz
    obtain ⟨hz, reg⟩ := mem_filter.mp hz
    exact ⟨(live z hz).1, (live z hz).2, reg⟩
  have bad : h^2*(S.filter (fun z => ¬ WideTangent h Q z)).card ≤ 12*n := by
    apply exceptional_count pc area rfl
    intro z hz
    obtain ⟨hz, exc⟩ := mem_filter.mp hz
    exact ⟨(live z hz).1, exc⟩
  rw [← card_filter_add_card_filter_not (WideTangent h Q), mul_add]
  linarith only [good, bad]

end B0018
