module

public import B0013.WideBridge
public import B0013.Radii
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0013.Wide
open Statements Finset

open Numbered

def cost (h m : Nat) := size (Choice h m) + size (Proof h m)
def nvars (h m n : Nat) := size (Wire h m n)

theorem early_inj (h m n : Nat) : Function.Injective (ask (h := h) (m := m) (n := n)) :=
  fun _ _ e => Sum.inr.inj (Sum.inl.inj e)

theorem late_inj (h m n : Nat) : Function.Injective (answer (h := h) (m := m) (n := n)) :=
  fun _ _ e => Sum.inr.inj (Sum.inr.inj e)

theorem charged (h m n : Nat) :
    (X h m n ∪ (later h m n).2).card = cost h m := by
  have dis := (ordered h m n).2.1.mono_right subset_union_right
  rw [card_union_of_disjoint dis]
  exact congrArg₂ (· + ·) (region_card (early_inj h m n)) (region_card (late_inj h m n))

theorem costs (h m : Nat) :
    cost h m = (4*h^2+4*h+3)*m + (3*h^2+4*h+2) := by
  rw [cost, terminals]
  ring

theorem nvars_eq (h m n : Nat) :
    nvars h m n = n + cost h m + h*m^(h+1) := by
  change n + size (Choice h m) + (h*m^(h+1) + size (Proof h m)) = _
  unfold cost
  ac_rfl

theorem rows (h m : Nat) :
    price h m = (3*h^2+3*h+2)*m + (4*h^2+5*h+3) + h*m^(h+1) + 3*m^degree h := by
  unfold price
  ring

def factor (h : Nat) := 7*h^2 + 8*h + 5

theorem linear (h m : Nat) (pos : 0 < m) : cost h m ≤ factor h * m := by
  rw [costs, factor]
  have pay := Nat.le_mul_of_pos_right (3*h^2+4*h+2) pos
  linarith only [pay, Nat.zero_le m]

theorem degree_eq (h : Nat) : exponent (h+2) = degree h := by
  simp [exponent, degree]

theorem dominant {h m : Nat} (wide : 0 < h) (pos : 0 < m) :
    m^(h+1) ≤ m^degree h := by
  have e : h+1 ≤ (h+1)*h+1 := (Nat.le_mul_of_pos_right _ wide).trans (Nat.le_succ _)
  exact Nat.pow_le_pow_right pos e

theorem row_bound {h m : Nat} (wide : 0 < h) (pos : 0 < m) :
    price h m ≤ (factor h + h + 3)*m^degree h := by
  rw [rows, factor]
  have big : m ≤ m^degree h := Nat.le_self_pow (by simp [degree]) _
  have x := Nat.mul_le_mul_left (3*h^2+3*h+2) big
  have y := Nat.le_mul_of_pos_right (4*h^2+5*h+3) (pos.trans_le big)
  have z := Nat.mul_le_mul_left h (dominant wide pos)
  linarith only [x, y, z]

end B0013.Wide
