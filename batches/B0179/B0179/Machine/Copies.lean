module

public import B0179.Machine.Entry

@[expose] public noncomputable section

namespace B0179.Machine

open B0177

open Matrix

universe u

namespace Multiplicity.Layout

variable {M : Machine} {m t n : ℕ} {β : ℝ} {d : Multiplicity M m t β} (A : d.Layout n)

def position (y : ℕ) (l : Label) (s : Fin 64) (k : ℕ) : ℕ :=
  if s.val < 32 then (if l = .halve then 16 else 32) * k + s.val
  else 32 * y + 32 * k + (s.val - 32)

theorem position_lt {l : Label} {s : Fin 64} {x y z k : ℕ} (hn : l ≠ .divide)
    (hs : l.Active s) (hk : k < if sourceSide s = 0 then x else y)
    (hz : match l with
      | .plain => z = 32 * y
      | .add => z = 32 * y + 32 * x
      | .halve => z = 16 * y
      | .divide => y = 32 * z) :
    position y l s k < z := by
  cases l with
  | divide => contradiction
  | plain =>
    change s.val < 32 at hs
    change z = 32 * y at hz
    simp [sourceSide, position, hs] at hk ⊢
    omega
  | halve =>
    change s.val < 16 at hs
    change z = 16 * y at hz
    simp [sourceSide, position, show s.val < 32 by omega] at hk ⊢
    omega
  | add =>
    change z = 32 * y + 32 * x at hz
    by_cases h : s.val < 32 <;> simp [sourceSide, position, h] at hk ⊢ <;> omega

theorem position_injective {l : Label} {s u : Fin 64} {x y k k' : ℕ}
    (hs : l.Active s) (hu : l.Active u)
    (hk : k < if sourceSide s = 0 then x else y)
    (hk' : k' < if sourceSide u = 0 then x else y)
    (he : position y l s k = position y l u k') : s = u ∧ k = k' := by
  cases l <;> simp only [sourceSide, Label.Active, position] at *
  all_goals split_ifs at * <;> simp_all <;> omega

theorem secondary_offset {s : Fin 64} {i : Fin n} {q : Fin M.states} {b : Fin 2}
    (hi : A.part (sourceSide s) q b i) :
    (A.read i).offset < if sourceSide s = 0 then d.primary (A.read i).time
      else d.secondary (A.read i).time :=
  (A.bounds (by simp : Row.state (sourceSide s) ≠ .unused) hi.1.1).2

end Multiplicity.Layout

end B0179.Machine
