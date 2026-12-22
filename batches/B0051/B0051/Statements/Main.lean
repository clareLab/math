module

public import B0017.Statements.Basic
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Nat.Prime.Defs

@[expose] public section

namespace B0051.Statements

open B0017.Statements

def IsMixedRepresentableOver {I : Type} (q : ℕ) (h : Finset I → ℝ) : Prop :=
  IsRepresentable 2 h ∨
    ∃ f g, IsRepresentable 2 f ∧ (IsRepresentable 2 g ∨ IsRepresentable q g) ∧ h = f + g

/-- R0112 Profiles of up to seven subgroups of (Z/4)^3 are GF(2)/GF(q) mixtures: for every odd prime
  q, R0052 (i) holds with GF(q) in place of GF(7) -/
def OddPrimeSevenSubgroups : Prop :=
  ∀ q : ℕ, q.Prime → Odd q → ∀ (E : Type) [AddCommGroup E] [Finite E], (∀ t : E, t + t = 0) →
    ∀ n ≤ 7, ∀ H : Fin n → AddSubgroup (Cube × E), IsMixedRepresentableOver q (logIndex 2 H)

end B0051.Statements
