module

public import B0009.CumulativeCurve
import Mathlib.Tactic.Ring

@[expose] public section

open B0009.Statements

namespace B0009.Pebbling.Repeated.Downloads
open Finset Resolution

theorem simultaneous_gain :
    ∃ C : Nat, 0 < C ∧ ∀ s ≥ C, ∀ gain floor : Nat, ∃ Q : BlockCNF,
      floor < Q.card ∧ (∀ A ∈ Q, ProperClause A ∧ A.card ≤ 6) ∧
      (∃ d l z, Cumulative Q 1 s Syntax d l z) ∧
      (∃ d l z, Cumulative Q 1 (4*C*s) Syntax d l z ∧
        ∀ d' l' z', Cumulative Q 1 s Semantic d' l' z' →
          gain*l < d' ∧ d' ≤ l' ∧ gain*z < z') := by
  obtain ⟨C, K, pos, family⟩ := curve
  refine ⟨C, pos, ?_⟩
  intro s hspace gain floor
  let r := 4*s
  let n := 8*gain*K*r + r + 6*floor + 3
  have hr : 0 < r := by unfold r; omega
  have tall : r ≤ n := by unfold n; omega
  have many : n ≤ r*n := Nat.le_mul_of_pos_left _ hr
  have large : 3 ≤ r*n := by unfold n at *; omega
  obtain ⟨Q, ⟨size, _⟩, width, _, small, d, l, z, fast, len, vol⟩ := family r n hr tall large
  obtain ⟨lower, ds, ls, zs, slow, _⟩ := small s hspace le_rfl
  have count : floor < Q.card := by
    rw [Nat.mul_assoc 2] at size
    unfold n at *
    omega
  rw [show C*r = 4*C*s by unfold r; ring] at fast
  refine ⟨Q, count, width, ⟨ds, ls, zs, slow⟩, d, l, z, fast, ?_⟩
  intro d' l' z' h
  obtain ⟨v, t, dl⟩ := lower d' l' z' h
  have win : 8*gain*K*r * (r*n) < r*n*n := by
    rw [Nat.mul_comm (r*n) n]
    exact Nat.mul_lt_mul_of_pos_right (by unfold n; omega) (by omega)
  have save : 8*(gain*z) < 8*z' := by
    calc
      _ ≤ 8*(gain*(K*(r*r*n))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ vol)
      _ = 8*gain*K*r * (r*n) := by ring
      _ < _ := win.trans_le v
  have speed : 8*(s*(gain*l)) < 8*(s*d') := by
    calc
      _ ≤ 8*(s*(gain*(K*(r*n)))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ len))
      _ = 8*gain*K*s * (r*n) := by ring
      _ ≤ 8*gain*K*r * (r*n) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by unfold r; omega))
      _ < _ := win.trans_le t
  exact ⟨Nat.lt_of_mul_lt_mul_left (by omega : s*(gain*l) < s*d'), dl, by omega⟩

end B0009.Pebbling.Repeated.Downloads
