module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Logic.Function.Iterate

@[expose] public noncomputable section

namespace B0179

inductive Shift where
  | down
  | stay
  | up
  deriving DecidableEq

namespace Shift

def apply : Shift → ℕ → ℕ
  | down, a => a - 1
  | stay, a => a
  | up, a => a + 1

theorem apply_le (s : Shift) (a : ℕ) : s.apply a ≤ a + 1 := by
  cases s <;> simp only [apply] <;> omega

end Shift

inductive Label where
  | plain
  | add
  | halve
  | divide
  deriving DecidableEq

namespace Label

def factor (b : ℝ) : Label → ℝ
  | plain => b
  | add => b
  | halve => b / 2
  | divide => 1 / b

def increment : Label → ℝ
  | add => 1
  | _ => 0

end Label

structure Edge (Q k : ℕ) where
  target : Fin Q
  shift : Fin k → Shift
  label : Label

structure Machine where
  states : ℕ
  counters : ℕ
  start : Fin states
  final : Fin states
  test : Fin states → Option (Fin counters)
  edge : Fin states → Fin 2 → Edge states counters

namespace Machine

variable (M : Machine)

abbrev Config := Fin M.states × (Fin M.counters → ℕ)

def branch (i : Fin M.counters) (a : Fin M.counters → ℕ) : Fin 2 := if a i = 0 then 0 else 1

def move (e : Edge M.states M.counters) (a : Fin M.counters → ℕ) : M.Config :=
  (e.target, fun i => (e.shift i).apply (a i))

def step (c : M.Config) : M.Config :=
  match M.test c.1 with
  | none => c
  | some i => M.move (M.edge c.1 (M.branch i c.2)) c.2

def config (a : Fin M.counters → ℕ) (j : ℕ) : M.Config := M.step^[j] (M.start, a)

theorem config_succ (a : Fin M.counters → ℕ) (j : ℕ) :
    M.config a (j + 1) = M.step (M.config a j) := by
  rw [config, config, Function.iterate_succ_apply']

def WellFormed : Prop :=
  ∀ q β i, (M.edge q β).shift i = Shift.down → M.test q = some i ∧ β = 1

structure Run (a : Fin M.counters → ℕ) (T : ℕ) : Prop where
  running : ∀ j < T, (M.test (M.config a j).1).isSome
  halted : M.test (M.config a T).1 = none

def edgeAt (a : Fin M.counters → ℕ) (j : ℕ) : Edge M.states M.counters :=
  match M.test (M.config a j).1 with
  | none => M.edge (M.config a j).1 0
  | some i => M.edge (M.config a j).1 (M.branch i (M.config a j).2)

theorem config_succ_of_test {a : Fin M.counters → ℕ} {j : ℕ} {i : Fin M.counters}
    (h : M.test (M.config a j).1 = some i) :
    M.config a (j + 1) = M.move (M.edgeAt a j) (M.config a j).2 := by
  rw [config_succ, step, edgeAt, h]

def output (b : ℝ) (a : Fin M.counters → ℕ) : ℕ → ℝ
  | 0 => 0
  | j + 1 => (M.edgeAt a j).label.factor b * output b a j +
      (M.edgeAt a j).label.increment * b ^ (j + 1)

theorem counter_le (a : Fin M.counters → ℕ) (j : ℕ) (i : Fin M.counters) :
    (M.config a j).2 i ≤ a i + j := by
  induction j with
  | zero => exact le_refl _
  | succ j ih =>
    rw [config_succ, step]
    split
    · exact ih.trans (Nat.le_succ _)
    · simp only [move]
      exact (Shift.apply_le _ _).trans (by omega)

end Machine

end B0179
