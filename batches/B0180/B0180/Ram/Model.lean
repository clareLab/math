module

public import B0180.Statements.Main
import Mathlib.Tactic.Common

@[expose] public section

open B0041 B0041.Statements

namespace B0180

open B0180.Statements.WordRam

variable {w : ℕ} {P : List Instruction} {c : Configuration}

theorem run_zero (w : ℕ) (P : List Instruction) (c : Configuration) : run w P 0 c = c := rfl

theorem run_succ (w : ℕ) (P : List Instruction) (k : ℕ) (c : Configuration) :
    run w P (k + 1) c = run w P k (step w P c) :=
  Function.iterate_succ_apply _ _ _

theorem run_succ' (w : ℕ) (P : List Instruction) (k : ℕ) (c : Configuration) :
    run w P (k + 1) c = step w P (run w P k c) :=
  Function.iterate_succ_apply' _ _ _

theorem run_add (w : ℕ) (P : List Instruction) (k m : ℕ) (c : Configuration) :
    run w P (k + m) c = run w P m (run w P k c) := by
  unfold run
  rw [add_comm, Function.iterate_add_apply]

theorem step_of_status_ne_run (h : c.status ≠ Status.run) : step w P c = c := by
  unfold step
  cases hs : c.status with
  | run => exact absurd hs h
  | halt => rfl
  | fault => rfl

theorem run_of_status_ne_run (h : c.status ≠ Status.run) : ∀ k, run w P k c = c
  | 0 => rfl
  | k + 1 => by rw [run_succ, step_of_status_ne_run h, run_of_status_ne_run h k]

theorem status_halt_of_le {k k' : ℕ} (h : (run w P k c).status = Status.halt) (hk : k ≤ k') :
    (run w P k' c).status = Status.halt := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [run_add, run_of_status_ne_run (by rw [h]; exact fun e => Status.noConfusion e)]
  exact h

theorem setRegister_of_lt {a : Fin 16} {v : ℤ} (hv : |v| < 2 ^ (w - 1)) :
    c.setRegister w a v =
      { c with registers := Function.update c.registers a v, pc := c.pc + 1 } := by
  unfold Configuration.setRegister
  rw [ite_eq_left hv]

theorem step_const {a : Fin 16} {v : ℤ} (hs : c.status = Status.run)
    (hp : P[c.pc]? = some (Instruction.const a v)) : step w P c = c.setRegister w a v := by
  unfold step
  rw [hs]
  simp only [hp]

theorem step_mov {a b : Fin 16} (hs : c.status = Status.run)
    (hp : P[c.pc]? = some (Instruction.mov a b)) :
    step w P c = c.setRegister w a (c.registers b) := by
  unfold step
  rw [hs]
  simp only [hp]

theorem step_load {a b : Fin 16} (hs : c.status = Status.run)
    (hp : P[c.pc]? = some (Instruction.load a b)) (hb : 0 ≤ c.registers b) :
    step w P c = c.setRegister w a (c.memory (c.registers b).toNat) := by
  unfold step
  rw [hs]
  simp only [hp, ite_eq_left hb]

theorem step_store {a b : Fin 16} (hs : c.status = Status.run)
    (hp : P[c.pc]? = some (Instruction.store a b)) (ha : 0 ≤ c.registers a) :
    step w P c = { c with
      memory := Function.update c.memory (c.registers a).toNat (c.registers b)
      pc := c.pc + 1 } := by
  unfold step
  rw [hs]
  simp only [hp, ite_eq_left ha]

theorem step_op {o : Operation} {a b e : Fin 16} {v : ℤ} (hs : c.status = Status.run)
    (hp : P[c.pc]? = some (Instruction.op o a b e))
    (hv : o.eval (c.registers b) (c.registers e) = some v) :
    step w P c = c.setRegister w a v := by
  unfold step
  rw [hs]
  simp only [hp, hv]

theorem step_jmp {k : ℕ} (hs : c.status = Status.run)
    (hp : P[c.pc]? = some (Instruction.jmp k)) : step w P c = { c with pc := k } := by
  unfold step
  rw [hs]
  simp only [hp]

theorem step_jnz {a : Fin 16} {k : ℕ} (hs : c.status = Status.run)
    (hp : P[c.pc]? = some (Instruction.jnz a k)) :
    step w P c = { c with pc := if c.registers a = 0 then c.pc + 1 else k } := by
  unfold step
  rw [hs]
  simp only [hp]

theorem step_halt (hs : c.status = Status.run) (hp : P[c.pc]? = some Instruction.halt) :
    step w P c = { c with status := Status.halt } := by
  unfold step
  rw [hs]
  simp only [hp]

end B0180
