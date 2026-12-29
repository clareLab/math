module

public import B0180.Ram.Model

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

open B0180.Statements.WordRam

structure State where
  memory : ℕ → ℤ
  arrays : ℕ → ℕ → ℤ

inductive Expression
  | const (v : ℤ)
  | cell (j : ℕ) (e : Expression)
  | memory (e : Expression)
  | op (o : Operation) (e₁ e₂ : Expression)

inductive Statement
  | skip
  | write (j : ℕ) (e₁ e₂ : Expression)
  | writeMemory (e₁ e₂ : Expression)
  | seq (s₁ s₂ : Statement)
  | ite (e : Expression) (s₁ s₂ : Statement)
  | loop (e : Expression) (s : Statement)

def register (t : ℕ) : Fin 16 := ⟨t % 16, Nat.mod_lt _ (by decide)⟩

namespace Expression

def depth : Expression → ℕ
  | const _ => 1
  | cell _ e => max e.depth 2
  | memory e => e.depth
  | op _ e₁ e₂ => max e₁.depth (e₂.depth + 1)

def length : Expression → ℕ
  | const _ => 1
  | cell _ e => e.length + 6
  | memory e => e.length + 1
  | op _ e₁ e₂ => e₁.length + e₂.length + 1

def eval (A M base : ℕ) (σ : State) : Expression → Option ℤ
  | const v => if |v| ≤ M then some v else none
  | cell j e => (e.eval A M base σ).bind fun i =>
      if j < A ∧ 0 ≤ i ∧ i ≤ M ∧ |σ.arrays j i.toNat| ≤ M then some (σ.arrays j i.toNat)
      else none
  | memory e => (e.eval A M base σ).bind fun i =>
      if 0 ≤ i ∧ i < base ∧ |σ.memory i.toNat| ≤ M then some (σ.memory i.toNat) else none
  | op o e₁ e₂ => (e₁.eval A M base σ).bind fun x => (e₂.eval A M base σ).bind fun y =>
      (o.eval x y).bind fun v => if |v| ≤ M then some v else none

def compile (A t : ℕ) : Expression → List Instruction
  | const v => [.const (register t) v]
  | cell j e => e.compile A t ++
      [.const (register (t + 1)) (A : ℤ),
        .op .mul (register t) (register t) (register (t + 1)),
        .const (register (t + 1)) (j : ℤ),
        .op .add (register t) (register t) (register (t + 1)),
        .op .add (register t) (register t) 15, .load (register t) (register t)]
  | memory e => e.compile A t ++ [.load (register t) (register t)]
  | op o e₁ e₂ => e₁.compile A t ++ e₂.compile A (t + 1) ++
      [.op o (register t) (register t) (register (t + 1))]

end Expression

namespace Statement

def length : Statement → ℕ
  | skip => 0
  | write _ e₁ e₂ => e₁.length + e₂.length + 6
  | writeMemory e₁ e₂ => e₁.length + e₂.length + 1
  | seq s₁ s₂ => s₁.length + s₂.length
  | ite e s₁ s₂ => e.length + 1 + s₂.length + 1 + s₁.length
  | loop e s => e.length + 2 + s.length + 1

def compile (A : ℕ) : Statement → ℕ → List Instruction
  | skip, _ => []
  | write j e₁ e₂, _ => e₁.compile A 0 ++ e₂.compile A 1 ++
      [.const 2 (A : ℤ), .op .mul 0 0 2, .const 2 (j : ℤ), .op .add 0 0 2, .op .add 0 0 15,
        .store 0 1]
  | writeMemory e₁ e₂, _ => e₁.compile A 0 ++ e₂.compile A 1 ++ [.store 0 1]
  | seq s₁ s₂, p => s₁.compile A p ++ s₂.compile A (p + s₁.length)
  | ite e s₁ s₂, p => e.compile A 0 ++ [.jnz 0 (p + e.length + 1 + s₂.length + 1)] ++
      s₂.compile A (p + e.length + 1) ++
      [.jmp (p + e.length + 1 + s₂.length + 1 + s₁.length)] ++
      s₁.compile A (p + e.length + 1 + s₂.length + 1)
  | loop e s, p => e.compile A 0 ++
      [.jnz 0 (p + e.length + 2), .jmp (p + e.length + 2 + s.length + 1)] ++
      s.compile A (p + e.length + 2) ++ [.jmp p]

end Statement

open Expression Statement in
inductive BigStep (A M base : ℕ) : Statement → State → ℕ → State → Prop
  | skip (σ : State) : BigStep A M base .skip σ 0 σ
  | write {j : ℕ} {e₁ e₂ : Expression} {σ : State} {i v : ℤ}
      (h₁ : e₁.eval A M base σ = some i) (h₂ : e₂.eval A M base σ = some v)
      (d₁ : e₁.depth ≤ 15) (d₂ : e₂.depth ≤ 14) (hj : j < A) (hi : 0 ≤ i) (hiM : i ≤ M) :
      BigStep A M base (.write j e₁ e₂) σ (e₁.length + e₂.length + 6)
        { σ with arrays := Function.update σ.arrays j (Function.update (σ.arrays j) i.toNat v) }
  | writeMemory {e₁ e₂ : Expression} {σ : State} {i v : ℤ}
      (h₁ : e₁.eval A M base σ = some i) (h₂ : e₂.eval A M base σ = some v)
      (d₁ : e₁.depth ≤ 15) (d₂ : e₂.depth ≤ 14) (hi : 0 ≤ i) (hb : i < base) :
      BigStep A M base (.writeMemory e₁ e₂) σ (e₁.length + e₂.length + 1)
        { σ with memory := Function.update σ.memory i.toNat v }
  | seq {s₁ s₂ : Statement} {σ σ₁ σ₂ : State} {k₁ k₂ : ℕ} :
      BigStep A M base s₁ σ k₁ σ₁ → BigStep A M base s₂ σ₁ k₂ σ₂ →
      BigStep A M base (.seq s₁ s₂) σ (k₁ + k₂) σ₂
  | iteTrue {e : Expression} {s₁ s₂ : Statement} {σ σ' : State} {v : ℤ} {k : ℕ}
      (he : e.eval A M base σ = some v) (hv : v ≠ 0) (de : e.depth ≤ 15) :
      BigStep A M base s₁ σ k σ' → BigStep A M base (.ite e s₁ s₂) σ (e.length + 1 + k) σ'
  | iteFalse {e : Expression} {s₁ s₂ : Statement} {σ σ' : State} {k : ℕ}
      (he : e.eval A M base σ = some 0) (de : e.depth ≤ 15) :
      BigStep A M base s₂ σ k σ' → BigStep A M base (.ite e s₁ s₂) σ (e.length + 1 + k + 1) σ'
  | loopExit {e : Expression} {s : Statement} {σ : State}
      (he : e.eval A M base σ = some 0) (de : e.depth ≤ 15) :
      BigStep A M base (.loop e s) σ (e.length + 2) σ
  | loopStep {e : Expression} {s : Statement} {σ σ₁ σ₂ : State} {v : ℤ} {k k' : ℕ}
      (he : e.eval A M base σ = some v) (hv : v ≠ 0) (de : e.depth ≤ 15) :
      BigStep A M base s σ k σ₁ → BigStep A M base (.loop e s) σ₁ k' σ₂ →
      BigStep A M base (.loop e s) σ (e.length + 1 + k + 1 + k') σ₂

def Represents (A base : ℕ) (σ : State) (c : Configuration) : Prop :=
  c.registers 15 = base ∧ (∀ a < base, c.memory a = σ.memory a) ∧
    ∀ j < A, ∀ i, c.memory (base + i * A + j) = σ.arrays j i

def Placed (P : List Instruction) (p : ℕ) (code : List Instruction) : Prop :=
  ∀ i < code.length, P[p + i]? = code[i]?

def program (A : ℕ) (s : Statement) : List Instruction :=
  [.const 0 0, .load 0 0, .const 1 1, .load 1 1, .op .mul 0 0 1, .const 1 2, .op .mul 0 0 1,
    .op .add 15 0 1] ++ s.compile A 8 ++ [.halt]

end B0180.Ram
