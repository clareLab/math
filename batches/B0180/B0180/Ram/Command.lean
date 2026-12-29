module

public import B0180.Ram.Value

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

open B0180.Statements.WordRam

inductive Term
  | lit (v : ℤ)
  | var (k : ℕ)
  | get (j : ℕ) (e : Term)
  | input (e : Term)
  | bin (o : Operation) (a b : Term)

inductive Command
  | skip
  | assign (k : ℕ) (e : Term)
  | put (j : ℕ) (i e : Term)
  | output (i e : Term)
  | seq (a b : Command)
  | cond (e : Term) (a b : Command)
  | loop (k : ℕ) (e : Term) (b : Command)

def wrap (Q : ℕ) (v : ℤ) : ℤ := (v + Q) % (2 * Q + 1) - Q

def divisor (y : ℤ) : ℤ := y + if y = 0 then 1 else 0

def operate (Q : ℕ) : Operation → ℤ → ℤ → ℤ
  | .add, x, y => wrap Q (x + y)
  | .sub, x, y => wrap Q (x - y)
  | .mul, x, y => wrap Q (x * y)
  | .div, x, y => x / divisor y
  | .mod, x, y => x % divisor y
  | .lt, x, y => if x < y then 1 else 0
  | .eq, x, y => if x = y then 1 else 0

def State.sys (σ : State) (g : ℕ → ℤ) : State :=
  { σ with arrays := Function.update σ.arrays 0 g }

def systemCell (i : ℕ) : Expression := .cell 0 (.const i)

def wrapExpression (x : Expression) : Expression :=
  .op .sub (.op .mod (.op .add x (systemCell 0)) (systemCell 1)) (systemCell 0)

def divisorExpression (y : Expression) : Expression := .op .add y (.op .eq y (.const 0))

def operateExpression : Operation → Expression → Expression → Expression
  | .add, x, y => wrapExpression (.op .add x y)
  | .sub, x, y => wrapExpression (.op .sub x y)
  | .mul, x, y => wrapExpression (.op .mul x y)
  | .div, x, y => .op .div x (divisorExpression y)
  | .mod, x, y => .op .mod x (divisorExpression y)
  | .lt, x, y => .op .lt x y
  | .eq, x, y => .op .eq x y

namespace Term

def val (Q base : ℕ) (σ : State) : Term → ℤ
  | lit v => v
  | var k => σ.arrays 1 k
  | get j e => σ.arrays (j + 2) (e.val Q base σ % Q).toNat
  | input e => σ.memory (e.val Q base σ % base).toNat
  | bin o a b => operate Q o (a.val Q base σ) (b.val Q base σ)

def toExpression : Term → Expression
  | lit v => .const v
  | var k => .cell 1 (.const k)
  | get j e => .cell (j + 2) (.op .mod e.toExpression (systemCell 0))
  | input e => .memory (.op .mod e.toExpression (systemCell 2))
  | bin o a b => operateExpression o a.toExpression b.toExpression

def wf (A : ℕ) : Term → Bool
  | lit v => v.natAbs ≤ 1024
  | var k => k ≤ 1024
  | get j e => j + 2 < A && e.wf A
  | input e => e.wf A
  | bin _ a b => a.wf A && b.wf A

end Term

def loopRun (f : State → State) (k : ℕ) : ℕ → ℕ → State → State
  | 0, _, σ => σ
  | m + 1, i, σ => loopRun f k m (i + 1) (f (σ.write 1 k i))

def loopCost (f : State → State) (c : State → ℕ) (k : ℕ) : ℕ → ℕ → State → ℕ
  | 0, _, _ => 0
  | m + 1, i, σ => 47 + c (σ.write 1 k i) + loopCost f c k m (i + 1) (f (σ.write 1 k i))

namespace Command

def exec (Q base : ℕ) : Command → State → State
  | skip, σ => σ
  | assign k e, σ => σ.write 1 k (e.val Q base σ)
  | put j i e, σ => σ.write (j + 2) (i.val Q base σ % Q).toNat (e.val Q base σ)
  | output i e, σ => σ.writeMemory (i.val Q base σ % base).toNat (e.val Q base σ)
  | seq a b, σ => b.exec Q base (a.exec Q base σ)
  | cond e a b, σ => if e.val Q base σ ≠ 0 then a.exec Q base σ else b.exec Q base σ
  | loop k e b, σ => loopRun (b.exec Q base) k (e.val Q base σ).toNat 0 σ

def cost (Q base : ℕ) : Command → State → ℕ
  | skip, _ => 0
  | assign _ e, _ => e.toExpression.length + 7
  | put _ i e, _ => i.toExpression.length + e.toExpression.length + 14
  | output i e, _ => i.toExpression.length + e.toExpression.length + 9
  | seq a b, σ => a.cost Q base σ + b.cost Q base (a.exec Q base σ)
  | cond e a b, σ => if e.val Q base σ ≠ 0 then e.toExpression.length + 1 + a.cost Q base σ
      else e.toExpression.length + 2 + b.cost Q base σ
  | loop k e b, σ => e.toExpression.length + 32 +
      loopCost (b.exec Q base) (b.cost Q base) k (e.val Q base σ).toNat 0 σ

def toStatement : Command → ℕ → Statement
  | skip, _ => .skip
  | assign k e, _ => .write 1 (.const (k : ℤ)) e.toExpression
  | put j i e, _ => .write (j + 2) (.op .mod i.toExpression (systemCell 0)) e.toExpression
  | output i e, _ => .writeMemory (.op .mod i.toExpression (systemCell 2)) e.toExpression
  | seq a b, δ => .seq (a.toStatement δ) (b.toStatement δ)
  | cond e a b, δ => .ite e.toExpression (a.toStatement δ) (b.toStatement δ)
  | loop k e b, δ =>
    .seq (.write 0 (.const ((3 + 2 * δ : ℕ) : ℤ)) e.toExpression)
      (.seq (.write 0 (.const ((4 + 2 * δ : ℕ) : ℤ)) (.const 0))
        (.loop (.op .lt (systemCell (4 + 2 * δ)) (systemCell (3 + 2 * δ)))
          (.seq (.write 1 (.const (k : ℤ)) (systemCell (4 + 2 * δ)))
            (.seq (b.toStatement (δ + 1))
              (.write 0 (.const ((4 + 2 * δ : ℕ) : ℤ))
                (.op .add (systemCell (4 + 2 * δ)) (.const 1)))))))

def wf (A : ℕ) : Command → ℕ → Bool
  | skip, _ => true
  | assign k e, _ => k ≤ 1024 && e.wf A && e.toExpression.depth ≤ 14
  | put j i e, _ => j + 2 < A && i.wf A && e.wf A && i.toExpression.depth ≤ 14 &&
      e.toExpression.depth ≤ 14
  | output i e, _ => i.wf A && e.wf A && i.toExpression.depth ≤ 14 && e.toExpression.depth ≤ 14
  | seq a b, δ => a.wf A δ && b.wf A δ
  | cond e a b, δ => e.wf A && e.toExpression.depth ≤ 14 && a.wf A δ && b.wf A δ
  | loop k e b, δ => k ≤ 1024 && 4 + 2 * δ ≤ 1024 && e.wf A && e.toExpression.depth ≤ 14 &&
      b.wf A (δ + 1)

end Command

structure Bounded (A Q base : ℕ) (σ : State) : Prop where
  arrays : ∀ j, 1 ≤ j → j < A → ∀ i, |σ.arrays j i| ≤ Q
  memory : ∀ i < base, |σ.memory i| ≤ Q
  q : σ.arrays 0 0 = Q
  w : σ.arrays 0 1 = 2 * Q + 1
  b : σ.arrays 0 2 = base

structure Params (A M Q base : ℕ) : Prop where
  q : 1024 ≤ Q
  m : (Q + 2) ^ 2 ≤ M
  b : 1 ≤ base
  bq : base ≤ Q
  a : 3 ≤ A

end B0180.Ram
