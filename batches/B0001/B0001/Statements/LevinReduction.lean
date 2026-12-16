import B0001.Statements.PNP
import B0001.Statements.Search
import B0001.Statements.StackProg
import B0001.Statements.Levin
import B0001.Statements.Kt

namespace B0001.Statements.LevinReduction

open B0001.Statements.PNP B0001.Statements.Stack

def pairCode (x y : Word) : List ℕ := x.map bitCode ++ y.map fun b => 2 + bitCode b

structure SearchProblem where
  V : Word × Word → Bool
  p : Polynomial ℕ

def Witness (A : SearchProblem) (x w : Word) : Prop :=
  w.length ≤ A.p.eval x.length ∧ A.V (x, w) = true

def Yes (A : SearchProblem) (x : Word) : Prop :=
  ∃ w : Word, Witness A x w

def Runs1 (c : Word) (q : Polynomial ℕ) (f : Word → Word) : Prop :=
  ∀ x, HaltsWithin (ofWord c) (x.map bitCode) (q.eval x.length) ((f x).map bitCode)

def Runs2 (c : Word) (q : Polynomial ℕ) (g : Word × Word → Word) : Prop :=
  ∀ x y, HaltsWithin (ofWord c) (pairCode x y) (q.eval (x.length + y.length))
    ((g (x, y)).map bitCode)

def PolySolvable (A : SearchProblem) : Prop :=
  ∃ (c : Word) (q : Polynomial ℕ) (F : Word → Word), Runs1 c q F ∧ ∀ x, Yes A x → Witness A x (F x)

def LevinRedWithin (A B : SearchProblem) (k : ℕ) : Prop :=
  ∃ (cf cg : Word) (q : Polynomial ℕ) (f : Word → Word) (g : Word × Word → Word),
    cf.length + cg.length ≤ k ∧ Runs1 cf q f ∧ Runs2 cg q g ∧
      (∀ x, Yes A x → Yes B (f x)) ∧ ∀ x w, Witness B (f x) w → Witness A x (g (x, w))

def HasLevinRed (A B : SearchProblem) : Prop :=
  ∃ k, LevinRedWithin A B k

noncomputable def satProblem : SearchProblem :=
  ⟨B0001.Statements.Levin.satVerify, Polynomial.X⟩

def tagWord (n : ℕ) (y : Word) : Word :=
  List.replicate n true ++ false :: y

def LevinRedId : Prop :=
  ∃ c : ℕ, ∀ A : SearchProblem, LevinRedWithin A A c

def LevinRedComp : Prop :=
  ∃ c : ℕ, ∀ (A B C : SearchProblem) (k₁ k₂ : ℕ), LevinRedWithin A B k₁ → LevinRedWithin B C k₂ →
    LevinRedWithin A C (c * (k₁ + k₂ + 1) ^ 2)

def LevinRedTransport : Prop :=
  ∀ A B : SearchProblem, HasLevinRed A B → PolySolvable B → PolySolvable A

def SatSolvableIff : Prop :=
  PolySolvable satProblem ↔ PEqNP

def KtTriangle : Prop :=
  ∃ c : ℕ, ∀ (x y z : Word) (k₁ k₂ : ℕ), B0001.Statements.Levin.KtLe x y k₁ →
    B0001.Statements.Levin.KtLe y z k₂ → B0001.Statements.Levin.KtLe x z (c * (k₁ + k₂ + 1) ^ 2)

end B0001.Statements.LevinReduction
