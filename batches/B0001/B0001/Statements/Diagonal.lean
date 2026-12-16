import B0001.Statements.PNP
import B0001.Statements.StackProg

namespace B0001.Statements.Diagonal

open Turing Computability B0001.Statements.PNP B0001.Statements.Stack

def InTime (T : ℕ → ℕ) (L : Lang) : Prop :=
  ∃ (f : Word → Bool)
    (M : TM2ComputableInTime (encodingList Bool).encode encodingBoolBool.encode f),
    (∀ n, M.time n ≤ T n) ∧ ∀ x, f x = true ↔ L x

def InEXP (L : Lang) : Prop :=
  ∃ k : ℕ, InTime (fun n => 2 ^ (k * (n + 1) ^ k)) L

def SelfAccepts (p : Word) : Prop :=
  HaltsWithin (ofWord p) (p.map bitCode) (2 ^ p.length) [bitCode true]

def diagLang : Lang := fun p => ¬ SelfAccepts p

def DiagLangInEXP : Prop :=
  InEXP diagLang

def DiagLangNotInP : Prop :=
  ¬ InP diagLang

/-- R0004 Time hierarchy on Mathlib multi-stack Turing machines: some language decidable in
  exponential time is not decidable in polynomial time -/
def ExpNotSubsetP : Prop :=
  ∃ L : Lang, InEXP L ∧ ¬ InP L

/-- R0005 Every polynomial-time decider errs on the exponential-time diagonal language at inputs
  of infinitely many lengths -/
def DiagErrsInfinitelyOften : Prop :=
  ∀ f : Word → Bool,
    Nonempty (TM2ComputableInPolyTime (encodingList Bool).encode encodingBoolBool.encode f) →
      ∀ N : ℕ, ∃ p : Word, N ≤ p.length ∧ ¬ (f p = true ↔ diagLang p)

end B0001.Statements.Diagonal
