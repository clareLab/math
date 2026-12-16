import B0001.Statements.PNP
import B0001.Statements.StackProg

namespace B0001.Statements.Halting

open Turing Computability B0001.Statements.PNP B0001.Statements.Stack

def MachineDecides (f : Word → Bool) : Prop :=
  Nonempty (TM2Computable (encodingList Bool).encode encodingBoolBool.encode f)

def MachineComputes (g : ℕ → ℕ) : Prop :=
  ∃ F : Word → Word,
    Nonempty (TM2Computable (encodingList Bool).encode (encodingList Bool).encode F) ∧
      ∀ n : ℕ, F (List.replicate n true) = List.replicate (g n) true

def Halts (p x : Word) : Prop :=
  ∃ (t : ℕ) (o : List ℕ), HaltsWithin (ofWord p) (x.map bitCode) t o

def RunsLonger (n m : ℕ) : Prop :=
  ∃ p : Word, p.length ≤ n ∧ Halts p [] ∧ ¬ ∃ o : List ℕ, HaltsWithin (ofWord p) [] m o

/-- R0006 No multi-stack Turing machine decides whether a stack program halts on its own code -/
def HaltingUndecidable : Prop :=
  ¬ ∃ f : Word → Bool, MachineDecides f ∧ ∀ p : Word, f p = true ↔ Halts p p

/-- R0007 Busy beaver dominance: for every computable function g and all large n, some stack
  program of at most n bits halts on empty input but not within g(n) steps -/
def BusyBeaverDominates : Prop :=
  ∀ g : ℕ → ℕ, MachineComputes g → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → RunsLonger n (g n)

end B0001.Statements.Halting
