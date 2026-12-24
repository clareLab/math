module

public import Mathlib.Computability.TuringMachine.Computable
public import B0001.Statements.CNF

@[expose] public section

namespace B0001.Statements.PNP

open Turing Computability B0001.Statements.Logic

abbrev Word : Type := List Bool

abbrev Lang : Type := Word → Prop

def PolyTimeFun (f : Word → Word) : Prop :=
  Nonempty (TM2ComputableInPolyTime (encodingList Bool).encode (encodingList Bool).encode f)

def InP (L : Lang) : Prop :=
  ∃ f : Word → Bool,
    Nonempty (TM2ComputableInPolyTime (encodingList Bool).encode encodingBoolBool.encode f) ∧
      ∀ x, f x = true ↔ L x

def InNP (L : Lang) : Prop :=
  ∃ (V : Word × Word → Bool) (p : Polynomial ℕ),
    Nonempty (TM2ComputableInPolyTime (encodingProd (encodingList Bool) (encodingList Bool)).encode
      encodingBoolBool.encode V) ∧
      ∀ x, L x ↔ ∃ w : Word, w.length ≤ p.eval x.length ∧ V (x, w) = true

def KarpReduces (L₁ L₂ : Lang) : Prop :=
  ∃ f : Word → Word, PolyTimeFun f ∧ ∀ x, L₁ x ↔ L₂ (f x)

def NPHard (L : Lang) : Prop :=
  ∀ L', InNP L' → KarpReduces L' L

def NPComplete (L : Lang) : Prop :=
  InNP L ∧ NPHard L

def PEqNP : Prop :=
  ∀ L, InNP L → InP L

def encLit (l : Lit) : Word :=
  (List.replicate l.1 [true, true]).flatten ++ (if l.2 then [true, false] else [false, true])

def encClause (c : Clause) : Word :=
  c.flatMap encLit ++ [false, false]

def encCNF (φ : CNF) : Word :=
  φ.flatMap encClause

def SATLang : Lang :=
  fun x => ∃ φ : CNF, encCNF φ = x ∧ Sat φ

def PolyTimeComp : Prop :=
  ∀ f g : Word → Word, PolyTimeFun f → PolyTimeFun g → PolyTimeFun (g ∘ f)

def KarpTrans : Prop :=
  ∀ L₁ L₂ L₃ : Lang, KarpReduces L₁ L₂ → KarpReduces L₂ L₃ → KarpReduces L₁ L₃

def PClosedKarp : Prop :=
  ∀ L₁ L₂ : Lang, KarpReduces L₁ L₂ → InP L₂ → InP L₁

def PSubsetNP : Prop :=
  ∀ L, InP L → InNP L

def SatInNP : Prop :=
  InNP SATLang

def SatNPHard : Prop :=
  NPHard SATLang

def CookLevin : Prop :=
  NPComplete SATLang

def SatPIffPEqNP : Prop :=
  InP SATLang ↔ PEqNP

end B0001.Statements.PNP
