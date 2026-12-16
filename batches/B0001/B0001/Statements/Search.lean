import B0001.Statements.PNP

namespace B0001.Statements.PNP

open Turing Computability

def PolyTimeVerifier (V : Word × Word → Bool) : Prop :=
  Nonempty (TM2ComputableInPolyTime (encodingProd (encodingList Bool) (encodingList Bool)).encode
    encodingBoolBool.encode V)

def FindsWitness (V : Word × Word → Bool) (p : Polynomial ℕ) (F : Word → Word) : Prop :=
  ∀ x, (∃ w : Word, w.length ≤ p.eval x.length ∧ V (x, w) = true) →
    (F x).length ≤ p.eval x.length ∧ V (x, F x) = true

def FindsShortest (V : Word × Word → Bool) (p : Polynomial ℕ) (F : Word → Word) : Prop :=
  FindsWitness V p F ∧
    ∀ x w, w.length ≤ p.eval x.length → V (x, w) = true → (F x).length ≤ w.length

def ShortestWitnessSearch : Prop :=
  ∀ (V : Word × Word → Bool) (p : Polynomial ℕ), PolyTimeVerifier V →
    ∃ F : Word → Word, PolyTimeFun F ∧ FindsShortest V p F

def SearchToDecision : Prop :=
  PEqNP → ShortestWitnessSearch

def SearchGivesPEqNP : Prop :=
  ShortestWitnessSearch → PEqNP

def SearchIff : Prop :=
  ShortestWitnessSearch ↔ PEqNP

end B0001.Statements.PNP
