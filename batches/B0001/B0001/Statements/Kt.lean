import B0001.Statements.Levin

namespace B0001.Statements.Levin

open B0001.Statements.Logic B0001.Statements.PNP

def KtLe (x w : Word) (k : ℕ) : Prop :=
  ∃ (p : Word) (s : ℕ) (o : List ℕ), p.length + s ≤ k ∧
    Stack.HaltsWithin (Stack.ofWord p) (x.map Stack.bitCode) (2 ^ s) o ∧ Stack.decodeBits o = w

def LogKtWitnesses : Prop :=
  ∃ c : ℕ, ∀ x : Word, SATLang x →
    ∃ w : Word, satVerify (x, w) = true ∧ KtLe x w (c * (Nat.log 2 x.length + 1))

/-- R0003 Every satisfiable formula has a satisfying assignment of logarithmic time-bounded
  Kolmogorov complexity (Levin's Kt) given the formula if and only if P = NP -/
def CompressionIff : Prop :=
  LogKtWitnesses ↔ PEqNP

end B0001.Statements.Levin
