module

public import B0073.Statements.Main
public import B0073.BravermanHe.Table

@[expose] public section

namespace B0073.BravermanHe

def digit (v : List ℕ) (p : ℕ) : ℕ :=
  v.getD (p / 50) 0 / 9 ^ (p % 50) % 9

def inputDigit (i p : ℕ) : ℕ :=
  if i < 910 then digit (codeTable.getD i []) p
  else if sessionList.getD p 0 = i - 910 then 1 else 0

def combination (ins : List (ℕ × ℕ)) (p : ℕ) : ℕ :=
  ins.foldr (fun ic acc => add9 (mul9 ic.2 (inputDigit ic.1 p)) acc) 0

def targetDigit (q p : ℕ) : ℕ :=
  if q ∈ deleted then (if sessionList.getD p 0 = q then 1 else 0)
  else digit (codeTable.getD q []) p

def valueCheck (q : ℕ) : Bool :=
  (List.range 157).all fun p => targetDigit q p == combination (certificate.getD q []) p

end B0073.BravermanHe
