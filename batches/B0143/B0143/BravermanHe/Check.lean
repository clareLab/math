module

public import B0143.Statements.Main
public import B0073.BravermanHe.Check
public import B0143.BravermanHe.Table

@[expose] public section

namespace B0143.BravermanHe

open B0073 B0073.BravermanHe

def localEdge (v r : ℕ) : ℕ :=
  (localEdgeTable.getD v []).getD r 0

def lambdaEntry (v r r' : ℕ) : ℕ :=
  (lambdaTable.getD v []).getD (5 * r + r') 0

def witnessDigit (q p : ℕ) : ℕ :=
  digit (witnessTable.getD q []) p

def sum9 (l : List ℕ) (f : ℕ → ℕ) : ℕ :=
  l.foldr (fun r acc => add9 (f r) acc) 0

def relationCheck (v : ℕ) : Bool :=
  (List.range 5).all fun r => (List.range 166).all fun p =>
    witnessDigit (localEdge v (5 + r)) p ==
      sum9 (List.range 5) fun r' => mul9 (lambdaEntry v r r') (witnessDigit (localEdge v r') p)

def orthogonalityCheck (v : ℕ) : Bool :=
  (List.range 5).all fun r' => (List.range 5).all fun r'' =>
    add9 (if r' = r'' then 1 else 0)
      (sum9 (List.range 5) fun r => mul9 (lambdaEntry v r r') (lambdaEntry v r r'')) == 0

def unitCheck (p : ℕ) : Bool :=
  (List.range 166).all fun p' =>
    witnessDigit (sessionIncidences.getD p 0) p' == if p = p' then 1 else 0

def localEdgeCheck (v : ℕ) : Bool :=
  (localEdgeTable.getD v []).length == 10 && decide (localEdgeTable.getD v []).Nodup &&
    (localEdgeTable.getD v []).all fun q => decide (q < 910) &&
      ((incidenceTable.getD q (0, 0)).1 == v || (incidenceTable.getD q (0, 0)).2 == v)

def incidenceCheck (q : ℕ) : Bool :=
  (localEdgeTable.getD (incidenceTable.getD q (0, 0)).1 []).contains q &&
    (localEdgeTable.getD (incidenceTable.getD q (0, 0)).2 []).contains q

end B0143.BravermanHe
