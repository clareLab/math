module

public import B0016.Defs.Formula

@[expose] public section

namespace B0016

open B0016.Statements

def varCount (G : CNF) : ℕ := (G.flatMap fun c => c.map fun l => l.1 + 1).foldl max 0

def tauto (c : Clause) : Bool := c.any fun l => c.contains (l.1, !l.2)

def spares (c : Clause) : List ℕ := ([0, 1, 2, 3].filter fun v => !(c.any fun l => l.1 = v))

def fill (c : Clause) : CNF :=
  match c with
  | [] => [[(0, true), (1, true), (2, true)], [(0, true), (1, true), (2, false)],
      [(0, true), (1, false), (2, true)], [(0, true), (1, false), (2, false)],
      [(0, false), (1, true), (2, true)], [(0, false), (1, true), (2, false)],
      [(0, false), (1, false), (2, true)], [(0, false), (1, false), (2, false)]]
  | [l] =>
    let a := (spares c).getD 0 0
    let b := (spares c).getD 1 0
    [[l, (a, true), (b, true)], [l, (a, true), (b, false)], [l, (a, false), (b, true)],
      [l, (a, false), (b, false)]]
  | [l₁, l₂] =>
    let a := (spares c).getD 0 0
    [[l₁, l₂, (a, true)], [l₁, l₂, (a, false)]]
  | _ => [c]

def splitWide (o : ℕ) (c : Clause) : CNF :=
  if c.length ≤ 3 then fill c
  else
    [c.getD 0 (0, true), c.getD 1 (0, true), (o, true)] ::
      ((List.range (c.length - 4)).map fun r =>
        [(o + r, false), c.getD (r + 2) (0, true), (o + r + 1, true)]) ++
      [[(o + c.length - 4, false), c.getD (c.length - 2) (0, true),
        c.getD (c.length - 1) (0, true)]]

def auxCount (c : Clause) : ℕ := c.length - 3

def norm3 (G : CNF) : ℕ × CNF :=
  let n := max (varCount G) 3
  let cs := (G.map List.dedup).filter fun c => !tauto c
  let r := cs.foldl (fun acc c => (acc.1 + auxCount c, acc.2 ++ splitWide acc.1 c)) (n, [])
  r

end B0016
