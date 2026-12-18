module

public import B0016.Defs.Normal

@[expose] public section

namespace B0016

open B0016.Statements

def eqCl (u v w : ℕ) : CNF :=
  [[(u, true), (v, false), (w, true)], [(u, true), (v, false), (w, false)],
    [(u, false), (v, true), (w, true)], [(u, false), (v, true), (w, false)]]

def andCl (p a b y : ℕ) : CNF :=
  [[(p, false), (a, true), (y, true)], [(p, false), (a, true), (y, false)],
    [(p, false), (b, true), (y, true)], [(p, false), (b, true), (y, false)],
    [(p, true), (a, false), (b, false)]]

def xorCl (t a b : ℕ) : CNF :=
  [[(t, false), (a, true), (b, true)], [(t, false), (a, false), (b, false)],
    [(t, true), (a, true), (b, false)], [(t, true), (a, false), (b, true)]]

def coefVar (n j i : ℕ) : ℕ := n + j * n + i

def rhsVar (n k j : ℕ) : ℕ := n + k * n + j

def prodVar (n k j i : ℕ) : ℕ := n + k * n + k + j * (2 * n - 1) + i

def sumVar (n k j i : ℕ) : ℕ := if i = 0 then prodVar n k j 0 else prodVar n k j (n - 1 + i)

def checkCl (n k j : ℕ) : CNF :=
  (List.range n).flatMap (fun i => andCl (prodVar n k j i) (coefVar n j i) i (rhsVar n k j)) ++
    (List.range (n - 1)).flatMap (fun i =>
      xorCl (sumVar n k j (i + 1)) (sumVar n k j i) (prodVar n k j (i + 1))) ++
    eqCl (sumVar n k j (n - 1)) (rhsVar n k j) 0

def isoPinList (n k : ℕ) : List ℕ := (List.range (k * n + k)).map (n + ·)

def isoForm (n k : ℕ) (F : CNF) : ℕ × CNF × List ℕ :=
  (n + k * n + k + k * (2 * n - 1), F ++ (List.range k).flatMap (checkCl n k), isoPinList n k)

def isoPins {n k : ℕ} (c : Fin k → Fin n → Bool) (b : Fin k → Bool) : ℕ → Bool :=
  fun p => if p < k * n then (if h : p / n < k then ext (c ⟨p / n, h⟩) (p % n) else false)
    else ext b (p - k * n)

end B0016
