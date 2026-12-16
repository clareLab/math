import B0002.Statements.Resolution

namespace B0002.Statements

inductive DagDeriv (φ : CNF) : List Clause → Prop
  | nil : DagDeriv φ []
  | ax {acc : List Clause} {c : Clause} :
      DagDeriv φ acc → c ∈ φ → DagDeriv φ (acc ++ [c])
  | res {acc : List Clause} {c₁ c₂ : Clause} {x : Var} :
      DagDeriv φ acc → c₁ ∈ acc → c₂ ∈ acc → (x, true) ∈ c₁ → (x, false) ∈ c₂ →
      DagDeriv φ (acc ++ [resolve c₁ c₂ x])

def pvar (n i j : ℕ) : Var := i * n + j

def pigeonClause (n i : ℕ) : Clause := (List.range n).map (fun j => (pvar n i j, true))

def holeClause (n i i' j : ℕ) : Clause := [(pvar n i j, false), (pvar n i' j, false)]

def php (n : ℕ) : CNF :=
  (List.range (n + 1)).map (pigeonClause n) ++
    (List.range (n + 1)).flatMap (fun i =>
      (List.range (n + 1)).flatMap (fun i' =>
        if i < i' then (List.range n).map (holeClause n i i') else []))

def freshList (φ : CNF) : List (Var × Lit × Lit) → Prop
  | [] => True
  | d :: ds => Fresh d.1 (extendAll φ ds) ∧ d.2.1.1 ≠ d.1 ∧ d.2.2.1 ≠ d.1 ∧ freshList φ ds

def clauseVars (c : Clause) : List Var := c.map Prod.fst

def cnfVars (φ : CNF) : List Var := φ.flatMap clauseVars

def chainFresh (φ : CNF) : List (Var × Lit × Lit) → Prop
  | [] => True
  | d :: ds =>
      d.1 ∉ cnfVars φ ∧ (∀ e ∈ ds, d.1 ≠ e.1 ∧ d.1 ≠ e.2.1.1 ∧ d.1 ≠ e.2.2.1) ∧
        d.2.1.1 ≠ d.1 ∧ d.2.2.1 ≠ d.1 ∧ chainFresh φ ds

def DagSound : Prop :=
  ∀ (φ : CNF) (acc : List Clause), DagDeriv φ acc → [] ∈ acc → ¬ Sat φ

def PhpUnsat : Prop :=
  ∀ n : ℕ, ¬ Sat (php n)

def ExtendAllEquisat : Prop :=
  ∀ (φ : CNF) (ds : List (Var × Lit × Lit)), freshList φ ds → (Sat (extendAll φ ds) ↔ Sat φ)

def ExtendAllRefutes : Prop :=
  ∀ (φ : CNF) (ds : List (Var × Lit × Lit)) (acc : List Clause),
    freshList φ ds → DagDeriv (extendAll φ ds) acc → [] ∈ acc → ¬ Sat φ

/-- R0008 Cook's theorem: for every n the pigeonhole formula PHP(n+1, n) has an
  extended-resolution refutation with at most 2(n+1)^3 extension variables and 7(n+1)^4
  resolution lines -/
def CookPHP : Prop :=
  ∀ n : ℕ, ∃ (ds : List (Var × Lit × Lit)) (acc : List Clause),
    chainFresh (php n) ds ∧ DagDeriv (extendAll (php n) ds) acc ∧ [] ∈ acc ∧
      acc.length ≤ 7 * (n + 1) ^ 4 ∧ ds.length ≤ 2 * (n + 1) ^ 3

end B0002.Statements
