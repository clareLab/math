module

public import B0053.Statements.Main
public import B0053.FlowVars.Defs
public import Mathlib.Data.List.FinRange

@[expose] public section

namespace B0053

variable {t N : ℕ}

inductive BaseVar (t N : ℕ) where
  | flag (i : Fin (t + 1)) (v : Fin N)
  | value (i : Fin t) (j : Fin N) (e : Fin (2 * N)) (c : ℕ)
  | select (τ : Table t N) (ρ : FlowVar t N → ℕ)
  | node (τ : Table t N) (tag : Option (FlowVar t N × ℕ)) (l : List (FlowVar t N → ℕ))

def neg {α : Type} (l : α × Bool) : α × Bool :=
  (l.1, !l.2)

inductive Constraint (α : Type) where
  | clause (c : List (α × Bool))
  | sum (p a b : α × Bool)
  | equal (p a : α × Bool)

def Constraint.clauses {α : Type} : Constraint α → List (List (α × Bool))
  | .clause c => [c]
  | .sum p a b => [[neg a, p], [neg b, p], [neg a, neg b], [neg p, a, b]]
  | .equal p a => [[neg a, p], [neg p, a]]

def valueLit : FlowVar t N → ℕ → BaseVar t N × Bool
  | .flag i v, c => (.flag i v, decide (c = 1))
  | .edge i j e, c => (.value i j e c, true)

def chain (τ : Table t N) (tag : Option (FlowVar t N × ℕ)) :
    BaseVar t N × Bool → List (FlowVar t N → ℕ) → List (Constraint (BaseVar t N))
  | p, [] => [.clause [neg p]]
  | p, [ρ] => [.equal p (.select τ ρ, true)]
  | p, [ρ, σ] => [.sum p (.select τ ρ, true) (.select τ σ, true)]
  | p, ρ :: l@(_ :: _ :: _) =>
    .sum p (.select τ ρ, true) (.node τ tag l, true) :: chain τ tag (.node τ tag l, true) l

noncomputable def rowList (G : CycleUnion N) (τ : Table t N) : List (FlowVar t N → ℕ) :=
  (rows G τ).toList

noncomputable def tableConstraints (G : CycleUnion N) (τ : Table t N) :
    List (Constraint (BaseVar t N)) :=
  .clause [(.node τ none (rowList G τ), true)] ::
    (chain τ none (.node τ none (rowList G τ), true) (rowList G τ) ++
      (tableScope G τ).toList.flatMap fun x =>
        (List.range (domainSize x)).flatMap fun c =>
          chain τ (some (x, c)) (valueLit x c) ((rowList G τ).filter fun ρ => ρ x = c))

def edgeConstraints (i : Fin t) (j : Fin N) (e : Fin (2 * N)) :
    List (Constraint (BaseVar t N)) :=
  .clause ((List.range (modulus i.val)).map fun c => (.value i j e c, true)) ::
    (List.range (modulus i.val)).flatMap fun c =>
      (List.range c).map fun c' =>
        .clause [(.value i j e c', false), (.value i j e c, false)]

def unitConstraints (t : ℕ) (G : CycleUnion N) : List (Constraint (BaseVar t N)) :=
  (List.finRange N).map (fun v => .clause [(.flag 0 v, true)]) ++
    [.clause [(.flag (Fin.last t) (root G), false)]]

noncomputable def baseConstraints (t : ℕ) (G : CycleUnion N) : List (Constraint (BaseVar t N)) :=
  unitConstraints t G ++
    ((List.finRange t).flatMap fun i =>
      (List.finRange N).flatMap fun j =>
        (List.finRange (2 * N)).flatMap fun e => edgeConstraints i j e) ++
    ((List.finRange t).flatMap fun i =>
      (List.finRange N).flatMap fun j =>
        (List.finRange N).flatMap fun v => tableConstraints G (i, j, v))

noncomputable def baseClauses (t : ℕ) (G : CycleUnion N) : List (List (BaseVar t N × Bool)) :=
  (baseConstraints t G).flatMap Constraint.clauses

noncomputable def baseValue (G : CycleUnion N) (a : FlowAssignment t N) : BaseVar t N → Bool := by
  classical
  exact fun
    | .flag i v => flagValue a i v
    | .value i j e c => decide (code (.edge i j e) (a (.edge i j e)) = c)
    | .select τ ρ => decide (rowCode G τ a = ρ)
    | .node τ _ l => decide (rowCode G τ a ∈ l)

def baseDep (G : CycleUnion N) : BaseVar t N → Finset (FlowVar t N)
  | .flag i v => {.flag i v}
  | .value i j e _ => {.edge i j e}
  | .select τ _ => tableScope G τ
  | .node τ _ _ => tableScope G τ

end B0053
