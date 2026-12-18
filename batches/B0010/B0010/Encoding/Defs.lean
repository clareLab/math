module

public import B0010.Statements.Basic
public import B0010.Native.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.List.FinRange

@[expose] public section

namespace B0010

open B0010.Statements

variable {t N : ℕ}

inductive Core (t N : ℕ) where
  | flag (i : Fin (t + 1)) (v : Fin N)
  | value (i : Fin t) (j : Fin N) (e : Fin (2 * N)) (c : ℕ)
  | select (τ : Table t N) (ρ : NativeVar t N → ℕ)
  | node (τ : Table t N) (tree : Option (NativeVar t N × ℕ)) (l : List (NativeVar t N → ℕ))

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

def valueLit : NativeVar t N → ℕ → Core t N × Bool
  | .flag i v, c => (.flag i v, decide (c = 1))
  | .edge i j e, c => (.value i j e c, true)

def chain (τ : Table t N) (tree : Option (NativeVar t N × ℕ)) :
    Core t N × Bool → List (NativeVar t N → ℕ) → List (Constraint (Core t N))
  | p, [] => [.clause [neg p]]
  | p, [ρ] => [.equal p (.select τ ρ, true)]
  | p, [ρ, σ] => [.sum p (.select τ ρ, true) (.select τ σ, true)]
  | p, ρ :: l@(_ :: _ :: _) =>
    .sum p (.select τ ρ, true) (.node τ tree l, true) :: chain τ tree (.node τ tree l, true) l

noncomputable def rowList (G : TwoCycle N) (τ : Table t N) : List (NativeVar t N → ℕ) :=
  (rows G τ).toList

noncomputable def tableConstraints (G : TwoCycle N) (τ : Table t N) :
    List (Constraint (Core t N)) :=
  .clause [(.node τ none (rowList G τ), true)] ::
    (chain τ none (.node τ none (rowList G τ), true) (rowList G τ) ++
      (tableScope G τ).toList.flatMap fun x =>
        (List.range (domainSize x)).flatMap fun c =>
          chain τ (some (x, c)) (valueLit x c) ((rowList G τ).filter fun ρ => ρ x = c))

def edgeConstraints (i : Fin t) (j : Fin N) (e : Fin (2 * N)) :
    List (Constraint (Core t N)) :=
  .clause ((List.range (modulus i.val)).map fun c => (.value i j e c, true)) ::
    (List.range (modulus i.val)).flatMap fun c =>
      (List.range c).map fun c' =>
        .clause [(.value i j e c', false), (.value i j e c, false)]

def unitConstraints (t : ℕ) (G : TwoCycle N) : List (Constraint (Core t N)) :=
  (List.finRange N).map (fun v => .clause [(.flag 0 v, true)]) ++
    [.clause [(.flag (Fin.last t) (root G), false)]]

noncomputable def coreConstraints (t : ℕ) (G : TwoCycle N) : List (Constraint (Core t N)) :=
  unitConstraints t G ++
    ((List.finRange t).flatMap fun i =>
      (List.finRange N).flatMap fun j =>
        (List.finRange (2 * N)).flatMap fun e => edgeConstraints i j e) ++
    ((List.finRange t).flatMap fun i =>
      (List.finRange N).flatMap fun j =>
        (List.finRange N).flatMap fun v => tableConstraints G (i, j, v))

noncomputable def coreClauses (t : ℕ) (G : TwoCycle N) : List (List (Core t N × Bool)) :=
  (coreConstraints t G).flatMap Constraint.clauses

abbrev Padded (t N : ℕ) := Core t N ⊕ ℕ × Bool

def embed (l : Core t N × Bool) : Padded t N × Bool :=
  (.inl l.1, l.2)

def padClause (k : ℕ) : List (Core t N × Bool) → List (Fin 3 → Padded t N × Bool)
  | [l] =>
    [true, false].flatMap fun s =>
      [true, false].map fun s' => ![embed l, (.inr (k, false), s), (.inr (k, true), s')]
  | [l, l'] => [true, false].map fun s => ![embed l, embed l', (.inr (k, false), s)]
  | [l, l', l''] => [![embed l, embed l', embed l'']]
  | _ => []

noncomputable def paddedClauses (t : ℕ) (G : TwoCycle N) : List (Fin 3 → Padded t N × Bool) :=
  (coreClauses t G).zipIdx.flatMap fun q => padClause q.2 q.1

noncomputable def clauseCount (t : ℕ) (G : TwoCycle N) : ℕ :=
  (paddedClauses t G).length

noncomputable def numVars (t : ℕ) (G : TwoCycle N) : ℕ :=
  clauseCount t G * 3

noncomputable def occurrence (t : ℕ) (G : TwoCycle N) :
    Fin (numVars t G) ≃ Fin (clauseCount t G) × Fin 3 :=
  (finProdFinEquiv (m := clauseCount t G) (n := 3)).symm

noncomputable def slot (t : ℕ) (G : TwoCycle N) (c : Fin (clauseCount t G)) (q : Fin 3) :
    Fin (numVars t G) :=
  (occurrence t G).symm (c, q)

noncomputable def literalAt (t : ℕ) (G : TwoCycle N) (c : Fin (clauseCount t G)) (q : Fin 3) :
    Padded t N × Bool :=
  (paddedClauses t G).get c q

noncomputable def role (t : ℕ) (G : TwoCycle N) (x : Fin (numVars t G)) : Padded t N :=
  (literalAt t G (occurrence t G x).1 (occurrence t G x).2).1

noncomputable def nextSlot (t : ℕ) (G : TwoCycle N) (x : Fin (numVars t G)) :
    Option (Fin (numVars t G)) := by
  classical
  exact (List.finRange (numVars t G)).find? fun y => decide (x < y ∧ role t G y = role t G x)

noncomputable def firstSlot (t : ℕ) (G : TwoCycle N) (p : Padded t N) :
    Option (Fin (numVars t G)) := by
  classical
  exact (List.finRange (numVars t G)).find? fun y => decide (role t G y = p)

noncomputable def mainClauses (t : ℕ) (G : TwoCycle N) : CNF (numVars t G) :=
  (List.finRange (clauseCount t G)).map fun c =>
    (List.finRange 3).map fun q => (slot t G c q, (literalAt t G c q).2)

noncomputable def linkClauses (t : ℕ) (G : TwoCycle N) : CNF (numVars t G) :=
  (List.finRange (numVars t G)).flatMap fun x =>
    match nextSlot t G x with
    | some y => [[(x, false), (y, true)], [(y, false), (x, true)]]
    | none => []

noncomputable def formula (t : ℕ) (G : TwoCycle N) : CNF (numVars t G) :=
  mainClauses t G ++ linkClauses t G

noncomputable def coreValue (G : TwoCycle N) (a : NativeAssignment t N) : Core t N → Bool := by
  classical
  exact fun
    | .flag i v => flagValue a i v
    | .value i j e c => decide (code (.edge i j e) (a (.edge i j e)) = c)
    | .select τ ρ => decide (rowCode G τ a = ρ)
    | .node τ _ l => decide (rowCode G τ a ∈ l)

noncomputable def paddedValue (G : TwoCycle N) (a : NativeAssignment t N) :
    Padded t N → Bool
  | .inl x => coreValue G a x
  | .inr _ => false

noncomputable def lift (G : TwoCycle N) (a : NativeAssignment t N) :
    Fin (numVars t G) → Bool :=
  fun x => paddedValue G a (role t G x)

def coreDep (G : TwoCycle N) : Core t N → Finset (NativeVar t N)
  | .flag i v => {.flag i v}
  | .value i j e _ => {.edge i j e}
  | .select τ _ => tableScope G τ
  | .node τ _ _ => tableScope G τ

def paddedDep (G : TwoCycle N) : Padded t N → Finset (NativeVar t N)
  | .inl x => coreDep G x
  | .inr _ => ∅

noncomputable def dep (G : TwoCycle N) (x : Fin (numVars t G)) : Finset (NativeVar t N) :=
  paddedDep G (role t G x)

end B0010
