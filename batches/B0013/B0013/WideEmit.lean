module

public import B0013.WideTruth

@[expose] public section

namespace B0013.Wide
open Statements Finset

variable {h m n : Nat} {A : Type}

def outside (i : Fin n) : Var h m n := .inl (.inl i)
def ask (x : XVar h m) : Var h m n := .inl (.inr x)
def cell (z : UVar h m) : Var h m n := .inr (.inl z)
def answer (v : VVar h m) : Var h m n := .inr (.inr v)

def chainRows (c : Address.SelectorVar m → A) : Rows A :=
  [[(c (.inr (Fin.last m)), false)]] ++
  each (Fin m) fun i =>
    [[(c (.inr i.castSucc), false), (c (.inl i), true), (c (.inr i.succ), true)]]

def startRows (h m n : Nat) : Rows (Var h m n) :=
  each (Digit h) fun c =>
    [[(ask (c, .inr 0), true)]] ++ chainRows fun i => ask (c, i)

def witnessRows (t : Fin h) (j : Fin (h+1)) : Rows (Var h m n) :=
  [[(answer (useTable t), false), (answer (digit t j (.inr 0)), true)]] ++
  (chainRows (fun i => answer (digit t j i)) ++
   each (Fin m) fun i =>
    [[(answer (axis t j), false), (answer (digit t j (.inl i)), false),
      (ask (slot t j, .inl i), false)]])

def tableRows (t : Fin h) : Rows (Var h m n) :=
  [[(answer (useTable t), false)] ++ anyOf (Fin (h+1)) (fun j => (answer (axis t j), true))] ++
  (each (Fin (h+1)) (witnessRows t) ++
   each (Cell h m) fun z =>
    [[(cell (t, z), true)] ++
      anyOf (Fin (h+1)) (fun j => (answer (digit t j (.inl (z j))), false))])

def guardRows (h m n : Nat) : Rows (Var h m n) :=
  [[(answer (extra h m), false)] ++ anyOf (Fin h) (fun t => (answer (useTable t), true))] ++
  each (Fin h) tableRows

def groupRows (h m n : Nat) : Rows (Var h m n) :=
  each (Fin m) fun g =>
    [[(ask (group h, .inl g), false), (answer (disable g), false), (answer (extra h m), true)]]

def dataRows (F : ThreeDNF h m n) : Rows (Var h m n) :=
  each (TermIndex h m) fun z => each (Fin 3) fun l =>
    [[(outside (F z l).1, (F z l).2), (answer (disable z.1), true)] ++
      anyOf (Fin h) (fun t => (cell (t, z.2 t), false))]

def emit (F : ThreeDNF h m n) :=
  startRows h m n ++ (guardRows h m n ++ (groupRows h m n ++ dataRows F))

theorem sat_chain (v : A → Bool) (c : Address.SelectorVar m → A) :
    Sat v (chainRows c) ↔ Address.chain (v ∘ c) := by
  simp only [chainRows, sat_both, sat_single, sat_each, Address.chain]
  simp

theorem sat_witness (v : Var h m n → Bool) (t : Fin h) (j : Fin (h+1)) :
    Sat v (witnessRows t j) ↔
      (v (answer (useTable t)) = false ∨ v (answer (digit t j (.inr 0))) = true) ∧
      Address.chain (fun b => v (answer (digit t j b))) ∧
      ∀ i, v (answer (axis t j)) = false ∨ v (answer (digit t j (.inl i))) = false ∨
        v (ask (slot t j, .inl i)) = false := by
  simp only [witnessRows, sat_both, sat_chain, sat_single, sat_each]
  simp [Function.comp_def]

theorem sat_emit (v : Var h m n → Bool) (F : ThreeDNF h m n) :
    Sat v (emit F) ↔ Check F (v ∘ outside) (v ∘ ask) (v ∘ cell) (v ∘ answer) := by
  simp only [emit, sat_both, startRows, guardRows, tableRows, groupRows, dataRows,
    sat_each, sat_witness, sat_chain, sat_single, Selects, Address.select, Check, Certifies]
  simp [anyOf, Function.comp_def]

end B0013.Wide
