module

public import B0013.WideRows
public import B0013.Address

@[expose] public section

namespace B0013.Wide
open Statements Finset

abbrev Cell (h m : Nat) := Fin (h+1) → Fin m
abbrev CellTuple (h m : Nat) := Fin h → Cell h m
abbrev TermIndex (h m : Nat) := Fin m × CellTuple h m
abbrev Digit (h : Nat) := Fin 1 ⊕ Fin h × Fin (h+1)
abbrev XVar (h m : Nat) := Digit h × Address.SelectorVar m
abbrev UVar (h m : Nat) := Fin h × Cell h m
abbrev VVar (h m : Nat) :=
  (Fin m ⊕ Fin 1) ⊕ Fin h × (Fin 1 ⊕ Fin (h+1) × (Fin 1 ⊕ Address.SelectorVar m))
abbrev Var (h m n : Nat) := (Fin n ⊕ XVar h m) ⊕ (UVar h m ⊕ VVar h m)
abbrev ThreeDNF (h m n : Nat) := TermIndex h m → Fin 3 → Fin n × Bool

variable {h m n : Nat}

def group (h : Nat) : Digit h := .inl 0
def slot (t : Fin h) (j : Fin (h+1)) : Digit h := .inr (t, j)
def disable (g : Fin m) : VVar h m := .inl (.inl g)
def extra (h m : Nat) : VVar h m := .inl (.inr 0)
def useTable (t : Fin h) : VVar h m := .inr (t, .inl 0)
def axis (t : Fin h) (j : Fin (h+1)) : VVar h m := .inr (t, .inr (j, .inl 0))
def digit (t : Fin h) (j : Fin (h+1)) (b : Address.SelectorVar m) : VVar h m :=
  .inr (t, .inr (j, .inr b))

def Selects (x : XVar h m → Bool) :=
  ∀ c, Address.select (fun b => x (c, b))

def Certifies (x : XVar h m → Bool) (u : UVar h m → Bool) (v : VVar h m → Bool) :=
  (v (extra h m) = false ∨ ∃ t, v (useTable t) = true) ∧
  ∀ t : Fin h,
    (v (useTable t) = false ∨ ∃ j, v (axis t j) = true) ∧
    (∀ j, (v (useTable t) = false ∨ v (digit t j (.inr 0)) = true) ∧
      Address.chain (fun b => v (digit t j b)) ∧
      ∀ i, v (axis t j) = false ∨ v (digit t j (.inl i)) = false ∨
        x (slot t j, .inl i) = false) ∧
    ∀ z : Cell h m, u (t, z) = true ∨ ∃ j, v (digit t j (.inl (z j))) = false

def Check (F : ThreeDNF h m n) (y : Fin n → Bool) (x : XVar h m → Bool)
    (u : UVar h m → Bool) (v : VVar h m → Bool) :=
  Selects x ∧ Certifies x u v ∧
  (∀ g, x (group h, .inl g) = false ∨ v (disable g) = false ∨ v (extra h m) = true) ∧
  ∀ z : TermIndex h m, ∀ l, y (F z l).1 = (F z l).2 ∨ v (disable z.1) = true ∨
    ∃ t, u (t, z.2 t) = false

def DNF (F : ThreeDNF h m n) (y : Fin n → Bool) :=
  ∃ z, ∀ l, y (F z l).1 = (F z l).2

def location (g : Fin m) (p : CellTuple h m) : XVar h m → Bool :=
  fun (c, b) => Address.point (Sum.elim (fun _ => g) (fun z => p z.1 z.2) c) b

theorem selects_location (g : Fin m) (p : CellTuple h m) : Selects (location g p) :=
  fun _ => Address.chosen _

def normal (g : Fin m) : VVar h m → Bool :=
  Sum.elim (Sum.elim (fun i => decide (i ≠ g)) fun _ => false) fun _ => false

def selectCell (t : Fin h) (j : Fin (h+1)) (z : Cell h m) : VVar h m → Bool :=
  Sum.elim (fun _ => true) fun (s, v) =>
    if s = t then Sum.elim (fun _ => true) (fun (i, b) =>
      Sum.elim (fun _ => decide (i = j)) (Address.point (z i)) b) v
    else false

end B0013.Wide
