module

public import B0012.AddressWidth3
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod

@[expose] public section

namespace B0012.Address
open Statements Finset

abbrev Addr (m : ℕ) := Fin m × Fin m × Fin m
abbrev Cell (m : ℕ) := Fin m × Fin m
abbrev SelectorVar (m : ℕ) := Fin m ⊕ Fin (m+1)
abbrev XVar (m : ℕ) := Fin 3 × SelectorVar m
abbrev VVar (m : ℕ) := (Fin m ⊕ (Bool × SelectorVar m)) ⊕ Bool
abbrev Var (m : ℕ) := (Addr m ⊕ XVar m) ⊕ (Cell m ⊕ VVar m)

variable {m : ℕ}

def chain (z : SelectorVar m → Bool) :=
  z (.inr (Fin.last m)) = false ∧
  ∀ i : Fin m, z (.inr i.castSucc) = false ∨ z (.inl i) = true ∨ z (.inr i.succ) = true

def select (z : SelectorVar m → Bool) := z (.inr 0) = true ∧ chain z

def selectsAll (x : XVar m → Bool) := ∀ j, select (fun t => x (j, t))

def marked (g : Fin m) : VVar m := .inl (.inl g)
def extra : VVar m := .inr false
def axis : VVar m := .inr true
def selector (b : Bool) (t : SelectorVar m) : VVar m := .inl (.inr (b, t))

def challenge (u : Cell m → Bool) (v : VVar m → Bool) (x : XVar m → Bool) :=
  (∀ b, (v extra = false ∨ v (selector b (.inr 0)) = true) ∧
    chain (fun t => v (selector b t))) ∧
  (∀ i j, v (selector false (.inl i)) = false ∨
    v (selector true (.inl j)) = false ∨ u (i, j) = true) ∧
  (∀ i, v (selector false (.inl i)) = false ∨ x (1, .inl i) = false ∨ v axis = true) ∧
  (∀ j, v (selector true (.inl j)) = false ∨ x (2, .inl j) = false ∨ v axis = false)

def check (y : Addr m → Bool) (x : XVar m → Bool)
    (u : Cell m → Bool) (v : VVar m → Bool) :=
  selectsAll x ∧ challenge u v x ∧
  (∀ g, x (0, .inl g) = false ∨ v extra = true ∨ v (marked g) = false) ∧
  (∀ g i j, y (g, i, j) = true ∨ u (i, j) = false ∨ v (marked g) = true)

def input (l : Addr m) : Var m := .inl (.inl l)
def first (l : XVar m) : Var m := .inl (.inr l)
def table (l : Cell m) : Var m := .inr (.inl l)
def last (l : VVar m) : Var m := .inr (.inr l)

theorem definable_chain {A : Type} (z : SelectorVar m → A) :
    Width3Definable fun a => chain (a ∘ z) := by
  apply Width3Definable.and (definable_lit _ _)
  apply definable_forall
  intro i
  exact definable_or3 _ _ _ _ _ _

theorem encoded (m : ℕ) : Width3Definable fun a : Var m → Bool =>
    check (a ∘ input) (a ∘ first) (a ∘ table) (a ∘ last) := by
  unfold check selectsAll select challenge
  apply Width3Definable.and
  · apply definable_forall
    intro j
    exact (definable_lit _ _).and (definable_chain (fun t => first (j, t)))
  refine Width3Definable.and
    (Width3Definable.and ?_ (Width3Definable.and ?_ (Width3Definable.and ?_ ?_)))
    (Width3Definable.and ?_ ?_)
  · apply definable_forall
    intro b
    exact (definable_or2 _ _ _ _).and (definable_chain (fun t => last (selector b t)))
  · apply definable_forall
    intro i
    apply definable_forall
    intro j
    exact definable_or3 _ _ _ _ _ _
  · apply definable_forall
    intro i
    exact definable_or3 _ _ _ _ _ _
  · apply definable_forall
    intro j
    exact definable_or3 _ _ _ _ _ _
  · apply definable_forall
    intro g
    exact definable_or3 _ _ _ _ _ _
  · apply definable_forall
    intro g
    apply definable_forall
    intro i
    apply definable_forall
    intro j
    exact definable_or3 _ _ _ _ _ _

end B0012.Address
