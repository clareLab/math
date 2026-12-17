module

public import B0012.AddressTiny
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod

@[expose] public section

namespace B0012.Address
open Statements Finset

abbrev Addr (m : ℕ) := Fin m × Fin m × Fin m
abbrev Cell (m : ℕ) := Fin m × Fin m
abbrev Track (m : ℕ) := Fin m ⊕ Fin (m+1)
abbrev Early (m : ℕ) := Fin 3 × Track m
abbrev Late (m : ℕ) := (Fin m ⊕ (Bool × Track m)) ⊕ Bool
abbrev Var (m : ℕ) := (Addr m ⊕ Early m) ⊕ (Cell m ⊕ Late m)

variable {m : ℕ}

def chain (z : Track m → Bool) :=
  z (.inr (Fin.last m)) = false ∧
  ∀ i : Fin m, z (.inr i.castSucc) = false ∨ z (.inl i) = true ∨ z (.inr i.succ) = true

def select (z : Track m → Bool) := z (.inr 0) = true ∧ chain z

def early (x : Early m → Bool) := ∀ j, select (fun t => x (j, t))

def marked (g : Fin m) : Late m := .inl (.inl g)
def extra : Late m := .inr false
def axis : Late m := .inr true
def request (b : Bool) (t : Track m) : Late m := .inl (.inr (b, t))

def challenge (u : Cell m → Bool) (v : Late m → Bool) (x : Early m → Bool) :=
  (∀ b, (v extra = false ∨ v (request b (.inr 0)) = true) ∧
    chain (fun t => v (request b t))) ∧
  (∀ i j, v (request false (.inl i)) = false ∨
    v (request true (.inl j)) = false ∨ u (i, j) = true) ∧
  (∀ i, v (request false (.inl i)) = false ∨ x (1, .inl i) = false ∨ v axis = true) ∧
  (∀ j, v (request true (.inl j)) = false ∨ x (2, .inl j) = false ∨ v axis = false)

def check (y : Addr m → Bool) (x : Early m → Bool)
    (u : Cell m → Bool) (v : Late m → Bool) :=
  early x ∧ challenge u v x ∧
  (∀ g, x (0, .inl g) = false ∨ v extra = true ∨ v (marked g) = false) ∧
  (∀ g i j, y (g, i, j) = true ∨ u (i, j) = false ∨ v (marked g) = true)

def input (l : Addr m) : Var m := .inl (.inl l)
def first (l : Early m) : Var m := .inl (.inr l)
def table (l : Cell m) : Var m := .inr (.inl l)
def last (l : Late m) : Var m := .inr (.inr l)

theorem chain_tiny {A : Type} (z : Track m → A) : Tiny fun a => chain (a ∘ z) := by
  apply Tiny.and (one _ _)
  apply every
  intro i
  exact three _ _ _ _ _ _

theorem encoded (m : ℕ) : Tiny fun a : Var m → Bool =>
    check (a ∘ input) (a ∘ first) (a ∘ table) (a ∘ last) := by
  unfold check early select challenge
  apply Tiny.and
  · apply every
    intro j
    exact (one _ _).and (chain_tiny (fun t => first (j, t)))
  refine Tiny.and (Tiny.and ?_ (Tiny.and ?_ (Tiny.and ?_ ?_))) (Tiny.and ?_ ?_)
  · apply every
    intro b
    exact (two _ _ _ _).and (chain_tiny (fun t => last (request b t)))
  · apply every
    intro i
    apply every
    intro j
    exact three _ _ _ _ _ _
  · apply every
    intro i
    exact three _ _ _ _ _ _
  · apply every
    intro j
    exact three _ _ _ _ _ _
  · apply every
    intro g
    exact three _ _ _ _ _ _
  · apply every
    intro g
    apply every
    intro i
    apply every
    intro j
    exact three _ _ _ _ _ _

end B0012.Address
