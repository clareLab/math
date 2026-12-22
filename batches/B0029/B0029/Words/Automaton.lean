module

public import B0029.Bound
import Mathlib.Data.List.Perm.Basic

@[expose] public section

namespace B0029.Words
open Finset

inductive Tag where
  | no | yes | free
  deriving DecidableEq

def literal (b : Bool) : Tag := if b then .yes else .no

structure Automaton where
  delta : ℕ → Tag → ℕ
  accept : ℕ → Bool
  lowerCard : ℕ → ℕ
  upperWeight : ℕ → ℕ

def push (i : ℕ) (s : Tag) (p : Finset ℕ × Finset ℕ) : Finset ℕ × Finset ℕ :=
  match s with
  | .no => p
  | .yes => (insert i p.1, insert i p.2)
  | .free => (p.1, insert i p.2)

def exits (M : Automaton) (q : ℕ) (b : Bool) :=
  [M.delta q (literal b), M.delta q .free].filter (· != 0)

def advance (M : Automaton) (b : Bool) (qs : List ℕ) : List ℕ :=
  qs.flatMap (fun q => exits M q b)

def paths (M : Automaton) (q : ℕ) : ℕ → Finset ℕ → List (Finset ℕ × Finset ℕ)
  | 0, _ => if q != 0 && M.accept q then [(∅, ∅)] else []
  | n + 1, X =>
    let step := fun s => if M.delta q s = 0 then [] else
      (paths M (M.delta q s) n X).map (push n s)
    step (literal (decide (n ∈ X))) ++ step .free

def count (M : Automaton) (n : ℕ) (X : Finset ℕ) (qs : List ℕ) :=
  (qs.map (fun q => (paths M q n X).length)).sum

def weight (M : Automaton) (qs : List ℕ) :=
  (qs.map fun q => if q != 0 && M.accept q then 1 else 0).sum

theorem count_zero (M : Automaton) (X : Finset ℕ) (qs : List ℕ) :
    count M 0 X qs = weight M qs := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    unfold count weight at *
    simp only [List.map_cons, List.sum_cons, ih]
    rw [paths]
    split <;> rfl

theorem count_succ (M : Automaton) (n : ℕ) (X : Finset ℕ) (qs : List ℕ) :
    count M (n + 1) X qs = count M n X (advance M (decide (n ∈ X)) qs) := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    unfold count advance at *
    simp only [List.flatMap_cons, List.map_append, List.map_cons, List.sum_cons,
      List.sum_append, ih]
    congr 1
    rw [paths]
    dsimp only
    by_cases h : M.delta q (literal (decide (n ∈ X))) = 0 <;>
      by_cases f : M.delta q .free = 0 <;>
      simp [exits, h, f]

theorem count_perm (M : Automaton) (n : ℕ) (X : Finset ℕ) {qs rs : List ℕ}
    (perm : List.Perm qs rs) : count M n X qs = count M n X rs :=
  (perm.map _).sum_eq

end B0029.Words
