module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Common

@[expose] public section

namespace B0065

open Finset

variable {X Y : Type*} [Fintype X] [DecidableEq X] [DecidableEq Y] {d : ℕ}

theorem card_list_prod_ne_le (ι : X → Y) (s : Fin d → Equiv.Perm X) (t : Fin d → Equiv.Perm Y)
    (c : List (Fin d)) :
    (univ.filter fun p => ι ((c.map s).prod p) ≠ (c.map t).prod (ι p)).card ≤
      (c.map fun i => (univ.filter fun p => ι (s i p) ≠ t i (ι p)).card).sum := by
  induction c with
  | nil => simp
  | cons i c ih =>
    have hsub : (univ.filter fun p =>
        ι (((i :: c).map s).prod p) ≠ ((i :: c).map t).prod (ι p)) ⊆
        (univ.filter fun p => ι ((c.map s).prod p) ≠ (c.map t).prod (ι p)) ∪
          univ.filter fun p => ι (s i ((c.map s).prod p)) ≠ t i (ι ((c.map s).prod p)) := by
      intro p hp
      simp only [mem_filter, mem_univ, true_and, List.map_cons, List.prod_cons,
        Equiv.Perm.mul_apply, mem_union] at hp ⊢
      by_contra h
      push Not at h
      exact hp (by rw [h.2, h.1])
    have hcard : (univ.filter fun p => ι (s i ((c.map s).prod p)) ≠
        t i (ι ((c.map s).prod p))).card =
        (univ.filter fun p => ι (s i p) ≠ t i (ι p)).card :=
      card_equiv (c.map s).prod fun p => by simp
    have e : ((i :: c).map fun i => (univ.filter fun p => ι (s i p) ≠ t i (ι p)).card).sum =
        (univ.filter fun p => ι (s i p) ≠ t i (ι p)).card +
          (c.map fun i => (univ.filter fun p => ι (s i p) ≠ t i (ι p)).card).sum := by
      rw [List.map_cons, List.sum_cons]
    rw [e]
    calc _ ≤ _ := card_le_card hsub
      _ ≤ _ := card_union_le _ _
      _ ≤ _ := by rw [hcard]; omega

end B0065
