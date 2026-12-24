module

public import B0093.Statements.Main
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace B0093

open Finset

namespace DecisionTree

variable {Q : Type}

theorem card_queried_le [DecidableEq Q] (T : DecisionTree Q) (x : Q → Bool) :
    (T.queried x).card ≤ T.numQueries x := by
  induction T with
  | leaf y => simp [queried]
  | node q next ih =>
    simp only [queried, numQueries]
    exact (card_insert_le _ _).trans (by have := ih (x q); omega)

theorem eval_eq_of_agree [DecidableEq Q] (T : DecisionTree Q) {x y : Q → Bool}
    (h : ∀ q ∈ T.queried x, x q = y q) :
    T.eval y = T.eval x ∧ T.queried y = T.queried x ∧ T.numQueries y = T.numQueries x := by
  induction T with
  | leaf b => simp [eval, queried, numQueries]
  | node q next ih =>
    have hq : x q = y q := h q (by simp [queried])
    have h' : ∀ r ∈ (next (x q)).queried x, x r = y r := fun r hr =>
      h r (by simp [queried, hr])
    obtain ⟨h1, h2, h3⟩ := ih (x q) h'
    refine ⟨?_, ?_, ?_⟩ <;> simp only [eval, queried, numQueries, ← hq, h1, h2, h3]

def map {R : Type} (f : Q → R) : DecisionTree Q → DecisionTree R
  | leaf y => leaf y
  | node q next => node (f q) fun v => (next v).map f

theorem eval_map {R : Type} (f : Q → R) (T : DecisionTree Q) (x : R → Bool) :
    (T.map f).eval x = T.eval (x ∘ f) := by
  induction T with
  | leaf y => rfl
  | node q next ih => exact ih _

theorem numQueries_map {R : Type} (f : Q → R) (T : DecisionTree Q) (x : R → Bool) :
    (T.map f).numQueries x = T.numQueries (x ∘ f) := by
  induction T with
  | leaf y => rfl
  | node q next ih => simp only [map, numQueries, Function.comp_apply, ih]

def search : List Q → DecisionTree Q
  | [] => leaf true
  | q :: l => node q fun v => if v then leaf false else search l

theorem eval_search (l : List Q) (x : Q → Bool) :
    (search l).eval x = decide (∀ q ∈ l, x q = false) := by
  induction l with
  | nil => simp [search, eval]
  | cons q l ih =>
    cases hq : x q <;> simp [search, eval, hq, ih]

theorem numQueries_search_cons (q : Q) (l : List Q) (x : Q → Bool) :
    (search (q :: l)).numQueries x = if x q then 1 else (search l).numQueries x + 1 := by
  cases hq : x q <;> simp [search, numQueries, hq]

theorem numQueries_search_le (l : List Q) (x : Q → Bool) :
    (search l).numQueries x ≤ l.length := by
  induction l with
  | nil => simp [search, numQueries]
  | cons q l ih =>
    rw [numQueries_search_cons]
    split_ifs <;> simp; omega

theorem queried_search_subset [DecidableEq Q] (l : List Q) (x : Q → Bool) :
    (search l).queried x ⊆ l.toFinset := by
  induction l with
  | nil => simp [search, queried]
  | cons q l ih =>
    cases hq : x q
    · simp only [search, queried, hq, Bool.false_eq_true, ite_false, List.toFinset_cons]
      exact insert_subset_insert _ ih
    · simp [search, queried, hq]

theorem eval_search_charVec [DecidableEq Q] (l : List Q) (F : Finset Q) (hF : F ⊆ l.toFinset) :
    (search l).eval (charVec F) = decide (F = ∅) := by
  rw [eval_search]
  congr 1
  apply propext
  constructor
  · intro h
    ext j
    simp only [notMem_empty, iff_false]
    intro hj
    have := h j (List.mem_toFinset.mp (hF hj))
    simp [charVec, hj] at this
  · rintro rfl q _
    simp [charVec]

theorem numQueries_search_congr [DecidableEq Q] (l : List Q) (F G : Finset Q)
    (h : ∀ q ∈ l, (q ∈ F ↔ q ∈ G)) :
    (search l).numQueries (charVec F) = (search l).numQueries (charVec G) := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    rw [numQueries_search_cons, numQueries_search_cons,
      ih fun r hr => h r (List.mem_cons_of_mem _ hr)]
    have := h q (List.mem_cons_self)
    simp [charVec, this]

def andThen : DecisionTree Q → DecisionTree Q → DecisionTree Q
  | leaf true, T' => T'
  | leaf false, _ => leaf false
  | node q next, T' => node q fun v => (next v).andThen T'

theorem eval_andThen (T T' : DecisionTree Q) (x : Q → Bool) :
    (T.andThen T').eval x = (T.eval x && T'.eval x) := by
  induction T with
  | leaf y => cases y <;> rfl
  | node q next ih => exact ih _

theorem numQueries_andThen_le (T T' : DecisionTree Q) (x : Q → Bool) :
    (T.andThen T').numQueries x ≤ T.numQueries x + T'.numQueries x := by
  induction T with
  | leaf y => cases y <;> simp [andThen, numQueries]
  | node q next ih =>
    simp only [andThen, numQueries]
    have := ih (x q)
    omega

def readAll [DecidableEq Q] : List Q → (Finset Q → Bool) → DecisionTree Q
  | [], g => leaf (g ∅)
  | q :: l, g => node q fun v => readAll l fun S => g (if v then insert q S else S)

theorem eval_readAll [DecidableEq Q] (l : List Q) (g : Finset Q → Bool) (x : Q → Bool) :
    (readAll l g).eval x = g (l.toFinset.filter fun q => x q = true) := by
  induction l generalizing g with
  | nil => simp [readAll, eval]
  | cons q l ih =>
    simp only [readAll, eval, ih]
    congr 1
    rw [List.toFinset_cons, filter_insert]

theorem queried_readAll [DecidableEq Q] (l : List Q) (g : Finset Q → Bool) (x : Q → Bool) :
    (readAll l g).queried x = l.toFinset := by
  induction l generalizing g with
  | nil => simp [readAll, queried]
  | cons q l ih => simp only [readAll, queried, ih, List.toFinset_cons]

theorem numQueries_readAll [DecidableEq Q] (l : List Q) (g : Finset Q → Bool) (x : Q → Bool) :
    (readAll l g).numQueries x = l.length := by
  induction l generalizing g with
  | nil => simp [readAll, numQueries]
  | cons q l ih => simp only [readAll, numQueries, ih, List.length_cons]

end DecisionTree

end B0093
