module

public import B0015.Concrete.Rule
public import B0015.Indexing.Query
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Basic

@[expose] public section

namespace B0015.Search

open B0015.Statements

variable {n d : ℕ}

def tableRows (T : Table n d) : List Word := (each (tagIndex d)).map fun t => List.ofFn (T t)

def childrenAt (k : ℕ) (c : Word) : List Word := [c.set k false, c.set k true]

theorem tableRows_length (T : Table n d) : (tableRows T).length = width d := by
  rw [tableRows, List.length_map, each_length]

theorem tableRows_word {T : Table n d} {w : Word} (hw : w ∈ tableRows T) : w.length = n := by
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp hw
  exact List.length_ofFn

theorem each_asTable (xs : List (Vec n)) (full : xs.length = width d) :
    (each (tagIndex d)).map (asTable xs full) = xs := by
  apply List.ext_getElem
  · simp [full]
  · intro i h1 h2
    simp [each, asTable]

theorem tableRows_asTable (xs : List (Vec n)) (full : xs.length = width d) :
    tableRows (asTable xs full) = xs.map List.ofFn := by
  have h := congrArg (List.map List.ofFn) (each_asTable xs full)
  rw [List.map_map] at h
  exact h

theorem tableRows_get (T : Table n d) (t : Tag d) (i : Fin n) :
    rowsAt (tableRows T) (tagIndex d t).val i.val = T t i := by
  let xs := (each (tagIndex d)).map T
  have full : xs.length = width d := by
    rw [List.length_map, each_length]
  have same : asTable xs full = T := by
    funext s
    simp [xs, asTable, each]
  have rows : tableRows T = xs.map List.ofFn := by
    rw [← tableRows_asTable xs full, same]
  rw [rows, rowsAt_asTable xs full, same]

theorem queryCNF_tableRows (F : Formula (Fin n)) (T : Table n d) (k : ℕ) :
    queryCNF F T k = queryAt n d (plain F) (rowsAt (tableRows T)) k :=
  queryCNF_eq F T k (tableRows_get T)

theorem erase_each (b : Tag d) :
    (each (tagIndex d)).erase b =
      ((List.finRange (width d)).eraseIdx (tagIndex d b).val).map (tagIndex d).symm := by
  rw [← List.erase_eq_eraseIdx_of_idxOf (List.idxOf_finRange (tagIndex d b)),
    List.map_erase (tagIndex d).symm.injective, Equiv.symm_apply_apply]
  rfl

theorem erase_asTable (xs : List (Vec n)) (full : xs.length = width d) (b : Tag d) :
    ((each (tagIndex d)).erase b).map (asTable xs full) = xs.eraseIdx (tagIndex d b).val := by
  have h : (List.finRange (width d)).map (asTable xs full ∘ (tagIndex d).symm) = xs := by
    rw [← List.map_map]
    exact each_asTable xs full
  rw [erase_each, List.map_map, ← List.eraseIdx_map, h]

theorem addCandidate_rows (drop : Pruner n d) (k : ℕ) (s : State n) (c : Vec n)
    (full : (c :: s.1).length = width d) :
    (addCandidate drop k s c).1.map List.ofFn =
      ((c :: s.1).map List.ofFn).eraseIdx (tagIndex d (drop (asTable _ full) k)).val := by
  unfold addCandidate
  dsimp only
  rw [dite_eq_left full]
  dsimp only
  rw [erase_asTable, List.eraseIdx_map]

theorem addCandidate_short (drop : Pruner n d) (k : ℕ) (s : State n) (c : Vec n)
    (short : (c :: s.1).length ≠ width d) :
    addCandidate drop k s c = (c :: s.1, s.2) := by
  unfold addCandidate
  dsimp only
  rw [dite_eq_right short]

theorem ofFn_update (k : ℕ) (b : Bool) (c : Vec n) :
    List.ofFn (fun i : Fin n => if i.val = k then b else c i) = (List.ofFn c).set k b := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_ofFn, List.getElem_set]
    by_cases h : i = k
    · subst h
      simp
    · have h' : k ≠ i := Ne.symm h
      simp [h, h']

theorem children_ofFn (k : ℕ) (c : Vec n) :
    (children k c).map List.ofFn = childrenAt k (List.ofFn c) := by
  simp only [children, childrenAt, List.map_cons, List.map_nil, ofFn_update]

theorem flatMap_children (k : ℕ) (xs : List (Vec n)) :
    (xs.map List.ofFn).flatMap (childrenAt k) = (xs.flatMap (children k)).map List.ofFn := by
  induction xs with
  | nil => rfl
  | cons c xs ih =>
    rw [List.map_cons, List.flatMap_cons, List.flatMap_cons, List.map_append, ih,
      children_ofFn]

theorem childrenAt_word {k : ℕ} {c w : Word} (hw : w ∈ childrenAt k c) : w.length = c.length := by
  simp only [childrenAt, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl <;> exact List.length_set

theorem ofFn_false : List.ofFn (fun _ : Fin n => false) = List.replicate n false :=
  List.ext_getElem (by simp) (by simp)

end B0015.Search
