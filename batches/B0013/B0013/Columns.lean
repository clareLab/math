module

public import B0013.BitsToStack

@[expose] public section

namespace B0013.SingleTape

open Machine.Stack

def height (s : State) :=
  max (max s.1.length s.2.1.length) (max s.2.2.1.length s.2.2.2.length)

def tails (s : State) : State := (s.1.tail, s.2.1.tail, s.2.2.1.tail, s.2.2.2.tail)

def column (s : State) (i : Nat) : Tops := (s.1[i]?, s.2.1[i]?, s.2.2.1[i]?, s.2.2.2[i]?)

def cols (s : State) : List Tops := (List.range (height s)).map (column s)

theorem height_tail (s : State) : height (tails s) = height s - 1 := by
  simp only [height, tails, List.length_tail]
  omega

theorem col_nonblank {s : State} {i : Nat} (h : i < height s) : column s i ≠ blank := by
  simp only [column, blank, ne_eq, Prod.mk.injEq, List.getElem?_eq_none_iff]
  unfold height at h
  omega

theorem col_empty (s : State) {i : Nat} (h : height s ≤ i) : column s i = blank := by
  simp only [column, blank, Prod.mk.injEq, List.getElem?_eq_none_iff]
  unfold height at h
  omega

@[simp] theorem length_cols (s : State) : (cols s).length = height s := by simp [cols]

theorem cols_cons (s : State) (h : height s ≠ 0) : cols s = heads s :: cols (tails s) := by
  unfold cols
  rw [height_tail, ← Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h)]
  generalize height s - 1 = k
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  simp [column, heads, Function.comp_def, tails, List.head?_eq_getElem?]

theorem cols_head (s : State) : (cols s).headI = heads s := by
  by_cases h : height s = 0
  · have eq := col_empty s (i := 0) h.le
    have e : cols s = [] := by simp [cols, h]
    rw [e]
    have same : column s 0 = heads s := by simp [column, heads, List.head?_eq_getElem?]
    rw [← same, eq]
    rfl
  · rw [cols_cons s h]
    rfl

theorem cols_tail (s : State) : (cols s).tail = cols (tails s) := by
  by_cases h : height s = 0
  · simp [cols, height_tail, h]
  · rw [cols_cons s h]; rfl

def letter (b : Bool) : Tops := (some b, none, none, none)

theorem cols_input (w : Word) : cols (w, [], [], []) = w.map letter := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [cols_cons _ (by simp [height]), List.map_cons]
    exact congrArg (letter b :: ·) ih

def add (u s : State) : State :=
  (u.1 ++ s.1, u.2.1 ++ s.2.1, u.2.2.1 ++ s.2.2.1, u.2.2.2 ++ s.2.2.2)

def single (h : Tops) : State :=
  (h.1.toList, h.2.1.toList, h.2.2.1.toList, h.2.2.2.toList)

theorem height_add (u s : State) : height (add u s) ≤ height u + height s := by
  simp only [height, add, List.length_append, max_le_iff]
  exact ⟨⟨Nat.add_le_add (by omega) (by omega), Nat.add_le_add (by omega) (by omega)⟩,
    Nat.add_le_add (by omega) (by omega), Nat.add_le_add (by omega) (by omega)⟩

theorem height_single (h : Tops) : height (single h) ≤ 1 := by
  have aux (b : Option Bool) : b.toList.length ≤ 1 := by cases b <;> simp
  simp only [height, single, max_le_iff]
  exact ⟨⟨aux _, aux _⟩, aux _, aux _⟩

theorem head_add (u s : State) :
    heads (add u (single (heads s))) = heads (add u s) := by
  have aux (x y : Word) : (x ++ y.head?.toList).head? = (x ++ y).head? := by
    cases x <;> cases y <;> rfl
  simp only [heads, add, single, aux]

theorem tail_add (u s : State) :
    add (tails (add u (single (heads s)))) (tails s) = tails (add u s) := by
  have aux (x y : Word) : (x ++ y.head?.toList).tail ++ y.tail = (x ++ y).tail := by
    cases x <;> cases y <;> simp
  simp only [tails, add, single, heads, aux]

theorem act_add (op : Action) (s : State) :
    add (act op (single (heads s))) (tails s) = act op s := by
  have aux (e : Edit) (x : Word) : edit e x.head?.toList ++ x.tail = edit e x := by
    rcases e with ⟨_ | _, v⟩ <;> cases x <;> simp [edit]
  simp only [add, act, single, heads, tails, aux]

abbrev Queue (d : Nat) := {s : State // height s ≤ d}

instance queueFinite (d : Nat) : Finite (Queue d) := by
  apply Finite.of_injective (fun q : Queue d => fun i : Fin d => column q.val i.val)
  intro x y he
  have eq (i : Nat) : column x.val i = column y.val i := by
    by_cases h : i < d
    · exact congrFun he ⟨i, h⟩
    · exact (col_empty _ (x.property.trans (by omega))).trans
        (col_empty _ (y.property.trans (by omega))).symm
  apply Subtype.ext
  simp only [column, Prod.mk.injEq] at eq
  exact Prod.ext (List.ext_getElem? fun i => (eq i).1)
    (Prod.ext (List.ext_getElem? fun i => (eq i).2.1)
      (Prod.ext (List.ext_getElem? fun i => (eq i).2.2.1)
        (List.ext_getElem? fun i => (eq i).2.2.2)))

def advance {d : Nat} (q : Queue d) (x : Tops) : Queue d :=
  ⟨tails (add q.val (single x)), by
    rw [height_tail]
    have := height_add q.val (single x)
    have := height_single x
    have := q.property
    omega⟩

def emit {d : Nat} (q : Queue d) (x : Tops) := heads (add q.val (single x))

def packet (p : Block) (r : p.Label × Tops) :=
  act (p.code r.1 r.2).1 (single r.2)

noncomputable def delay (p : Block) := Finset.univ.sup (fun r => height (packet p r))

def initial (p : Block) (l : p.Label) (x : Tops) : Queue (delay p) :=
  ⟨packet p (l, x), Finset.le_sup (f := fun r => height (packet p r)) (Finset.mem_univ _)⟩

theorem act_size (p : Block) (l : p.Label) (s : State) :
    height (act (p.code l (heads s)).1 s) ≤ height s + delay p := by
  rw [← act_add]
  refine (height_add ..).trans ?_
  have h : height (act (p.code l (heads s)).1 (single (heads s))) ≤ delay p :=
    (initial p l (heads s)).property
  rw [height_tail]
  omega

end B0013.SingleTape
