module

public import B0015.Statements.Main

@[expose] public section

namespace B0015.Search

open B0015.Statements

abbrev Assignment := ℕ → Bool

def eval (f : CNF) (a : Assignment) : Bool :=
  f.all fun c => c.any fun l => a l.1 == l.2

def Satisfiable (f : CNF) : Prop := ∃ a, eval f a = true

abbrev Literal (ι : Type) := ι × Bool
abbrev Formula (ι : Type) := List (List (Literal ι))

variable {ι : Type}

def bit (x : ι → Bool) (l : Literal ι) : Bool := x l.1 == l.2

def accepts (F : Formula ι) (x : ι → Bool) : Bool :=
  F.all fun c => c.any (bit x)

def Exact (F : Formula ι) : Prop :=
  ∀ c ∈ F, c.length = 3 ∧ (c.map Prod.fst).Nodup

def opposite (l : Literal ι) : Literal ι := (l.1, !l.2)

def stepGate (u v w : ι) (use : Bool) : Formula ι :=
  if use then
    [[(u,true),(v,true),(w,false)], [(u,true),(v,false),(w,true)],
     [(u,false),(v,true),(w,true)], [(u,false),(v,false),(w,false)]]
  else
    [[(u,false),(w,true),(v,true)], [(u,false),(w,true),(v,false)],
     [(u,true),(w,false),(v,true)], [(u,true),(w,false),(v,false)]]

theorem accepts_append (F G : Formula ι) (x : ι → Bool) :
    accepts (F ++ G) x = (accepts F x && accepts G x) := List.all_append

theorem Exact.append {F G : Formula ι} (hF : Exact F) (hG : Exact G) : Exact (F ++ G) :=
  List.forall_mem_append.mpr ⟨hF, hG⟩

@[simp] theorem stepGate_length (u v w : ι) (use : Bool) :
    (stepGate u v w use).length = 4 := by cases use <;> rfl

def Occurs (F : Formula ι) (i : ι) : Prop := i ∈ F.flatten.map Prod.fst

theorem occurs_append (F G : Formula ι) (i : ι) :
    Occurs (F ++ G) i ↔ Occurs F i ∨ Occurs G i := by
  rw [Occurs, List.flatten_append, List.map_append, List.mem_append]
  rfl

theorem stepGate_occurs (u v w : ι) (use : Bool) (i : ι) :
    Occurs (stepGate u v w use) i ↔ i ∈ [u,v,w] := by
  cases use <;> simp [Occurs, stepGate] <;> grind

@[simp] theorem bit_true (x : ι → Bool) (i : ι) : bit x (i,true) = x i := by
  simp [bit]

@[simp] theorem bit_false (x : ι → Bool) (i : ι) : bit x (i,false) = !(x i) := by
  simp [bit]

@[simp] theorem bit_opposite (x : ι → Bool) (l : Literal ι) :
    bit x (opposite l) = !(bit x l) := by
  simp only [bit, opposite]
  cases x l.1 <;> cases l.2 <;> rfl

theorem stepGate_iff (u v w : ι) (use : Bool) (x : ι → Bool) :
    accepts (stepGate u v w use) x = true ↔ x w = (x u ^^ (use && x v)) := by
  cases use <;>
    simp only [stepGate, Bool.false_eq_true, ↓reduceIte, accepts, List.all_cons, List.all_nil,
      List.any_cons, List.any_nil, bit_true, bit_false] <;>
    cases x u <;> cases x v <;> cases x w <;> decide

theorem stepGate_exact {u v w : ι} (use : Bool) (distinct : [u,v,w].Nodup) :
    Exact (stepGate u v w use) := by
  cases use <;> simp [Exact, stepGate] at distinct ⊢ <;> grind

end B0015.Search
