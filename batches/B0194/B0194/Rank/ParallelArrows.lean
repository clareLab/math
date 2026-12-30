module

public import B0194.Rank.MatchingRank

@[expose] public noncomputable section

namespace B0194

open Matrix

universe u

variable {S T : Type u} [Ring S] [Ring T] (f : S →+* T) (I : Type)

def triangularSubring : Subring (S × T × (I → Mat T 2 2)) where
  carrier := {x | ∀ i, x.2.2 i 0 0 = x.2.1 ∧ x.2.2 i 1 0 = 0 ∧ x.2.2 i 1 1 = f x.1}
  zero_mem' := by intro i; simp
  one_mem' := by intro i; simp
  add_mem' := by
    intro x y hx hy i
    simp [(hx i).1, (hx i).2.1, (hx i).2.2, (hy i).1, (hy i).2.1, (hy i).2.2]
  neg_mem' := by
    intro x hx i
    simp [(hx i).1, (hx i).2.1, (hx i).2.2]
  mul_mem' := by
    intro x y hx hy i
    simp [Matrix.mul_apply, Fin.sum_univ_two, (hx i).1, (hx i).2.1, (hx i).2.2,
      (hy i).1, (hy i).2.1, (hy i).2.2]

namespace triangularSubring

def first : triangularSubring f I →+* S :=
  (RingHom.fst _ _).comp (triangularSubring f I).subtype

def second : triangularSubring f I →+* T :=
  (RingHom.fst _ _).comp ((RingHom.snd _ _).comp (triangularSubring f I).subtype)

def entry (i : I) : triangularSubring f I →+ T where
  toFun x := x.val.2.2 i 0 1
  map_zero' := rfl
  map_add' _ _ := rfl

theorem entry_mul (i : I) (x y : triangularSubring f I) :
    entry f I i (x * y) = second f I x * entry f I i y +
      entry f I i x * f (first f I y) := by
  change (x.val.2.2 i * y.val.2.2 i) 0 1 = _
  rw [Matrix.mul_apply, Fin.sum_univ_two, (x.property i).1, (y.property i).2.2]
  rfl

def system (p : SylvesterRank S) (q : SylvesterRank T) :
    TriangularSystem (triangularSubring f I) where
  E := Unit
  V := Unit
  I := I
  source _ := ()
  target _ := ()
  S _ := S
  T _ := T
  edgeRank _ := p
  vertexRank _ := q
  inclusion _ := f
  edge _ := first f I
  vertex _ := second f I
  arrow := entry f I
  leibniz := entry_mul f I

def element (s : S) (t : T) (a : I → T) : triangularSubring f I :=
  ⟨(s, t, fun i => !![t, a i; 0, f s]), fun _ => ⟨rfl, rfl, rfl⟩⟩

variable {f I}

@[ext] theorem ext {x y : triangularSubring f I} (hs : first f I x = first f I y)
    (ht : second f I x = second f I y) (ha : ∀ i, entry f I i x = entry f I i y) :
    x = y := by
  refine Subtype.ext (Prod.ext hs (Prod.ext ht (funext fun i => Matrix.ext ?_)))
  intro j k
  fin_cases j <;> fin_cases k
  · exact (x.property i).1.trans (ht.trans (y.property i).1.symm)
  · exact ha i
  · exact (x.property i).2.1.trans (y.property i).2.1.symm
  · exact (x.property i).2.2.trans ((congrArg f hs).trans (y.property i).2.2.symm)

variable (f I)

def edge (s : S) := element f I s 0 0

def vertex (t : T) := element f I 0 t 0

open scoped Classical in
def arrow (i : I) := element f I 0 0 (fun j => if j = i then 1 else 0)

@[simp] theorem first_edge (s : S) : first f I (edge f I s) = s := rfl
@[simp] theorem first_vertex (t : T) : first f I (vertex f I t) = 0 := rfl
@[simp] theorem first_arrow (i : I) : first f I (arrow f I i) = 0 := rfl
@[simp] theorem second_edge (s : S) : second f I (edge f I s) = 0 := rfl
@[simp] theorem second_vertex (t : T) : second f I (vertex f I t) = t := rfl
@[simp] theorem second_arrow (i : I) : second f I (arrow f I i) = 0 := rfl
@[simp] theorem entry_edge (i : I) (s : S) : entry f I i (edge f I s) = 0 := rfl
@[simp] theorem entry_vertex (i : I) (t : T) : entry f I i (vertex f I t) = 0 := rfl

open scoped Classical in
@[simp] theorem entry_arrow (i j : I) :
    entry f I i (arrow f I j) = if i = j then 1 else 0 := rfl

theorem vertex_arrow (i : I) : vertex f I 1 * arrow f I i = arrow f I i := by
  apply ext <;> simp [entry_mul]

theorem arrow_edge (i : I) : arrow f I i * edge f I 1 = arrow f I i := by
  apply ext <;> simp [entry_mul]

theorem intertwine (i : I) (s : S) :
    vertex f I (f s) * arrow f I i = arrow f I i * edge f I s := by
  apply ext <;> simp [entry_mul, mul_ite, ite_mul]

end triangularSubring

end B0194
