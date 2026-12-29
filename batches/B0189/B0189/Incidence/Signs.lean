module

public import B0189.Incidence.Diagonal

@[expose] public section

namespace B0189.Incidence.Axes

variable {R : Type} [Ring R] {K P M N : R} {d : IdempotentDimension R} (f : Axes R K)

def signed (s : Bool) (x : R) : R := if s then -x else x

def changeSigns (s t : Bool) : Axes R K where
  x := f.x
  y := signed s f.y
  z := signed t f.z
  a := f.a
  b := signed s f.b
  c := signed t f.c
  xk := f.xk
  yk := by cases s <;> simp [signed, f.yk]
  zk := by cases t <;> simp [signed, f.zk]
  ax := f.ax
  ay := by cases s <;> simp [signed, f.ay]
  az := by cases t <;> simp [signed, f.az]
  bx := by cases s <;> simp [signed, f.bx]
  by' := by cases s <;> simp [signed, f.by']
  bz := by cases s <;> cases t <;> simp [signed, f.bz]
  cx := by cases t <;> simp [signed, f.cx]
  cy := by cases s <;> cases t <;> simp [signed, f.cy]
  cz := by cases t <;> simp [signed, f.cz]

theorem total_changeSigns (s t : Bool) : (f.changeSigns s t).total = f.total := by
  cases s <;> cases t <;> simp [changeSigns, total, signed]

theorem signed_diagonal (s t : Bool) (hp : IsPoint d K P)
    (hl : f.total * P = P) (hr : P * f.total = P)
    (hm : IsPair M (f.x - signed s f.y) (f.a - signed s f.b))
    (hn : IsPair N (f.x - signed t f.z) (f.a - signed t f.c))
    (hmp : M * P = 0) (hnp : N * P = 0) (hpm : P * M = 0) (hpn : P * N = 0) :
    P + P + P = (f.x + signed s f.y + signed t f.z) *
      (f.a + signed s f.b + signed t f.c) := by
  exact (f.changeSigns s t).diagonal_of_orthogonal hp
    (by rw [f.total_changeSigns, hl]) (by rw [f.total_changeSigns, hr])
    hm hn hmp hnp hpm hpn

theorem tetrahedron_sum (Q : Bool → Bool → R)
    (h : ∀ s t, Q s t + Q s t + Q s t = (f.x + signed s f.y + signed t f.z) *
      (f.a + signed s f.b + signed t f.c)) :
    let S := Q false false + Q false true + Q true false + Q true true
    S + S + S = f.total + f.total + f.total + f.total := by
  let T := fun s t => Q s t + Q s t + Q s t
  dsimp only
  calc
    _ = T false false + T false true + T true false + T true true := by unfold T; abel
    _ = _ := by
      simp only [T, h, signed, Bool.false_eq_true, ite_false, ite_true, _root_.add_mul, mul_add,
        neg_mul, mul_neg, total]
      abel

end B0189.Incidence.Axes
