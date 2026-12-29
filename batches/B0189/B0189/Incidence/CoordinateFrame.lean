module

public import B0189.Incidence.CoordinateBound
public import B0189.Incidence.Signs

@[expose] public section

noncomputable section

namespace B0189.Incidence

variable {R : Type} [Ring R] {K M : R} {d : IdempotentDimension R}

def Frame.coordinates {p : Option (Fin 4) → R} (f : Frame p K)
    (hd : d.dim 1 = 5 * d.dim K) : FourCoordinates R K where
  x i := f.x (some i)
  y i := f.a (some i)
  e := f.x none
  p := f.a none
  xk i := f.xk _
  ky i := f.ka _
  ek := f.xk _
  kp := f.ka _
  yx i j := by
    split
    · subst j
      exact f.ax _
    · exact f.off (by simpa using ‹i ≠ j›)
  pe := f.ax _
  px _ := f.off (by simp)
  ye _ := f.off (by simp)
  total := by
    have hh : f.x none * f.a none * f.x none = f.x none := by
      rw [mul_assoc, f.ax, f.xk]
    refine resolution d _ _ (fun i => f.xk (some i)) ?_
      (by rw [← mul_assoc, hh]) ?_ ?_ ?_
    · intro i j
      split
      · subst j
        exact f.ax _
      · exact f.off (by simpa using ‹i ≠ j›)
    · intro i
      rw [mul_assoc, f.off (show none ≠ some i by simp), mul_zero]
    · intro i
      rw [← mul_assoc, f.off (show some i ≠ none by simp), zero_mul]
    · rw [d.cyclic hh, f.ax, Fintype.card_fin, hd]
      push_cast
      ring

namespace Axes

def columns (f : Axes R M) : Fin 3 → R := ![f.x, f.y, f.z]

def rows (f : Axes R M) : Fin 3 → R := ![f.a, f.b, f.c]

theorem pairing (f : Axes R M) (i j : Fin 3) :
    f.rows i * f.columns j = if i = j then M else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [rows, columns, f.ax, f.ay, f.az, f.bx, f.by', f.bz, f.cx, f.cy, f.cz]

def secondSign : Fin 4 → Bool := ![false, false, true, true]

def thirdSign : Fin 4 → Bool := ![false, true, false, true]

variable [Algebra ℂ R]

theorem signedSum_product (f : Axes R M) (i : Fin 4) :
    signedSum f.columns i * signedSum f.rows i =
      (f.x + signed (secondSign i) f.y + signed (thirdSign i) f.z) *
      (f.a + signed (secondSign i) f.b + signed (thirdSign i) f.c) := by
  fin_cases i <;> simp [signedSum, tetrahedronMatrix, Fin.sum_univ_succ, columns, rows,
    signed, secondSign, thirdSign, _root_.add_mul, mul_add, neg_mul, mul_neg] <;> abel

theorem projection (f : Axes R M) (i : Fin 4) {P U V : R}
    (hp : IsPoint d M P) (hl : f.total * P = P) (hr : P * f.total = P)
    (hu : IsPair U (f.x - signed (secondSign i) f.y) (f.a - signed (secondSign i) f.b))
    (hv : IsPair V (f.x - signed (thirdSign i) f.z) (f.a - signed (thirdSign i) f.c))
    (hup : U * P = 0) (hvp : V * P = 0) (hpu : P * U = 0) (hpv : P * V = 0) :
    P + P + P = signedSum f.columns i * signedSum f.rows i := by
  rw [signedSum_product]
  exact f.signed_diagonal _ _ hp hl hr hu hv hup hvp hpu hpv

end Axes

end B0189.Incidence

end
