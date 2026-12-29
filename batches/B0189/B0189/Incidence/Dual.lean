module

public import B0189.Incidence.Arithmetic

@[expose] public section

namespace B0189.Incidence

open MulOpposite

variable {R : Type} [Ring R] {K A B P Q M X Y W X' Y' W' : R} {d : IdempotentDimension R}

structure IsPair (P A B : R) : Prop where
  column : P * A = A
  row : B * P = B

theorem IsPoint.opposite (h : IsPoint d K P) : IsPoint d.opposite (op K) (op P) :=
  ⟨congrArg op h.idempotent, h.dimension⟩

theorem IsCoordinate.opposite (h : IsCoordinate K X) : IsCoordinate (op K) (op X) :=
  ⟨congrArg op h.right, congrArg op h.left⟩

namespace Axes

structure Normalized (f : Axes R K) : Prop where
  ka : K * f.a = f.a
  kb : K * f.b = f.b
  kc : K * f.c = f.c

variable {f : Axes R K}

def dual (f : Axes R K) (h : f.Normalized) : Axes Rᵐᵒᵖ (op K) where
  x := op f.a
  y := op f.b
  z := op f.c
  a := op f.x
  b := op f.y
  c := op f.z
  xk := congrArg op h.ka
  yk := congrArg op h.kb
  zk := congrArg op h.kc
  ax := congrArg op f.ax
  ay := congrArg op f.bx
  az := congrArg op f.cx
  bx := congrArg op f.ay
  by' := congrArg op f.by'
  bz := congrArg op f.cy
  cx := congrArg op f.az
  cy := congrArg op f.bz
  cz := congrArg op f.cz

def row (f : Axes R K) (X Y : R) : R := X * f.a + Y * f.b + f.c

def rowDirection (f : Axes R K) (X : R) : R := X * f.a - f.b

structure Incident (f : Axes R K) (d : IdempotentDimension R) (P Q M : R) : Prop where
  left : f.total * M = M
  right : M * f.total = M
  line : ∃ N, IsLine d K f.total N ∧ N * P = 0 ∧ N * Q = 0 ∧ N * M = 0 ∧
    P * N = 0 ∧ Q * N = 0 ∧ M * N = 0

theorem Incident.columns (h : f.Incident d P Q M) : f.Collinear d P Q M := by
  obtain ⟨n, hn, hp, hq, hm, _⟩ := h.line
  exact ⟨h.left, n, hn, hp, hq, hm⟩

theorem Incident.rows (h : f.Incident d P Q M) (hf : f.Normalized) :
    (f.dual hf).Collinear d.opposite (op P) (op Q) (op M) := by
  obtain ⟨n, hn, _, _, _, hp, hq, hm⟩ := h.line
  exact ⟨congrArg op h.right, op n,
    ⟨hn.toIsPoint.opposite, congrArg op hn.right, congrArg op hn.left⟩,
    congrArg op hp, congrArg op hq, congrArg op hm⟩

theorem Incident.add_mul (h : f.Incident d P Q M) (hf : f.Normalized)
    (hp : IsPair P (f.direction W) (f.rowDirection W'))
    (hq : IsPair Q (f.affine X Y) (f.row X' Y'))
    (hx : IsCoordinate K X) (hy : IsCoordinate K Y) (hw : IsCoordinate K W)
    (hx' : IsCoordinate K X') (hy' : IsCoordinate K Y') (hw' : IsCoordinate K W')
    (hm : IsPoint d K M) (hb : f.b * M = 0) (hy0 : M * f.y = 0) :
    IsPair M (f.affine (X + W * Y) 0) (f.row (X' + Y' * W') 0) := by
  refine ⟨f.affine_combination hx hy hw hm (h.columns.of_product hp.column hq.column) hb, ?_⟩
  apply op_injective
  exact (f.dual hf).affine_combination hx'.opposite hy'.opposite hw'.opposite hm.opposite
    ((h.rows hf).of_product (congrArg op hp.row) (congrArg op hq.row)) (congrArg op hy0)

theorem Incident.multiplication (h : f.Incident d P Q M) (hf : f.Normalized)
    (hp : IsPair P (f.direction X) (f.rowDirection X'))
    (hq : IsPair Q (f.affine 0 Y) (f.row 0 Y'))
    (hx : IsCoordinate K X) (hy : IsCoordinate K Y)
    (hx' : IsCoordinate K X') (hy' : IsCoordinate K Y')
    (hm : IsPoint d K M) (hb : f.b * M = 0) (hy0 : M * f.y = 0) :
    IsPair M (f.affine (X * Y) 0) (f.row (Y' * X') 0) := by
  simpa only [zero_add] using h.add_mul hf hp hq (.zero _) hy hx (.zero _) hy' hx' hm hb hy0

theorem Incident.addition (h : f.Incident d P Q M) (hf : f.Normalized)
    (hp : IsPair P (f.direction K) (f.rowDirection K))
    (hq : IsPair Q (f.affine X Y) (f.row X' Y'))
    (hx : IsCoordinate K X) (hy : IsCoordinate K Y)
    (hx' : IsCoordinate K X') (hy' : IsCoordinate K Y')
    (hm : IsPoint d K M) (hb : f.b * M = 0) (hy0 : M * f.y = 0) :
    IsPair M (f.affine (X + Y) 0) (f.row (X' + Y') 0) := by
  simpa only [hy.left, hy'.right] using h.add_mul hf hp hq hx hy f.unit hx' hy' f.unit hm hb hy0

end Axes

end B0189.Incidence
