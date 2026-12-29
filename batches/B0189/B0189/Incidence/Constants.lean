module

public import B0189.Incidence.FrameData

@[expose] public section

namespace B0189.Incidence

variable {ι J : Type} {D : ι → ι → Prop} {R : Type} [Ring R]
  {d : IdempotentDimension R} {P : ι → R} {K : R} {f : Axes R K}
  {F : Plane f} {c : PlaneConfiguration D}

def Axes.swap (f : Axes R K) : Axes R K where
  x := f.x
  y := f.z
  z := f.y
  a := f.a
  b := f.c
  c := f.b
  xk := f.xk
  yk := f.zk
  zk := f.yk
  ax := f.ax
  ay := f.az
  az := f.ay
  bx := f.cx
  by' := f.cz
  bz := f.cy
  cx := f.bx
  cy := f.bz
  cz := f.by'

namespace PlaneConfiguration

theorem Coordinates.origin_pair (r : c.Coordinates P F) :
    IsPair (P (c.axis 2)) (f.affine 0 0) (f.row 0 0) := by
  simp only [Axes.affine, Axes.row, mul_zero, zero_mul, zero_add, ← r.origin]
  exact ⟨by rw [mul_assoc, f.cz, f.zk], by rw [← mul_assoc, f.cz, F.normalized.kc]⟩

theorem Coordinates.negative_pair (r : c.Coordinates P F) (h : Representation D d P)
    {v w : ι} (hw : IsPair (P w) (f.affine K 0) (f.row K 0)) (hv : c.Supported v)
    (hy : D (c.axis 1) v) (hz : D v w) :
    IsPair (P v) (f.affine (-K) 0) (f.row (-K) 0) := by
  have hn : f.swap.Normalized := ⟨F.normalized.ka, F.normalized.kc, F.normalized.kb⟩
  rw [Axes.affine, Axes.row, f.xk, F.normalized.ka, mul_zero, zero_mul,
    add_zero, add_zero] at hw
  obtain ⟨hl, hr⟩ := c.support h hv
  obtain ⟨ha, hb⟩ := h.orthogonal _ _ hy
  rw [add_mul, add_mul, ha, add_zero, ← add_mul, ← r.column, ← r.origin] at hl
  rw [mul_add, mul_add, hb, add_zero, ← mul_add, ← r.column, ← r.origin] at hr
  obtain ⟨hp, hq⟩ := h.orthogonal _ _ hz
  have he := f.swap.negative hn (r.point h v) hw hl hr hp hq
  have hc : P v * (f.x - f.z) = f.x - f.z := he.column
  have hd : (f.a - f.c) * P v = f.a - f.c := he.row
  rw [Axes.affine, Axes.row, mul_neg, neg_mul, f.xk, F.normalized.ka, mul_zero,
    zero_mul, add_zero, add_zero, show -f.x + f.z = -(f.x - f.z) by abel,
    show -f.a + f.c = -(f.a - f.c) by abel]
  exact ⟨by rw [mul_neg, hc], by rw [neg_mul, hd]⟩

inductive Input (J : Type)
  | zero
  | one
  | negOne
  | variable (j : J)

def Input.value (K : R) (x : J → R) : Input J → R
  | .zero => 0
  | .one => K
  | .negOne => -K
  | .variable i => x i

def Input.vertex (q : c.FrameData) (m : ι) (v : J → ι) : Input J → ι
  | .zero => c.axis 2
  | .one => q.plus 0
  | .negOne => m
  | .variable i => v i

theorem evaluation_constants (r : c.Coordinates P F) (h : Representation D d P)
    (q : c.FrameData) (hw : IsPair (P (q.plus 0)) (f.affine K 0) (f.row K 0))
    {m : ι} (hm : c.Supported m) (hy : D (c.axis 1) m) (hz : D m (q.plus 0))
    {v : J → ι} {x y : J → R} (e : Plane.Evaluation f (P ∘ v) x y) :
    Plane.Evaluation f (P ∘ Input.vertex q m v) (Input.value K x) (Input.value K y) := by
  have hn : IsCoordinate K (-K) := ⟨by rw [mul_neg, f.kk], by rw [neg_mul, f.kk]⟩
  constructor
  · rintro (_ | _ | _ | i)
    · exact IsCoordinate.zero _
    · exact f.unit
    · exact hn
    · exact e.column i
  · rintro (_ | _ | _ | i)
    · exact IsCoordinate.zero _
    · exact f.unit
    · exact hn
    · exact e.row i
  · rintro (_ | _ | _ | i)
    · exact r.origin_pair
    · exact hw
    · exact r.negative_pair h hw hm hy hz
    · exact e.input i

end PlaneConfiguration

end B0189.Incidence
