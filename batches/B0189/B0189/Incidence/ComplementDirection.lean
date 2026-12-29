module

public import B0189.Incidence.Double
public import B0189.Incidence.TetrahedronEquations

@[expose] public section

namespace B0189.Incidence.PlaneConfiguration

variable {ι J : Type} {D : ι → ι → Prop} {R : Type} [Ring R] [Algebra ℂ R]
  {c : PlaneConfiguration D} {q : EquationSystem c (Option J)}
  {d : IdempotentDimension R} {P : ι → R} {K : R} {p : J → R}
  {x y : Option J → R}

def plusTerm (i : J) : Term (Option J) := .add (.variable .one) (signTerm i)

omit [Algebra ℂ R] in
theorem Assignment.coefficients (z : Assignment q K x y p) (i : J) :
    (twiceTerm i).reverse.eval (Input.value K y) = p i + p i ∧
    (plusTerm i).eval (Input.value K x) = (K - p i) + (K - p i) ∧
    (plusTerm i).reverse.eval (Input.value K y) = (K - p i) + (K - p i) := by
  change K + y (some i) * -K = _ ∧ K + x (some i) = _ ∧ K + y (some i) = _
  rw [z.inverseSign, mul_neg, (z.column _).right, z.sign, two_mul]
  constructor
  · abel
  · constructor <;> abel

structure ComplementDirection (q : EquationSystem c (Option J)) (i : J) (v : ι) where
  a : ι
  b : ι
  u : ι
  t : ι
  first : c.Represents q.input (twiceTerm i) a
  second : c.Represents q.input (plusTerm i) b
  vertical : AxisChange q.frameData 0 2 b 1 2 u
  left : c.Collinear a (c.axis 1) t
  right : c.Collinear u (c.axis 0) t
  line : c.Collinear (c.axis 2) t v
  support : D (c.axis 2) v

variable {g : Frame (P ∘ c.axis) (P (c.axis 2))} {F : Plane (planeAxes g)}

theorem ComplementDirection.pair {i : J} {v : ι} (a : ComplementDirection q i v)
    (h : Representation D d P) (hg : Adapted q.frameData P g)
    (r : c.Coordinates P F) (z : Assignment q (P (c.axis 2)) x y p)
    (e : Plane.Evaluation (planeAxes g) (P ∘ q.input) (Input.value (P (c.axis 2)) x)
      (Input.value (P (c.axis 2)) y)) :
    IsPair (P v) (g.x 0 * p i + g.x 1 * (P (c.axis 2) - p i))
      (p i * g.a 0 + (P (c.axis 2) - p i) * g.a 1) := by
  let f := planeAxes g
  let K := P (c.axis 2)
  let A := p i
  let B := K - A
  have ha := (a.first.realize r h).eval e
  have hb := (a.second.realize r h).eval e
  obtain ⟨h₁, h₂, h₃⟩ := z.coefficients i
  rw [z.twice, h₁] at ha
  rw [h₂, h₃] at hb
  have hA := z.coordinate i
  have hB := f.unit.sub hA
  have hBB := hB.add hB
  have hv : IsPair (P a.u) (f.affine 0 (B + B)) (f.row 0 (B + B)) := by
    have H := a.vertical.pair h hg (Unimodular.affine f.kk hBB hBB)
    simp only [g.xk, g.ka] at H
    rw [Axes.affine, Axes.row, mul_zero, zero_mul, zero_add, zero_add]
    apply H
    rw [Axes.affine, Axes.row, mul_zero, zero_mul, add_zero, add_zero] at hb
    exact hb
  have hl := r.incident h a.left
  have hr := r.incident h a.right
  rw [← r.vertical] at hl
  rw [← r.horizontal] at hr
  have ht := hl.intersection hr F.normalized F.vertical F.horizontal ha hv
    (hA.add hA) hBB (hA.add hA) hBB (r.point h _)
  have ho := omitted_axis h g a.support
  have he := r.origin_pair
  simp only [Axes.affine, Axes.row, mul_zero, zero_mul, zero_add] at he
  exact (r.incident h a.line).double F.normalized he ht hA hB
    (by abel) (r.point h _) ho.1 ho.2

end B0189.Incidence.PlaneConfiguration
