module

public import B0189.Incidence.QuadraticCoefficient

@[expose] public section

namespace B0189.Incidence.PlaneConfiguration

variable {ι J : Type} {D : ι → ι → Prop} {R : Type} [Ring R]
  {c : PlaneConfiguration D} {q : EquationSystem c (Option J)}
  {d : IdempotentDimension R} {P : ι → R} {g : Frame (P ∘ c.axis) (P (c.axis 2))}
  {F : Plane (planeAxes g)} {p : J → R} {x y : Option J → R}

structure Neighbour (c : PlaneConfiguration D) (i j : Fin 5) (v w : ι) where
  third : Fin 5
  ij : i ≠ j
  first : i ≠ third
  second : j ≠ third
  point : ι
  support : c.OnAxes {i, j} point
  input : D point v
  output : D point w

theorem Neighbour.equations {i j : Fin 5} {v w : ι} {A B : R}
    (n : c.Neighbour i j v w) (h : Representation D d P)
    (ha : IsCoordinate (P (c.axis 2)) A) (hb : IsCoordinate (P (c.axis 2)) B)
    (hv : IsPair (P v) (g.x i * A + g.x j) (B * g.a i + g.a j)) :
    (g.a i - A * g.a j) * P w = 0 ∧ P w * (g.x i - g.x j * B) = 0 := by
  obtain ⟨hl, hr⟩ := on_pair h g n.ij n.support
  have H := h.orthogonal _ _ n.input
  have e := (g.axes n.ij n.first n.second).orthogonal (g.normalized _ _ _) ha hb
    (h.point _ _) hv hl hr H.left H.right
  have he : (g.a i - A * g.a j) * P n.point = g.a i - A * g.a j := e.row
  have hf : P n.point * (g.x i - g.x j * B) = g.x i - g.x j * B := e.column
  obtain ⟨hu, ht⟩ := h.orthogonal _ _ n.output
  exact ⟨by rw [← he, mul_assoc, hu, mul_zero], by rw [← hf, ← mul_assoc, ht, zero_mul]⟩

variable [Algebra ℂ R]

theorem quadratic_pair {u v : ι} {i j : Fin 5}
    (a : c.Represents q.input (quadraticCoefficient J) u)
    (t : AxisChange q.frameData 0 2 u i j v)
    (h : Representation D d P) (hg : Adapted q.frameData P g)
    (r : c.Coordinates P F) (z : Assignment q (P (c.axis 2)) x y p)
    (e : Plane.Evaluation (planeAxes g) (P ∘ q.input) (Input.value (P (c.axis 2)) x)
      (Input.value (P (c.axis 2)) y)) :
    let A := (2 : ℂ) • x none - (13 : ℂ) • P (c.axis 2)
    let B := (-2 : ℂ) • x none - P (c.axis 2)
    IsCoordinate (P (c.axis 2)) A ∧ IsCoordinate (P (c.axis 2)) B ∧
      IsPair (P v) (g.x i * A + g.x j) (B * g.a i + g.a j) := by
  have ha := (quadraticCoefficient J).coordinate _ e.column
  have hb := (quadraticCoefficient J).reverse.coordinate _ e.row
  have hp := (a.realize r h).eval e
  have H := t.pair h hg (Unimodular.affine (h.idempotent _) ha hb)
  simp only [g.xk, g.ka] at H
  rw [Axes.affine, Axes.row, mul_zero, zero_mul, add_zero, add_zero] at hp
  have he := H hp
  rw [z.coefficient.1, z.coefficient.2] at he
  rw [z.coefficient.1] at ha
  rw [z.coefficient.2] at hb
  exact ⟨ha, hb, he⟩

theorem complementary_neighbour {i : J} {j : Fin 5} {u v w : ι}
    (a : ComplementDirection q i u)
    (t : AxisChange q.frameData 0 1 u j 4 v) (hv : D v w)
    (h : Representation D d P) (hg : Adapted q.frameData P g)
    (r : c.Coordinates P F) (z : Assignment q (P (c.axis 2)) x y p)
    (e : Plane.Evaluation (planeAxes g) (P ∘ q.input) (Input.value (P (c.axis 2)) x)
      (Input.value (P (c.axis 2)) y)) :
    (p i * g.a j + (P (c.axis 2) - p i) * g.a 4) * P w = 0 ∧
    P w * (g.x j * p i + g.x 4 * (P (c.axis 2) - p i)) = 0 := by
  have H := t.pair h hg (Unimodular.complement (h.idempotent _) (z.coordinate i))
    (a.pair h hg r z e)
  obtain ⟨hl, hr⟩ := h.orthogonal _ _ hv
  exact ⟨by rw [← H.row, mul_assoc, hl, mul_zero], by rw [← H.column, ← mul_assoc, hr, zero_mul]⟩

end B0189.Incidence.PlaneConfiguration
