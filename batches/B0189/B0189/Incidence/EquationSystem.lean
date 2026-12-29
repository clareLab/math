module

public import B0189.Incidence.Constants

@[expose] public section

namespace B0189.Incidence.PlaneConfiguration

variable {ι J : Type} {D : ι → ι → Prop} {R : Type} [Ring R]
  {d : IdempotentDimension R} {P : ι → R} {K : R} {c : PlaneConfiguration D}

abbrev Term (J : Type) := Expression (Input J)

structure EquationSystem (c : PlaneConfiguration D) (J : Type) where
  frameData : c.FrameData
  negative : ι
  supported : c.Supported negative
  vertical : D (c.axis 1) negative
  opposite : D negative (frameData.plus 0)
  vertex : J → ι
  squares : ∀ i, Nonempty (SquareConfiguration D (c.axis 0) (c.axis 2) (vertex i))

namespace EquationSystem

variable (q : EquationSystem c J)

def input : Input J → ι := Input.vertex q.frameData q.negative q.vertex

def Equation (a b : Term J) : Prop := c.Equality q.input a b

structure Solution (K : R) (x y : J → R) : Prop where
  column : ∀ i, IsCoordinate K (x i)
  row : ∀ i, IsCoordinate K (y i)
  inverse : ∀ i, x i * y i = K ∧ y i * x i = K
  eval : ∀ a b, q.Equation a b → a.eval (Input.value K x) = b.eval (Input.value K x) ∧
    a.reverse.eval (Input.value K y) = b.reverse.eval (Input.value K y)

theorem exists_solution [Algebra ℂ R] (h : Representation D d P) :
    ∃ (f : Axes R (P (c.axis 2))) (F : Plane f) (x y : J → R),
      c.Coordinates P F ∧ q.Solution (P (c.axis 2)) x y ∧
      Plane.Evaluation f (P ∘ q.input) (Input.value (P (c.axis 2)) x)
        (Input.value (P (c.axis 2)) y) := by
  obtain ⟨f, F, r, hw⟩ := q.frameData.exists_plane h
  obtain ⟨x, y, e, hi⟩ := exists_evaluation r h q.squares
  have he := evaluation_constants r h q.frameData hw q.supported q.vertical q.opposite e
  exact ⟨f, F, x, y, r, ⟨e.column, e.row, hi, fun _ _ ht => Equality.eval ht r h he⟩, he⟩

end EquationSystem

def variableTerm (i : J) : Term J := .variable (.variable i)

def constantTerm (n : ℕ) (u : Term J) : Term J :=
  match n with
  | 0 => .variable .zero
  | 1 => u
  | n + 2 => .add u (constantTerm (n + 1) u)

theorem constantTerm_eval (u : Term J) (x : J → R) (K : R) (n : ℕ) :
    (constantTerm n u).eval (Input.value K x) = (n : R) * u.eval (Input.value K x) := by
  induction n with
  | zero => simp [constantTerm, Expression.eval, Input.value]
  | succ n ih =>
    cases n with
    | zero => simp [constantTerm]
    | succ n =>
      rw [constantTerm, Expression.eval, ih, Nat.cast_succ (n + 1), add_mul, one_mul, add_comm]

namespace EquationSystem.Solution

variable {q : EquationSystem c J} {x y : J → R} (h : q.Solution K x y)

include h

theorem involution (i : J)
    (e : q.Equation (.mul (variableTerm i) (variableTerm i)) (.variable .one)) :
    x i * x i = K ∧ y i = x i := by
  have he : x i * x i = K := (h.eval _ _ e).1
  exact ⟨he, (h.column i).inverse_eq (h.row i) (h.inverse i).1 he⟩

theorem quadratic (i : J)
    (e : q.Equation (.add (.mul (variableTerm i) (variableTerm i)) (.variable .one))
      (.mul (constantTerm 6 (.variable .one)) (variableTerm i))) :
    x i * x i + K = 6 * x i ∧ y i = 6 * K - x i := by
  have he := (h.eval _ _ e).1
  simp only [Expression.eval, constantTerm_eval] at he
  change x i * x i + K = (↑(6 : ℕ) * K) * x i at he
  rw [mul_assoc, (h.column i).left] at he
  norm_num at he
  exact ⟨he, (h.column i).inverse_quadratic (h.row i) (h.inverse i).1 he⟩

end EquationSystem.Solution

end B0189.Incidence.PlaneConfiguration
