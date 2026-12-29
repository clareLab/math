module

public import B0189.Incidence.ComplementDirection

@[expose] public section

namespace B0189.Incidence.PlaneConfiguration

variable {ι J : Type} {D : ι → ι → Prop} {R : Type} [Ring R]
  {c : PlaneConfiguration D} {q : EquationSystem c (Option J)}
  {K : R} {p : J → R} {x y : Option J → R}

theorem reverse_constantTerm (u : Term J) (x : J → R) (K : R) (n : ℕ) :
    (constantTerm n u).reverse.eval (Input.value K x) =
      (n : R) * u.reverse.eval (Input.value K x) := by
  induction n with
  | zero => simp [constantTerm, Expression.reverse, Expression.eval, Input.value]
  | succ n ih =>
    cases n with
    | zero => simp [constantTerm]
    | succ n =>
      rw [constantTerm, Expression.reverse, Expression.eval, ih, Nat.cast_succ (n + 1),
        add_mul, one_mul, add_comm]

def quadraticCoefficient (J : Type) : Term (Option J) :=
  .add (.mul (constantTerm 2 (.variable .one)) (variableTerm none))
    (constantTerm 13 (.variable .negOne))

variable [Algebra ℂ R]

theorem Assignment.coefficient (z : Assignment q K x y p) :
    (quadraticCoefficient J).eval (Input.value K x) = (2 : ℂ) • x none - (13 : ℂ) • K ∧
    (quadraticCoefficient J).reverse.eval (Input.value K y) = (-2 : ℂ) • x none - K := by
  have he (n : ℕ) (u : R) : (n : R) * u = (n : ℂ) • u := by
    rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
  constructor
  · rw [quadraticCoefficient, Expression.eval, Expression.eval, constantTerm_eval,
      constantTerm_eval]
    change (↑(2 : ℕ) * K) * x none + ↑(13 : ℕ) * -K = _
    rw [mul_assoc, (z.column _).left, he, he]
    norm_num
    module
  · change ((variableTerm none).reverse.eval (Input.value K y) *
      (constantTerm 2 (.variable .one)).reverse.eval (Input.value K y) +
      (constantTerm 13 (.variable .negOne)).reverse.eval (Input.value K y)) = _
    rw [reverse_constantTerm, reverse_constantTerm]
    change y none * (↑(2 : ℕ) * K) + ↑(13 : ℕ) * -K = _
    rw [he, he, mul_smul_comm, (z.row _).right, z.inverseQuadratic]
    have h6 : (6 : R) * K = (6 : ℂ) • K := by simpa using he 6 K
    rw [h6]
    norm_num
    module

end B0189.Incidence.PlaneConfiguration
