module

public import B0189.Incidence.EquationSystem

@[expose] public section

namespace B0189.Incidence.PlaneConfiguration

variable {ι J : Type} {D : ι → ι → Prop} {R : Type} [Ring R]
  {K : R} {c : PlaneConfiguration D} {q : EquationSystem c (Option J)}
  {x y : Option J → R} {P : J → R}

def signTerm (i : J) : Term (Option J) := variableTerm (some i)

def twiceTerm (i : J) : Term (Option J) :=
  .add (.variable .one) (.mul (.variable .negOne) (signTerm i))

structure SignEquations (q : EquationSystem c (Option J)) : Prop where
  involution : ∀ i : J, q.Equation (.mul (signTerm i) (signTerm i)) (.variable .one)
  quadratic : q.Equation (.add (.mul (variableTerm none) (variableTerm none)) (.variable .one))
    (.mul (constantTerm 6 (.variable .one)) (variableTerm none))

structure Assignment (q : EquationSystem c (Option J)) (K : R) (x y : Option J → R)
    (P : J → R) : Prop extends q.Solution K x y where
  coordinate : ∀ i, IsCoordinate K (P i)
  idempotent : ∀ i, P i * P i = P i
  sign : ∀ i, x (some i) = K - 2 * P i
  inverseSign : ∀ i, y (some i) = x (some i)
  square : ∀ i, x (some i) * x (some i) = K
  quadratic : x none * x none + K = 6 * x none
  inverseQuadratic : y none = 6 * K - x none

theorem SignEquations.assignment [Algebra ℂ R] (e : SignEquations q)
    (h : q.Solution K x y) (hk : K * K = K) : ∃ P, Assignment q K x y P := by
  have ht (i : J) := h.involution (some i) (e.involution i)
  have he (i : J) := exists_idempotent hk (h.column (some i)) (ht i).1
  choose P hp hi hs using he
  obtain ⟨hu, hv⟩ := h.quadratic none e.quadratic
  exact ⟨P, h, hp, hi, hs, fun i => (ht i).2, fun i => (ht i).1, hu, hv⟩

def ZeroProduct (q : EquationSystem c (Option J)) (i j : J) : Prop :=
  q.Equation (.mul (twiceTerm i) (twiceTerm j)) (.variable .zero)

structure Split (q : EquationSystem c (Option J)) (i j k : J) : Prop where
  left : ZeroProduct q i j
  right : ZeroProduct q j i
  sum : q.Equation (.add (twiceTerm i) (twiceTerm j)) (twiceTerm k)

namespace Assignment

variable (h : Assignment q K x y P)

include h

theorem twice (i : J) :
    (twiceTerm i).eval (Input.value K x) = P i + P i := by
  change K + -K * x (some i) = _
  rw [neg_mul, (h.column _).left, h.sign, ← sub_eq_add_neg, sub_sub_cancel, two_mul]

theorem zero_product [Algebra ℂ R] {i j : J} (e : ZeroProduct q i j) :
    P i * P j = 0 := by
  have he := (h.eval _ _ e).1
  change (twiceTerm i).eval _ * (twiceTerm j).eval _ = 0 at he
  rw [h.twice, h.twice, add_mul, mul_add] at he
  apply eq_of_add_self_eq
  apply eq_of_add_self_eq
  rw [he, add_zero, add_zero]

theorem split [Algebra ℂ R] {i j k : J} (e : Split q i j k) :
    Orthogonal (P i) (P j) ∧ P i + P j = P k := by
  refine ⟨⟨h.zero_product e.left, h.zero_product e.right⟩, ?_⟩
  have he := (h.eval _ _ e.sum).1
  rw [Expression.eval, h.twice, h.twice, h.twice] at he
  apply eq_of_add_self_eq
  rw [add_add_add_comm, he]

end Assignment

end B0189.Incidence.PlaneConfiguration
