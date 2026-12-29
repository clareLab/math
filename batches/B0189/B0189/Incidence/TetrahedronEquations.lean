module

public import B0189.Incidence.SquareEquations

@[expose] public section

namespace B0189.Incidence.PlaneConfiguration

open Axes

variable {ι J : Type} {D : ι → ι → Prop} {R : Type} [Ring R] [Algebra ℂ R]
  {K X : R} {c : PlaneConfiguration D} {q : EquationSystem c (Option J)}
  {x y : Option J → R} {P : J → R}

def SumEquation (q : EquationSystem c (Option J)) (a b e : J) : Prop :=
  q.Equation (.add (.add (twiceTerm a) (twiceTerm b)) (twiceTerm e))
    (.add (.variable .one) (.variable .one))

theorem Assignment.sum {a b e : J} (z : Assignment q K x y P) (h : SumEquation q a b e) :
    P a + P b + P e = K := by
  have he := (z.eval _ _ h).1
  change (twiceTerm a).eval _ + (twiceTerm b).eval _ + (twiceTerm e).eval _ = K + K at he
  rw [z.twice, z.twice, z.twice] at he
  apply eq_of_add_self_eq
  rw [← he]
  abel

structure TetrahedronEquations (q : EquationSystem c (Option J)) (t : Fin 4 → J) where
  a : J
  b : J
  e : J
  s : J
  u : J
  v : J
  w : J
  l : J
  m : J
  first : SquareEquations q a b s l
  second : SquareEquations q a e v m
  first_split : Split q u s l
  second_split : Split q w v m
  sum : SumEquation q a b e
  be : ZeroProduct q b e
  eb : ZeroProduct q e b
  first_test : ∀ i, ∃ r h, Nonempty (SquareEquations q (t i) (if secondSign i then u else s) r h)
  second_left : ∀ i, ZeroProduct q (if thirdSign i then w else v) (t i)
  second_right : ∀ i, ZeroProduct q (t i) (if thirdSign i then w else v)

theorem TetrahedronEquations.obstruction {t : Fin 4 → J}
    (a : TetrahedronEquations q t) (z : Assignment q K x y P)
    (d : IdempotentDimension R)
    (left : ∀ b e, d.dim (b * e) ≤ d.dim b) (right : ∀ b e, d.dim (b * e) ≤ d.dim e)
    (f : FourCoordinates R K) (hd : d.dim 1 = 5 * d.dim K) (hk : 0 < d.dim K)
    (Z : Fin 4 → R) (hz : ∀ i, IsPoint d K (Z i))
    (k : Fin 4 → Fin 4) (hki : ∀ i, i ≠ k i)
    (hc : ∀ i j, j ≠ k i → (f.y j -
      (if i = j then (2 : ℂ) • x none - (13 : ℂ) • K else K) * f.y (k i)) * Z i = 0)
    (hr : ∀ i j, j ≠ k i → Z i * (f.x j - f.x (k i) *
      (if i = j then (-2 : ℂ) • x none - K else K)) = 0)
    (hu : ∀ i, (P (t i) * f.y (k i) + (K - P (t i)) * f.p) * Z i = 0)
    (hv : ∀ i, Z i * (f.x (k i) * P (t i) + f.e * (K - P (t i))) = 0)
    (hx : IsPoint d K X) (he : Orthogonal (f.e * f.p) X)
    (ho : ∀ i, Orthogonal X (Z i)) : False := by
  obtain ⟨g⟩ := z.directions f.kk d a.first a.first_split
  obtain ⟨j⟩ := z.directions f.kk d a.second a.second_split
  have hb : (6 : ℂ) • x none = 6 * x none := by
    simpa using Nat.cast_smul_eq_nsmul ℂ 6 (x none) |>.trans (nsmul_eq_mul 6 (x none))
  refine graph_obstruction d left right f hd hk g j
    ⟨z.zero_product a.be, z.zero_product a.eb⟩ (z.sum a.sum) (P ∘ t) Z
    (fun i => z.coordinate _) (fun i => z.idempotent _) ?_ ?_ ?_ hz k hki (x none)
    (z.column _) (z.quadratic.trans hb.symm) hc hr hu hv hx he ho
  · intro i
    obtain ⟨_, _, ⟨sq⟩⟩ := a.first_test i
    simpa only [Function.comp_apply, apply_ite P] using z.dimension f.kk d sq
  · intro i
    obtain ⟨_, _, ⟨sq⟩⟩ := a.first_test i
    have H := (z.split sq.split).1
    rw [apply_ite P] at H
    exact ⟨H.right, H.left⟩
  · intro i
    have l := z.zero_product (a.second_left i)
    have r := z.zero_product (a.second_right i)
    rw [apply_ite P] at l r
    exact ⟨l, r⟩

end B0189.Incidence.PlaneConfiguration
