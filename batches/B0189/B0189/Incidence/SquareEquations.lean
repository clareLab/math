module

public import B0189.Incidence.SignEquations

@[expose] public section

namespace B0189.Incidence.PlaneConfiguration

variable {ι J : Type} {D : ι → ι → Prop} {R : Type} [Ring R]
  {K : R} {c : PlaneConfiguration D} {q : EquationSystem c (Option J)}
  {x y : Option J → R} {P : J → R}

def triple (a b e : J) : Term (Option J) :=
  .mul (.mul (signTerm a) (signTerm b)) (signTerm e)

def Commutation (q : EquationSystem c (Option J)) (i j : J) : Prop :=
  q.Equation (.mul (signTerm i) (signTerm j)) (.mul (signTerm j) (signTerm i))

structure SquareEquations (q : EquationSystem c (Option J)) (p a e l : J) where
  b : J
  c' : J
  d : J
  f : J
  g : J
  h : J
  i : J
  split : Split q p a l
  first : q.Equation (triple a b c') (.variable .one)
  second : q.Equation (triple d e f) (.variable .one)
  third : q.Equation (triple g h i) (.variable .one)
  col₁ : q.Equation (triple a d g) (.variable .one)
  col₂ : q.Equation (triple b e h) (.variable .one)
  col₃ : q.Equation (triple c' f i) (signTerm l)
  comm₁ : Commutation q a d
  comm₂ : Commutation q b e
  comm₃ : Commutation q c' f
  support : Commutation q l d
  outside : q.Equation (.mul (.add (.variable .one) (signTerm l)) (signTerm e))
    (.add (.variable .one) (signTerm l))
  central : Commutation q l e

namespace Assignment

variable (z : Assignment q K x y P) {p a e l : J}

include z

theorem commute {i j : J} (h : Commutation q i j) :
    x (some i) * x (some j) = x (some j) * x (some i) :=
  (z.eval _ _ h).1

theorem product {i j k : J} (h : q.Equation (triple i j k) (.variable .one)) :
    x (some i) * x (some j) * x (some k) = K :=
  (z.eval _ _ h).1

theorem conditional [Algebra ℂ R] (hk : K * K = K) (s : SquareEquations q p a e l) :
    ConditionalSquare K (P p) (P a) (x (some s.b)) (x (some s.c')) (x (some s.d))
      (x (some e)) (x (some s.f)) (x (some s.g)) (x (some s.h)) (x (some s.i)) := by
  have ha := z.sign a
  have hl := z.sign l
  rw [← (z.split s.split).2] at hl
  refine ⟨hk, z.coordinate _, z.coordinate _, z.column _, z.column _, z.column _, z.column _,
    z.column _, z.column _, z.column _, z.column _, ?_, z.product s.second, z.product s.third,
    ?_, z.product s.col₂, ?_, ?_, z.commute s.comm₂, z.commute s.comm₃, ?_, ?_, ?_,
    z.square _, z.square _, z.square _, z.square _, z.square _, z.square _, z.square _,
    z.square _⟩
  · rw [← ha]
    exact z.product s.first
  · rw [← ha]
    exact z.product s.col₁
  · rw [← hl]
    exact (z.eval _ _ s.col₃).1
  · rw [← ha]
    exact z.commute s.comm₁
  · rw [← hl]
    exact z.commute s.support
  · rw [← hl]
    exact (z.eval _ _ s.outside).1
  · rw [← hl]
    exact z.commute s.central

theorem pair [Algebra ℂ R] (hk : K * K = K) (d : IdempotentDimension R)
    (s : SquareEquations q p a e l) :
    Nonempty (GraphPair d (P p) (P a) (P e) (P p + P a - P e)) := by
  have ho := (z.split s.split).1
  exact (z.conditional hk s).graphPair d (z.idempotent _) (z.idempotent _) ho.left ho.right
    (by rw [z.sign, sub_sub_cancel, two_mul])

theorem dimension [Algebra ℂ R] (hk : K * K = K) (d : IdempotentDimension R)
    (s : SquareEquations q p a e l) : d.dim (P p) = d.dim (P a) := by
  obtain ⟨f⟩ := z.pair hk d s
  exact f.dim

theorem directions [Algebra ℂ R] (hk : K * K = K) (d : IdempotentDimension R)
    (s : SquareEquations q p a e l) {u : J} (h : Split q u e l) :
    Nonempty (GraphPair d (P p) (P a) (P e) (P u)) := by
  have he : P p + P a - P e = P u := by
    rw [(z.split s.split).2, ← (z.split h).2, add_sub_cancel_right]
  rw [← he]
  exact z.pair hk d s

end Assignment

end B0189.Incidence.PlaneConfiguration
