module

public import B0189.Incidence.Equations

@[expose] public section

namespace B0189.Incidence

variable {ι R : Type} [Ring R] {K : R} {d : IdempotentDimension R} {f : Axes R K}

inductive Expression (ι : Type) where
  | variable : ι → Expression ι
  | add : Expression ι → Expression ι → Expression ι
  | mul : Expression ι → Expression ι → Expression ι

namespace Expression

def eval (x : ι → R) : Expression ι → R
  | .variable i => x i
  | .add a b => eval x a + eval x b
  | .mul a b => eval x a * eval x b

def reverse : Expression ι → Expression ι
  | .variable i => .variable i
  | .add a b => .add a.reverse b.reverse
  | .mul a b => .mul b.reverse a.reverse

theorem coordinate (x : ι → R) (h : ∀ i, IsCoordinate K (x i)) (a : Expression ι) :
    IsCoordinate K (a.eval x) := by
  induction a with
  | «variable» i => exact h i
  | add a b ha hb => exact ha.add hb
  | mul a b ha hb => exact ha.mul hb

end Expression

structure Plane (f : Axes R K) where
  H : R
  V : R
  D : R
  J : R
  normalized : f.Normalized
  horizontal : IsPair H f.x f.a
  vertical : IsPair V f.y f.b
  direction : IsPair D (f.direction K) (f.rowDirection K)
  unit : IsPair J (f.affine 0 K) (f.row 0 K)

namespace Plane

variable {F : Plane f} {p x y : ι → R} {P Q : R} {a b : Expression ι}

inductive Represents (F : Plane f) (d : IdempotentDimension R) (p : ι → R) :
    Expression ι → R → Prop where
  | input (i : ι) : Represents F d p (.variable i) (p i)
  | add {a b : Expression ι} {A B Y T M : R} :
    Represents F d p a A → Represents F d p b B →
    f.Incident d F.D B Y → IsPoint d K Y → f.a * Y = 0 → Y * f.x = 0 →
    f.Incident d A F.V T → f.Incident d Y F.H T → IsPoint d K T →
    f.Incident d F.D T M → IsPoint d K M → f.b * M = 0 → M * f.y = 0 →
    Represents F d p (.add a b) M
  | mul {a b : Expression ι} {A B Y T M : R} :
    Represents F d p a A → Represents F d p b B →
    f.Incident d F.D B Y → IsPoint d K Y → f.a * Y = 0 → Y * f.x = 0 →
    f.Incident d A F.J T → IsPoint d K T → f.c * T = 0 → T * f.z = 0 →
    f.Incident d T Y M → IsPoint d K M → f.b * M = 0 → M * f.y = 0 →
    Represents F d p (.mul a b) M

structure Evaluation (f : Axes R K) (p x y : ι → R) : Prop where
  column : ∀ i, IsCoordinate K (x i)
  row : ∀ i, IsCoordinate K (y i)
  input : ∀ i, IsPair (p i) (f.affine (x i) 0) (f.row (y i) 0)

theorem Represents.eval (h : F.Represents d p a P) (e : Evaluation f p x y) :
    IsPair P (f.affine (a.eval x) 0) (f.row (a.reverse.eval y) 0) := by
  have hx := Expression.coordinate x e.column
  have hy := Expression.coordinate y e.row
  induction h with
  | input i => exact e.input i
  | @add a b A B Y T M _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 ha hb =>
    have hv := h1.change_axis F.normalized F.direction hb (hx b) (hy b.reverse) h2 h3 h4
    have ht := h5.intersection h6 F.normalized F.vertical F.horizontal ha hv
      (hx a) (hx b) (hy a.reverse) (hy b.reverse) h7
    exact h8.addition F.normalized F.direction ht
      (hx a) (hx b) (hy a.reverse) (hy b.reverse) h9 h10 h11
  | @mul a b A B Y T M _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 ha hb =>
    have hv := h1.change_axis F.normalized F.direction hb (hx b) (hy b.reverse) h2 h3 h4
    have ht := h5.direction F.normalized ha F.unit (hx a) (hy a.reverse) h6 h7 h8
    exact h9.multiplication F.normalized ht hv
      (hx a) (hx b) (hy a.reverse) (hy b.reverse) h10 h11 h12

theorem Represents.eq (h : F.Represents d p a P) (k : F.Represents d p b Q)
    (e : Evaluation f p x y) (hi : f.Incident d P F.V Q) :
    a.eval x = b.eval x ∧ a.reverse.eval y = b.reverse.eval y :=
  hi.eq F.normalized F.vertical (h.eval e) (k.eval e)
    (a.coordinate x e.column) (b.coordinate x e.column)
    (a.reverse.coordinate y e.row) (b.reverse.coordinate y e.row)

end Plane

end B0189.Incidence
