module

public import B0189.Incidence.PlaneConfiguration

@[expose] public section

namespace B0189.Incidence.PlaneConfiguration

variable {ι J : Type} {D : ι → ι → Prop} {R : Type} [Ring R]
  {d : IdempotentDimension R} {P : ι → R} {K : R} {f : Axes R K}
  {F : Plane f} {c : PlaneConfiguration D} {v : J → ι}

inductive Represents (c : PlaneConfiguration D) (v : J → ι) : Expression J → ι → Prop where
  | input (i : J) : Represents c v (.variable i) (v i)
  | add {a b : Expression J} {A B Y T M : ι} :
    Represents c v a A → Represents c v b B →
    c.Collinear c.direction B Y → D (c.axis 0) Y →
    c.Collinear A (c.axis 1) T → c.Collinear Y (c.axis 0) T →
    c.Collinear c.direction T M → D (c.axis 1) M → Represents c v (.add a b) M
  | mul {a b : Expression J} {A B Y T M : ι} :
    Represents c v a A → Represents c v b B →
    c.Collinear c.direction B Y → D (c.axis 0) Y →
    c.Collinear A c.unit T → D (c.axis 2) T →
    c.Collinear T Y M → D (c.axis 1) M → Represents c v (.mul a b) M

def Equality (c : PlaneConfiguration D) (v : J → ι) (a b : Expression J) : Prop :=
  ∃ A B, c.Represents v a A ∧ c.Represents v b B ∧ c.Collinear A (c.axis 1) B

theorem Represents.realize {a : Expression J} {A : ι} (ha : c.Represents v a A)
    (r : c.Coordinates P F) (h : Representation D d P) :
    F.Represents d (P ∘ v) a (P A) := by
  induction ha with
  | input i => exact .input i
  | @add a b A B Y T M _ _ hy h0 ht ht' hm h1 ia ib =>
    have hY := Coordinates.omitted h r.column f.ax F.normalized.ka f.xk h0
    have hM := Coordinates.omitted h r.row f.by' F.normalized.kb f.yk h1
    exact .add ia ib (r.direction.symm ▸ r.incident h hy) (r.point h Y) hY.1 hY.2
      (r.vertical.symm ▸ r.incident h ht) (r.horizontal.symm ▸ r.incident h ht') (r.point h T)
      (r.direction.symm ▸ r.incident h hm) (r.point h M) hM.1 hM.2
  | @mul a b A B Y T M _ _ hy h0 ht h2 hm h1 ia ib =>
    have hY := Coordinates.omitted h r.column f.ax F.normalized.ka f.xk h0
    have hT := Coordinates.omitted h r.origin f.cz F.normalized.kc f.zk h2
    have hM := Coordinates.omitted h r.row f.by' F.normalized.kb f.yk h1
    exact .mul ia ib (r.direction.symm ▸ r.incident h hy) (r.point h Y) hY.1 hY.2
      (r.unit.symm ▸ r.incident h ht) (r.point h T) hT.1 hT.2
      (r.incident h hm) (r.point h M) hM.1 hM.2

theorem Equality.eval {a b : Expression J} {x y : J → R} (e : c.Equality v a b)
    (r : c.Coordinates P F) (h : Representation D d P)
    (hv : Plane.Evaluation f (P ∘ v) x y) :
    a.eval x = b.eval x ∧ a.reverse.eval y = b.reverse.eval y := by
  obtain ⟨A, B, ha, hb, hi⟩ := e
  apply (ha.realize r h).eq (hb.realize r h) hv
  rw [r.vertical]
  exact r.incident h hi

theorem exists_evaluation [Algebra ℂ R] (r : c.Coordinates P F) (h : Representation D d P)
    (hs : ∀ i, Nonempty (SquareConfiguration D (c.axis 0) (c.axis 2) (v i))) :
    ∃ x y : J → R, Plane.Evaluation f (P ∘ v) x y ∧
      ∀ i, x i * y i = K ∧ y i * x i = K := by
  have hex (i : J) : ∃ A B, IsCoordinate K A ∧ IsCoordinate K B ∧ A * B = K ∧ B * A = K ∧
      IsPair (P (v i)) (f.affine A 0) (f.row B 0) := by
    obtain ⟨q⟩ := hs i
    obtain ⟨X, Y, he⟩ := h.square q
    rw [← r.column, ← r.origin] at he
    exact f.graph F.normalized he
  choose x y hx hy hxy hyx hp using hex
  exact ⟨x, y, ⟨hx, hy, hp⟩, fun i => ⟨hxy i, hyx i⟩⟩

end B0189.Incidence.PlaneConfiguration
