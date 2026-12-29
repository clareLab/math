module

public import B0189.Incidence.SquareConfiguration

@[expose] public section

namespace B0189.Incidence

variable {ι : Type} {D : ι → ι → Prop} {R : Type} [Ring R]
  {d : IdempotentDimension R} {P : ι → R} {K : R} {f : Axes R K}

structure PlaneConfiguration (D : ι → ι → Prop) where
  axis : Fin 5 → ι
  disjoint : ∀ i j, i ≠ j → D (axis i) (axis j)
  direction : ι
  unit : ι

namespace PlaneConfiguration

variable (c : PlaneConfiguration D)

def Supported (v : ι) : Prop := D (c.axis 3) v ∧ D (c.axis 4) v

def Collinear (a b v : ι) : Prop :=
  c.Supported v ∧ ∃ n, c.Supported n ∧ D n a ∧ D n b ∧ D n v

theorem total (h : Representation D d P) :
    P (c.axis 0) + P (c.axis 1) + P (c.axis 2) + P (c.axis 3) + P (c.axis 4) = 1 := by
  obtain ⟨hs, he⟩ := d.sum Finset.univ (fun i => P (c.axis i))
    (fun _ => h.idempotent _) (fun i j e => (h.orthogonal _ _ (c.disjoint i j e)).left)
  have ht := d.eq_one hs (by simp [he, h.unit, h.dimension])
  simpa [Fin.sum_univ_succ, add_assoc] using ht

theorem support (h : Representation D d P) {v : ι} (hv : c.Supported v) :
    let T := P (c.axis 0) + P (c.axis 1) + P (c.axis 2)
    T * P v = P v ∧ P v * T = P v := by
  have ha := h.orthogonal _ _ hv.1
  have hb := h.orthogonal _ _ hv.2
  have he := c.total h
  constructor
  · have H := congrArg (· * P v) he
    rwa [add_mul, add_mul, ha.left, hb.left, add_zero, add_zero, one_mul] at H
  · have H := congrArg (P v * ·) he
    rwa [mul_add, mul_add, ha.right, hb.right, add_zero, add_zero, mul_one] at H

structure Coordinates (P : ι → R) {K : R} {f : Axes R K} (F : Plane f) : Prop where
  column : f.x * f.a = P (c.axis 0)
  row : f.y * f.b = P (c.axis 1)
  origin : f.z * f.c = P (c.axis 2)
  horizontal : F.H = P (c.axis 0)
  vertical : F.V = P (c.axis 1)
  direction : F.D = P c.direction
  unit : F.J = P c.unit

namespace Coordinates

variable {c : PlaneConfiguration D} {F : Plane f}
  (r : c.Coordinates P F) (h : Representation D d P)

include r h

theorem point (v : ι) : IsPoint d K (P v) := by
  have hx : f.x * f.a * f.x = f.x := by rw [mul_assoc, f.ax, f.xk]
  have he := d.cyclic hx
  rw [r.column, h.unit, f.ax] at he
  exact ⟨h.idempotent v, (h.unit v).trans he⟩

theorem incident {a b v : ι} (hc : c.Collinear a b v) :
    f.Incident d (P a) (P b) (P v) := by
  obtain ⟨hv, n, hn, ha, hb, he⟩ := hc
  have ht : f.total = P (c.axis 0) + P (c.axis 1) + P (c.axis 2) := by
    rw [Axes.total, r.column, r.row, r.origin]
  have hs := c.support h hv
  have hk := c.support h hn
  obtain ⟨al, ar⟩ := h.orthogonal _ _ ha
  obtain ⟨bl, br⟩ := h.orthogonal _ _ hb
  obtain ⟨vl, vr⟩ := h.orthogonal _ _ he
  exact ⟨by rw [ht]; exact hs.1, by rw [ht]; exact hs.2, P n,
    ⟨r.point h n, by rw [ht]; exact hk.1, by rw [ht]; exact hk.2⟩, al, bl, vl, ar, br, vr⟩

omit r in
theorem omitted {v : ι} {a x : R} {i : Fin 5} (he : x * a = P (c.axis i))
    (ha : a * x = K) (hk : K * a = a) (hx : x * K = x) (hv : D (c.axis i) v) :
    a * P v = 0 ∧ P v * x = 0 := by
  obtain ⟨hl, hr⟩ := h.orthogonal _ _ hv
  rw [← he] at hl hr
  constructor
  · have H := congrArg (a * ·) hl
    rwa [← mul_assoc, ← mul_assoc, ha, hk, mul_zero] at H
  · have H := congrArg (· * x) hr
    rwa [mul_assoc, mul_assoc x, ha, hx, zero_mul] at H

end Coordinates

end PlaneConfiguration

end B0189.Incidence
