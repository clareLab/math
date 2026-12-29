module

public import B0189.Incidence.ExpressionConfiguration

@[expose] public section

namespace B0189.Incidence.PlaneConfiguration

variable {ι : Type} {D : ι → ι → Prop} {R : Type} [Ring R]
  {d : IdempotentDimension R} {P : ι → R} {c : PlaneConfiguration D}

structure FrameData (c : PlaneConfiguration D) where
  plus : Fin 5 → ι
  squares : ∀ i, i ≠ 2 → Nonempty (SquareConfiguration D (c.axis i) (c.axis 2) (plus i))
  unit : plus 1 = c.unit
  direction : c.Collinear (plus 0) c.unit c.direction
  support : D (c.axis 2) c.direction

def planeAxes (g : Frame (P ∘ c.axis) (P (c.axis 2))) : Axes R (P (c.axis 2)) :=
  g.axes (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)

theorem FrameData.plane (q : c.FrameData) (h : Representation D d P)
    (g : Frame (P ∘ c.axis) (P (c.axis 2)))
    (hp : ∀ i, i ≠ 2 → IsPair (P (q.plus i)) (g.x i + g.x 2) (g.a i + g.a 2)) :
    ∃ F : Plane (planeAxes g), c.Coordinates P F ∧ IsPair (P (q.plus 0))
      ((planeAxes g).affine (P (c.axis 2)) 0) ((planeAxes g).row (P (c.axis 2)) 0) := by
  let K := P (c.axis 2)
  let f := g.axes (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
  have hn : f.Normalized := g.normalized _ _ _
  have hx : f.x * f.a = P (c.axis 0) := g.xa 0
  have hy : f.y * f.b = P (c.axis 1) := g.xa 1
  have hz : f.z * f.c = K := g.xa 2
  have ha : IsPair (P (q.plus 0)) (f.affine K 0) (f.row K 0) := by
    rw [Axes.affine, Axes.row, f.xk, hn.ka, mul_zero, zero_mul, add_zero, add_zero]
    exact hp 0 (by decide)
  have hb : IsPair (P c.unit) (f.affine 0 K) (f.row 0 K) := by
    rw [Axes.affine, Axes.row, f.yk, hn.kb, mul_zero, zero_mul, zero_add, zero_add, ← q.unit]
    exact hp 1 (by decide)
  have hs : f.total = P (c.axis 0) + P (c.axis 1) + P (c.axis 2) := g.total _ _ _
  have hd : f.Incident d (P (q.plus 0)) (P c.unit) (P c.direction) := by
    obtain ⟨hv, n, hu, hn₁, hn₂, hn₃⟩ := q.direction
    obtain ⟨h₁, h₂⟩ := c.support h hv
    obtain ⟨h₃, h₄⟩ := c.support h hu
    rw [← hs] at h₁ h₂ h₃ h₄
    obtain ⟨a, a'⟩ := h.orthogonal _ _ hn₁
    obtain ⟨b, b'⟩ := h.orthogonal _ _ hn₂
    obtain ⟨u, u'⟩ := h.orthogonal _ _ hn₃
    exact ⟨h₁, h₂, P n, ⟨h.point _ _, h₃, h₄⟩, a, b, u, a', b', u'⟩
  have ho := Coordinates.omitted (c := c) (i := 2) h hz f.cz hn.kc f.zk q.support
  have he := hd.direction hn ha hb f.unit f.unit (h.point _ _) ho.1 ho.2
  have hh : IsPair (P (c.axis 0)) f.x f.a := ⟨g.left 0, g.right 0⟩
  have hv : IsPair (P (c.axis 1)) f.y f.b := ⟨g.left 1, g.right 1⟩
  exact ⟨⟨_, _, _, _, hn, hh, hv, he, hb⟩, ⟨hx, hy, hz, rfl, rfl, rfl, rfl⟩, ha⟩

theorem FrameData.exists_plane [Algebra ℂ R] (q : c.FrameData) (h : Representation D d P) :
    ∃ (f : Axes R (P (c.axis 2))) (F : Plane f), c.Coordinates P F ∧
      IsPair (P (q.plus 0)) (f.affine (P (c.axis 2)) 0) (f.row (P (c.axis 2)) 0) := by
  obtain ⟨g, _, _, hp⟩ := h.frame c.axis q.plus 2 c.disjoint q.squares
  exact ⟨_, q.plane h g hp⟩

end B0189.Incidence.PlaneConfiguration
