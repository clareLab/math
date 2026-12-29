module

public import B0189.Incidence.AxisSupport

@[expose] public section

namespace B0189.Incidence.PlaneConfiguration

variable {ι : Type} {D : ι → ι → Prop} {R : Type} [Ring R]
  {d : IdempotentDimension R} {P : ι → R} {c : PlaneConfiguration D}

inductive Direction (q : c.FrameData) : Fin 5 → Fin 5 → Bool → ι → Prop where
  | base (i) : i ≠ 2 → Direction q i 2 false (q.plus i)
  | reverse {i j b v} : Direction q i j b v → Direction q j i b v
  | minus {i j k v w} : i ≠ j → i ≠ k → j ≠ k → Direction q i j false v →
    c.OnAxes {i, j} w → D v w → Direction q i j true w
  | plus {i j k v w} : i ≠ j → i ≠ k → j ≠ k → Direction q i j true v →
    c.OnAxes {i, j} w → D v w → Direction q i j false w
  | line {i j v} : i ≠ j → i ≠ 2 → j ≠ 2 → c.OnLine i j 2 (q.plus i) (q.plus j) v →
    D (c.axis 2) v → Direction q i j true v

def Adapted (q : c.FrameData) (P : ι → R) (g : Frame (P ∘ c.axis) (P (c.axis 2))) :=
  ∀ i, i ≠ 2 → IsPair (P (q.plus i)) (g.x i + g.x 2) (g.a i + g.a 2)

theorem Direction.pair {q : c.FrameData} {i j : Fin 5} {b : Bool} {v : ι}
    (e : Direction q i j b v) (h : Representation D d P)
    {g : Frame (P ∘ c.axis) (P (c.axis 2))} (hg : Adapted q P g) :
    IsPair (P v) (g.x i + Axes.signed b (g.x j)) (g.a i + Axes.signed b (g.a j)) := by
  induction e with
  | base i hi => exact hg i hi
  | @reverse i j b v _ ih =>
    cases b
    · simpa [Axes.signed, add_comm] using ih
    · simp [Axes.signed, ← sub_eq_add_neg] at ih ⊢
      rw [← neg_sub (g.x i), ← neg_sub (g.a i)]
      exact ⟨by rw [mul_neg, ih.column], by rw [neg_mul, ih.row]⟩
  | @minus i j k v w hij hik hjk _ hw hv ih =>
    obtain ⟨hl, hr⟩ := on_pair h g hij hw
    have H := h.orthogonal _ _ hv
    have hp := (g.axes hij hik hjk).negative (g.normalized _ _ _) (h.point _ w)
      ih hl hr H.right H.left
    simpa [Axes.signed, sub_eq_add_neg, Frame.axes] using hp
  | @plus i j k v w hij hik hjk _ hw hv ih =>
    obtain ⟨hl, hr⟩ := on_pair h g hij hw
    have H := h.orthogonal _ _ hv
    simp [Axes.signed, ← sub_eq_add_neg] at ih
    exact (g.axes hij hik hjk).positive (g.normalized _ _ _) (h.point _ w)
      ih hl hr H.right H.left
  | @line i j v hij hi hj hl hv =>
    let f := g.axes hij hi hj
    have hn : f.Normalized := g.normalized _ _ _
    let K := P (c.axis 2)
    have h1 : IsPair (P (q.plus i)) (f.affine K 0) (f.row K 0) := by
      rw [Axes.affine, Axes.row, f.xk, hn.ka, mul_zero, zero_mul, add_zero, add_zero]
      exact hg i hi
    have h2 : IsPair (P (q.plus j)) (f.affine 0 K) (f.row 0 K) := by
      rw [Axes.affine, Axes.row, f.yk, hn.kb, mul_zero, zero_mul, zero_add, zero_add]
      exact hg j hj
    obtain ⟨ha, hb⟩ := omitted_axis h g hv
    have H := (on_line h g hij hi hj hl).direction hn h1 h2 f.unit f.unit (h.point _ v) ha hb
    change IsPair _ (f.direction K) (f.rowDirection K) at H
    rw [Axes.direction, Axes.rowDirection, f.xk, hn.ka] at H
    simpa [Axes.signed, sub_eq_add_neg, f, Frame.axes] using H

end B0189.Incidence.PlaneConfiguration
