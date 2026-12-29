module

public import B0189.Incidence.Directions

@[expose] public section

namespace B0189.Incidence.PlaneConfiguration

variable {ι : Type} {D : ι → ι → Prop} {R : Type} [Ring R]
  {d : IdempotentDimension R} {P : ι → R} {K A B X Y : R}
  {c : PlaneConfiguration D} {q : c.FrameData}

structure Unimodular (K A B X Y : R) : Prop where
  a : IsCoordinate K A
  b : IsCoordinate K B
  x : IsCoordinate K X
  y : IsCoordinate K Y
  column : ∃ u v, u * A + v * B = K
  row : ∃ u v, X * u + Y * v = K

theorem Unimodular.swap (h : Unimodular K A B X Y) : Unimodular K B A Y X := by
  obtain ⟨u, v, hc⟩ := h.column
  obtain ⟨w, z, hr⟩ := h.row
  exact ⟨h.b, h.a, h.y, h.x, ⟨v, u, by rw [add_comm, hc]⟩, ⟨z, w, by rw [add_comm, hr]⟩⟩

theorem Unimodular.affine (hk : K * K = K) (ha : IsCoordinate K A) (hx : IsCoordinate K X) :
    Unimodular K A K X K :=
  ⟨ha, ⟨hk, hk⟩, hx, ⟨hk, hk⟩, ⟨0, 1, by simp⟩, ⟨0, 1, by simp⟩⟩

theorem Unimodular.complement (hk : K * K = K) (ha : IsCoordinate K A) :
    Unimodular K A (K - A) A (K - A) := by
  have hb := (IsCoordinate.mk hk hk).sub ha
  exact ⟨ha, hb, ha, hb, ⟨1, 1, by simp⟩, ⟨1, 1, by simp⟩⟩

theorem Unimodular.retractions (h : Unimodular K A B X Y) (f : Axes R K) :
    (∃ u, u * (f.x * A + f.y * B) = K) ∧ (∃ v, (X * f.a + Y * f.b) * v = K) := by
  obtain ⟨u, v, hc⟩ := h.column
  obtain ⟨w, z, hr⟩ := h.row
  constructor
  · refine ⟨u * f.a + v * f.b, ?_⟩
    rw [add_mul, mul_assoc, mul_assoc v, mul_add, mul_add f.b,
      ← mul_assoc f.a, ← mul_assoc f.a, ← mul_assoc f.b, ← mul_assoc f.b,
      f.ax, f.ay, f.bx, f.by', h.a.left, h.b.left, zero_mul, zero_mul, add_zero, zero_add, hc]
  · refine ⟨f.x * w + f.y * z, ?_⟩
    rw [mul_add, ← mul_assoc, ← mul_assoc _ f.y, add_mul, add_mul _ _ f.y,
      mul_assoc X, mul_assoc Y, mul_assoc X, mul_assoc Y, f.ax, f.ay, f.bx, f.by',
      h.x.right, h.y.right, mul_zero, mul_zero, add_zero, zero_add, hr]

inductive AxisChange (q : c.FrameData) :
    Fin 5 → Fin 5 → ι → Fin 5 → Fin 5 → ι → Prop where
  | refl (i j v) : AxisChange q i j v i j v
  | first {i j k v w n} : i ≠ j → i ≠ k → j ≠ k → Direction q i k true n →
      c.OnLine i j k v n w → D (c.axis i) w → AxisChange q i j v k j w
  | swap {i j k l v w} : AxisChange q i j v k l w → AxisChange q j i v l k w
  | trans {i j k l m n v w u} : AxisChange q i j v k l w → AxisChange q k l w m n u →
      AxisChange q i j v m n u

theorem AxisChange.pair {i j k l : Fin 5} {v w : ι} (e : AxisChange q i j v k l w)
    (h : Representation D d P) {g : Frame (P ∘ c.axis) (P (c.axis 2))}
    (hg : Adapted q P g) (hu : Unimodular (P (c.axis 2)) A B X Y)
    (hp : IsPair (P v) (g.x i * A + g.x j * B) (X * g.a i + Y * g.a j)) :
    IsPair (P w) (g.x k * A + g.x l * B) (X * g.a k + Y * g.a l) := by
  induction e generalizing A B X Y with
  | refl => exact hp
  | @first i j k v w n hij hik hjk hn hl hw =>
    obtain ⟨⟨u, h₁⟩, ⟨t, h₂⟩⟩ := hu.retractions (g.axes hij hik hjk)
    have hq := hn.pair h hg
    simp [Axes.signed, ← sub_eq_add_neg] at hq
    have ho := omitted_axis h g hw
    exact (on_line h g hij hik hjk hl).transport (g.normalized _ _ _) hp hq hu.a hu.b
      hu.x hu.y h₁ h₂ (h.point _ w) ho.1 ho.2
  | swap _ ih =>
    rw [add_comm, add_comm (X * _)] at hp ⊢
    exact ih hu.swap hp
  | trans _ _ ih ik => exact ik hu (ih hu hp)

end B0189.Incidence.PlaneConfiguration
