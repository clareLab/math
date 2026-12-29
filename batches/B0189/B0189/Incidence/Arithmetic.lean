module

public import B0189.Incidence.Affine

@[expose] public section

namespace B0189.Incidence.Axes

variable {R : Type} [Ring R] {K X Y W P : R} {d : IdempotentDimension R} (f : Axes R K)

theorem vertical (hx : IsCoordinate K X)
    (h : f.Collinear d (f.affine X 0) f.y P) : f.a * P = X * (f.c * P) := by
  obtain ⟨u, v, he⟩ := h.span (f.affine_mul hx (.zero _)) f.yk f.third_affine
    f.by' (f.second_affine (.zero _)) f.total_affine f.total_y
  rw [← he, mul_add, mul_add f.c, ← mul_assoc f.a, ← mul_assoc f.a,
    ← mul_assoc f.c, ← mul_assoc f.c, f.ay, f.cy, f.first_affine hx, f.third_affine,
    zero_mul, add_zero, add_zero, ← mul_assoc, hx.right]

theorem horizontal (hy : IsCoordinate K Y)
    (h : f.Collinear d (f.affine 0 Y) f.x P) : f.b * P = Y * (f.c * P) := by
  obtain ⟨u, v, he⟩ := h.span (f.affine_mul (.zero _) hy) f.xk f.third_affine
    f.ax (f.first_affine (.zero _)) f.total_affine f.total_x
  rw [← he, mul_add, mul_add f.c, ← mul_assoc f.b, ← mul_assoc f.b,
    ← mul_assoc f.c, ← mul_assoc f.c, f.bx, f.cx, f.second_affine hy, f.third_affine,
    zero_mul, add_zero, add_zero, ← mul_assoc, hy.right]

theorem intersection (hx : IsCoordinate K X) (hy : IsCoordinate K Y) (hp : IsPoint d K P)
    (h : f.Collinear d (f.affine X 0) f.y P) (k : f.Collinear d (f.affine 0 Y) f.x P) :
    P * f.affine X Y = f.affine X Y :=
  f.contains_affine hp h.support hx hy (f.vertical hx h) (f.horizontal hy k)

theorem eq_of_collinear (hx : IsCoordinate K X) (hy : IsCoordinate K Y)
    (h : f.Collinear d (f.affine X 0) f.y P)
    (hp : P * f.affine Y 0 = f.affine Y 0) : X = Y := by
  have he := congrArg (fun a => a * f.affine Y 0) (f.vertical hx h)
  rw [mul_assoc, mul_assoc X, mul_assoc f.c, hp, f.first_affine hy, f.third_affine,
    hx.right] at he
  exact he.symm

theorem direction_of_collinear (hx : IsCoordinate K X) (hp : IsPoint d K P)
    (h : f.Collinear d (f.affine X 0) (f.affine 0 K) P) (hc : f.c * P = 0) :
    P * f.direction X = f.direction X := by
  obtain ⟨u, v, he⟩ := h.span (f.affine_mul hx (.zero _)) (f.affine_mul (.zero _) f.unit)
    f.third_affine (f.second_affine f.unit) (f.second_affine (.zero _))
    f.total_affine f.total_affine
  rw [← he, mul_add, ← mul_assoc, ← mul_assoc, f.third_affine, f.third_affine] at hc
  have hv : f.y * v = -(f.y * u) := by
    have hh := congrArg (fun a => f.y * a) hc
    rw [mul_add, ← mul_assoc, ← mul_assoc, f.yk, mul_zero, add_comm] at hh
    exact eq_neg_iff_add_eq_zero.mpr hh
  have hz : f.z * u + f.z * v = 0 := by
    have hh := congrArg (fun a => f.z * a) hc
    rwa [mul_add, ← mul_assoc, ← mul_assoc, f.zk, mul_zero] at hh
  apply hp.contains (f.direction_mul hx) (U := -f.b) (by rw [neg_mul, f.second_direction, neg_neg])
  refine ⟨u, ?_⟩
  simp only [← he, affine, direction, mul_zero, zero_add, add_zero, f.yk, add_mul, sub_mul, hv]
  rw [eq_neg_iff_add_eq_zero.mpr hz]
  abel

theorem line_direction (hx : IsCoordinate K X) (hy : IsCoordinate K Y)
    (hw : IsCoordinate K W) (h : f.Collinear d (f.direction W) (f.affine X Y) P) :
    f.a * P + W * (f.b * P) = (X + W * Y) * (f.c * P) := by
  obtain ⟨v, u, he⟩ := h.span (f.direction_mul hw) (f.affine_mul hx hy)
    (U := -f.b) (by rw [neg_mul, f.second_direction, neg_neg]) f.third_affine
    f.third_direction f.total_direction f.total_affine
  rw [← he, mul_add f.a, mul_add f.b, mul_add f.c,
    ← mul_assoc f.a, ← mul_assoc f.a, ← mul_assoc f.b, ← mul_assoc f.b,
    ← mul_assoc f.c, ← mul_assoc f.c, f.first_direction hw, f.second_direction,
    f.third_direction, f.first_affine hx, f.second_affine hy, f.third_affine, zero_mul,
    zero_add, ← mul_assoc (X + W * Y), (hx.add (hw.mul hy)).right, add_mul,
    mul_add W, neg_mul, mul_neg, ← mul_assoc W K, hw.right, mul_assoc W Y]
  abel

theorem affine_combination (hx : IsCoordinate K X) (hy : IsCoordinate K Y)
    (hw : IsCoordinate K W) (hp : IsPoint d K P)
    (h : f.Collinear d (f.direction W) (f.affine X Y) P) (hb : f.b * P = 0) :
    P * f.affine (X + W * Y) 0 = f.affine (X + W * Y) 0 := by
  have ha := f.line_direction hx hy hw h
  rw [hb, mul_zero, add_zero] at ha
  exact f.contains_affine hp h.support (hx.add (hw.mul hy)) (.zero _) ha
    (by rw [hb, zero_mul])

theorem addition (hx : IsCoordinate K X) (hy : IsCoordinate K Y) (hp : IsPoint d K P)
    (h : f.Collinear d (f.direction K) (f.affine X Y) P) (hb : f.b * P = 0) :
    P * f.affine (X + Y) 0 = f.affine (X + Y) 0 := by
  simpa only [hy.left] using f.affine_combination hx hy f.unit hp h hb

theorem multiplication (hx : IsCoordinate K X) (hy : IsCoordinate K Y) (hp : IsPoint d K P)
    (h : f.Collinear d (f.direction X) (f.affine 0 Y) P) (hb : f.b * P = 0) :
    P * f.affine (X * Y) 0 = f.affine (X * Y) 0 := by
  simpa only [zero_add] using f.affine_combination (.zero _) hy hx hp h hb

theorem change_axis (hx : IsCoordinate K X) (hp : IsPoint d K P)
    (h : f.Collinear d (f.direction K) (f.affine X 0) P) (ha : f.a * P = 0) :
    P * f.affine 0 X = f.affine 0 X := by
  have hb := f.line_direction hx (.zero _) f.unit h
  have hk : K * (f.b * P) = f.b * P := by
    obtain ⟨v, u, he⟩ := h.span (f.direction_mul f.unit) (f.affine_mul hx (.zero _))
      (U := -f.b) (by rw [neg_mul, f.second_direction, neg_neg]) f.third_affine
      f.third_direction f.total_direction f.total_affine
    rw [← he, mul_add f.b, ← mul_assoc f.b, ← mul_assoc f.b, f.second_direction,
      f.second_affine (.zero _), zero_mul, add_zero, neg_mul, mul_neg, ← mul_assoc, f.kk]
  rw [ha, zero_add, hk, mul_zero, add_zero] at hb
  exact f.contains_affine hp h.support (.zero _) hx (by rw [ha, zero_mul]) hb

end B0189.Incidence.Axes
