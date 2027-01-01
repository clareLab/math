module

public import B0206.Base.Heisenberg.LieAlgebra

@[expose] public section

namespace B0206.Base

namespace HeisenbergAlgebra

variable (u v w : HeisenbergAlgebra)

theorem bchProduct_two_x : (bchProduct 2 v w).x = v.x + w.x := by
  rw [bchProduct_two]
  simp only [add_x, smul_x, lie_x]
  ring

theorem bchProduct_two_y : (bchProduct 2 v w).y = v.y + w.y := by
  rw [bchProduct_two]
  simp only [add_y, smul_y, lie_y]
  ring

theorem bchProduct_two_t :
    (bchProduct 2 v w).t = v.t + w.t + (v.x * w.y - v.y * w.x) / 2 := by
  rw [bchProduct_two]
  simp only [add_t, smul_t, lie_t]
  ring

theorem bchProduct_two_assoc :
    bchProduct 2 (bchProduct 2 u v) w = bchProduct 2 u (bchProduct 2 v w) := by
  ext <;> simp only [bchProduct_two_x, bchProduct_two_y, bchProduct_two_t] <;> ring

theorem bchProduct_two_zero_left : bchProduct 2 0 v = v := by
  ext <;> simp only [bchProduct_two_x, bchProduct_two_y, bchProduct_two_t, zero_x, zero_y,
    zero_t] <;> ring

theorem bchProduct_two_zero_right : bchProduct 2 v 0 = v := by
  ext <;> simp only [bchProduct_two_x, bchProduct_two_y, bchProduct_two_t, zero_x, zero_y,
    zero_t] <;> ring

theorem bchProduct_two_neg_cancel_left : bchProduct 2 (-v) (bchProduct 2 v w) = w := by
  ext <;> simp only [bchProduct_two_x, bchProduct_two_y, bchProduct_two_t, neg_x, neg_y,
    neg_t] <;> ring

theorem bchProduct_two_cancel_left : bchProduct 2 v (bchProduct 2 (-v) w) = w := by
  ext <;> simp only [bchProduct_two_x, bchProduct_two_y, bchProduct_two_t, neg_x, neg_y,
    neg_t] <;> ring

theorem neg_bchProduct_two : -bchProduct 2 v w = bchProduct 2 (-w) (-v) := by
  ext <;> simp only [bchProduct_two_x, bchProduct_two_y, bchProduct_two_t, neg_x, neg_y,
    neg_t] <;> ring

theorem foldl_bchProduct_two (l : List HeisenbergAlgebra) (x : HeisenbergAlgebra) :
    l.foldl (bchProduct 2) x = bchProduct 2 x (l.foldl (bchProduct 2) 0) := by
  induction l generalizing x with
  | nil => rw [List.foldl_nil, List.foldl_nil, bchProduct_two_zero_right]
  | cons w l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih (bchProduct 2 x w), ih (bchProduct 2 0 w),
      bchProduct_two_zero_left, bchProduct_two_assoc]

theorem foldl_eq_iff (l : List HeisenbergAlgebra) (x y : HeisenbergAlgebra) :
    l.foldl (bchProduct 2) x = y ↔ l.foldl (bchProduct 2) 0 = bchProduct 2 (-x) y := by
  rw [foldl_bchProduct_two]
  constructor
  · rintro rfl
    rw [bchProduct_two_neg_cancel_left]
  · intro h
    rw [h, bchProduct_two_cancel_left]

noncomputable def polygonLength (l : List horizontal) : ℝ :=
  (l.map fun w => Real.sqrt (horizontalInner w w)).sum

theorem carnotCaratheodoryDist_def (x y : HeisenbergAlgebra) :
    carnotCaratheodoryDist stratification x y = sInf {ℓ | ∃ l : List horizontal,
      (l.map Subtype.val).foldl (bchProduct 2) x = y ∧ ℓ = polygonLength l} :=
  rfl

theorem polygonLength_nonneg (l : List horizontal) : 0 ≤ polygonLength l :=
  List.sum_nonneg fun a ha => by
    obtain ⟨w, -, rfl⟩ := List.mem_map.1 ha
    exact Real.sqrt_nonneg _

theorem polygonLength_append (l l' : List horizontal) :
    polygonLength (l ++ l') = polygonLength l + polygonLength l' := by
  simp only [polygonLength, List.map_append, List.sum_append]

theorem polygonLength_cons (w : horizontal) (l : List horizontal) :
    polygonLength (w :: l) = Real.sqrt (horizontalInner w w) + polygonLength l := by
  simp only [polygonLength, List.map_cons, List.sum_cons]

theorem bddBelow_polygonLength (x y : HeisenbergAlgebra) : BddBelow {ℓ | ∃ l : List horizontal,
    (l.map Subtype.val).foldl (bchProduct 2) x = y ∧ ℓ = polygonLength l} :=
  ⟨0, by
    rintro ℓ ⟨l, -, rfl⟩
    exact polygonLength_nonneg l⟩

theorem carnotCaratheodoryDist_le {x y : HeisenbergAlgebra} (l : List horizontal)
    (h : (l.map Subtype.val).foldl (bchProduct 2) x = y) :
    carnotCaratheodoryDist stratification x y ≤ polygonLength l := by
  rw [carnotCaratheodoryDist_def]
  exact csInf_le (bddBelow_polygonLength x y) ⟨l, h, rfl⟩

theorem le_carnotCaratheodoryDist {x y : HeisenbergAlgebra} {c : ℝ}
    (hne : ∃ l : List horizontal, (l.map Subtype.val).foldl (bchProduct 2) x = y)
    (h : ∀ l : List horizontal, (l.map Subtype.val).foldl (bchProduct 2) x = y →
      c ≤ polygonLength l) :
    c ≤ carnotCaratheodoryDist stratification x y := by
  rw [carnotCaratheodoryDist_def]
  obtain ⟨l, hl⟩ := hne
  refine le_csInf ⟨_, l, hl, rfl⟩ ?_
  rintro ℓ ⟨l', hl', rfl⟩
  exact h l' hl'

def horizontalVector (a b : ℝ) : horizontal :=
  ⟨⟨a, b, 0⟩, rfl⟩

@[simp] theorem horizontalVector_x (a b : ℝ) : (horizontalVector a b : HeisenbergAlgebra).x = a :=
  rfl

@[simp] theorem horizontalVector_y (a b : ℝ) : (horizontalVector a b : HeisenbergAlgebra).y = b :=
  rfl

@[simp] theorem horizontalVector_t (a b : ℝ) : (horizontalVector a b : HeisenbergAlgebra).t = 0 :=
  rfl

theorem sqrt_horizontalInner_horizontalVector (a b : ℝ) :
    Real.sqrt (horizontalInner (horizontalVector a b) (horizontalVector a b)) =
      Real.sqrt (a * a + b * b) :=
  rfl

def commutatorPolygon (a b α β : ℝ) : List horizontal :=
  [horizontalVector a 0, horizontalVector 0 b, horizontalVector α 0, horizontalVector 0 β,
    horizontalVector (-α) 0, horizontalVector 0 (-β)]

theorem foldl_commutatorPolygon (a b α β : ℝ) :
    ((commutatorPolygon a b α β).map Subtype.val).foldl (bchProduct 2) 0 =
      ⟨a, b, a * b / 2 + α * β⟩ := by
  simp only [commutatorPolygon, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
  ext <;> simp only [bchProduct_two_x, bchProduct_two_y, bchProduct_two_t, horizontalVector_x,
    horizontalVector_y, horizontalVector_t, zero_x, zero_y, zero_t] <;> ring

theorem polygonLength_commutatorPolygon (a b α β : ℝ) :
    polygonLength (commutatorPolygon a b α β) = |a| + |b| + 2 * |α| + 2 * |β| := by
  simp only [polygonLength, commutatorPolygon, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, sqrt_horizontalInner_horizontalVector, mul_zero, add_zero, zero_add,
    neg_mul_neg, Real.sqrt_mul_self_eq_abs]
  ring

theorem exists_mul_eq (c : ℝ) :
    ∃ α β : ℝ, α * β = c ∧ |α| = Real.sqrt |c| ∧ |β| = Real.sqrt |c| := by
  refine ⟨c / Real.sqrt |c|, Real.sqrt |c|, ?_, ?_, abs_of_nonneg (Real.sqrt_nonneg _)⟩
  · rcases eq_or_ne c 0 with h0 | h0
    · simp [h0]
    · exact div_mul_cancel₀ c (Real.sqrt_ne_zero'.2 (abs_pos.2 h0))
  · rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _), Real.div_sqrt]

theorem exists_polygon {x y q : HeisenbergAlgebra} (hq : bchProduct 2 (-x) y = q) :
    ∃ l : List horizontal, (l.map Subtype.val).foldl (bchProduct 2) x = y ∧
      polygonLength l = |q.x| + |q.y| + 4 * Real.sqrt |q.t - q.x * q.y / 2| := by
  obtain ⟨α, β, hαβ, hα, hβ⟩ := exists_mul_eq (q.t - q.x * q.y / 2)
  refine ⟨commutatorPolygon q.x q.y α β, ?_, ?_⟩
  · rw [foldl_eq_iff, foldl_commutatorPolygon, hαβ, hq]
    ext <;> simp
  · rw [polygonLength_commutatorPolygon, hα, hβ]
    ring

theorem exists_foldl_eq (x y : HeisenbergAlgebra) :
    ∃ l : List horizontal, (l.map Subtype.val).foldl (bchProduct 2) x = y := by
  obtain ⟨l, hl, -⟩ := exists_polygon (x := x) (y := y) rfl
  exact ⟨l, hl⟩

theorem carnotCaratheodoryDist_le_of_eq {x y q : HeisenbergAlgebra}
    (hq : bchProduct 2 (-x) y = q) :
    carnotCaratheodoryDist stratification x y ≤
      |q.x| + |q.y| + 4 * Real.sqrt |q.t - q.x * q.y / 2| := by
  obtain ⟨l, hl, hlen⟩ := exists_polygon hq
  rw [← hlen]
  exact carnotCaratheodoryDist_le l hl

theorem abs_foldl_le (l : List horizontal) :
    |((l.map Subtype.val).foldl (bchProduct 2) 0).x| ≤ polygonLength l ∧
      |((l.map Subtype.val).foldl (bchProduct 2) 0).y| ≤ polygonLength l ∧
      |((l.map Subtype.val).foldl (bchProduct 2) 0).t| ≤ polygonLength l ^ 2 := by
  induction l with
  | nil => simp [polygonLength]
  | cons w l ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    rw [List.map_cons, List.foldl_cons, bchProduct_two_zero_left, foldl_bchProduct_two,
      polygonLength_cons, bchProduct_two_x, bchProduct_two_y, bchProduct_two_t]
    have hwt : (w : HeisenbergAlgebra).t = 0 := w.2
    have hx : |(w : HeisenbergAlgebra).x| ≤ Real.sqrt (horizontalInner w w) := by
      rw [horizontalInner_apply]
      exact Real.abs_le_sqrt (by nlinarith)
    have hy : |(w : HeisenbergAlgebra).y| ≤ Real.sqrt (horizontalInner w w) := by
      rw [horizontalInner_apply]
      exact Real.abs_le_sqrt (by nlinarith)
    have hs : 0 ≤ Real.sqrt (horizontalInner w w) := Real.sqrt_nonneg _
    have hL := polygonLength_nonneg l
    set s := Real.sqrt (horizontalInner w w)
    set P := (l.map Subtype.val).foldl (bchProduct 2) 0
    set L := polygonLength l
    refine ⟨(abs_add_le _ _).trans (by linarith), (abs_add_le _ _).trans (by linarith), ?_⟩
    rw [hwt, zero_add]
    have h4 : |(w : HeisenbergAlgebra).x * P.y - (w : HeisenbergAlgebra).y * P.x| ≤
        |(w : HeisenbergAlgebra).x| * |P.y| + |(w : HeisenbergAlgebra).y| * |P.x| := by
      rw [sub_eq_add_neg, ← abs_mul, ← abs_mul, ← abs_neg ((w : HeisenbergAlgebra).y * P.x)]
      exact abs_add_le _ _
    have h5 : |(w : HeisenbergAlgebra).x| * |P.y| ≤ s * L :=
      mul_le_mul hx h2 (abs_nonneg _) hs
    have h6 : |(w : HeisenbergAlgebra).y| * |P.x| ≤ s * L :=
      mul_le_mul hy h1 (abs_nonneg _) hs
    calc |P.t + ((w : HeisenbergAlgebra).x * P.y - (w : HeisenbergAlgebra).y * P.x) / 2|
        ≤ |P.t| + |((w : HeisenbergAlgebra).x * P.y - (w : HeisenbergAlgebra).y * P.x) / 2| :=
          abs_add_le _ _
      _ ≤ L ^ 2 + s * L := by
          rw [abs_div, abs_two]
          linarith
      _ ≤ (s + L) ^ 2 := by nlinarith [mul_nonneg hs (add_nonneg hs hL)]

theorem le_carnotCaratheodoryDist_of_eq {x y q : HeisenbergAlgebra}
    (hq : bchProduct 2 (-x) y = q) :
    max |q.x| (max |q.y| (Real.sqrt |q.t|)) ≤ carnotCaratheodoryDist stratification x y := by
  refine le_carnotCaratheodoryDist (exists_foldl_eq x y) fun l hl => ?_
  have hP : (l.map Subtype.val).foldl (bchProduct 2) 0 = q := by
    rw [← hq]
    exact (foldl_eq_iff _ x y).1 hl
  obtain ⟨h1, h2, h3⟩ := abs_foldl_le l
  rw [hP] at h1 h2 h3
  refine max_le h1 (max_le h2 ?_)
  calc Real.sqrt |q.t| ≤ Real.sqrt (polygonLength l ^ 2) := Real.sqrt_le_sqrt h3
    _ = polygonLength l := Real.sqrt_sq (polygonLength_nonneg l)

theorem carnotCaratheodoryDist_pos {x y : HeisenbergAlgebra} (hxy : x ≠ y) :
    0 < carnotCaratheodoryDist stratification x y := by
  have h := le_carnotCaratheodoryDist_of_eq (x := x) (y := y) rfl
  set q := bchProduct 2 (-x) y with hq
  refine lt_of_lt_of_le ?_ h
  by_contra hle
  push Not at hle
  have hx : q.x = 0 := abs_nonpos_iff.1 ((le_max_left _ _).trans hle)
  have hy : q.y = 0 := abs_nonpos_iff.1 ((le_max_left _ _).trans ((le_max_right _ _).trans hle))
  have ht : q.t = 0 := by
    have h0 : Real.sqrt |q.t| ≤ 0 := (le_max_right _ _).trans ((le_max_right _ _).trans hle)
    exact abs_nonpos_iff.1 (Real.sqrt_eq_zero'.1 (le_antisymm h0 (Real.sqrt_nonneg _)))
  apply hxy
  have hq0 : q = 0 := HeisenbergAlgebra.ext hx hy ht
  calc x = bchProduct 2 x 0 := (bchProduct_two_zero_right x).symm
    _ = bchProduct 2 x q := by rw [hq0]
    _ = y := bchProduct_two_cancel_left x y

theorem carnotCaratheodoryDist_self (x : HeisenbergAlgebra) :
    carnotCaratheodoryDist stratification x x = 0 := by
  refine le_antisymm ?_ (le_carnotCaratheodoryDist ⟨[], rfl⟩ fun l _ => polygonLength_nonneg l)
  calc carnotCaratheodoryDist stratification x x ≤ polygonLength [] :=
        carnotCaratheodoryDist_le [] rfl
    _ = 0 := by simp [polygonLength]

theorem carnotCaratheodoryDist_triangle (x y z : HeisenbergAlgebra) :
    carnotCaratheodoryDist stratification x z ≤
      carnotCaratheodoryDist stratification x y + carnotCaratheodoryDist stratification y z := by
  have key : ∀ l l' : List horizontal, (l.map Subtype.val).foldl (bchProduct 2) x = y →
      (l'.map Subtype.val).foldl (bchProduct 2) y = z →
      carnotCaratheodoryDist stratification x z ≤ polygonLength l + polygonLength l' :=
    fun l l' hl hl' => (carnotCaratheodoryDist_le (l ++ l') (by
      rw [List.map_append, List.foldl_append, hl, hl'])).trans_eq (polygonLength_append l l')
  have hA : carnotCaratheodoryDist stratification x z - carnotCaratheodoryDist stratification y z
      ≤ carnotCaratheodoryDist stratification x y :=
    le_carnotCaratheodoryDist (exists_foldl_eq x y) fun l hl => by
      have : carnotCaratheodoryDist stratification x z - polygonLength l ≤
          carnotCaratheodoryDist stratification y z :=
        le_carnotCaratheodoryDist (exists_foldl_eq y z) fun l' hl' => by
          linarith [key l l' hl hl']
      linarith
  linarith

theorem foldl_neg_reverse (l : List horizontal) :
    (((l.map fun w => -w).reverse).map Subtype.val).foldl (bchProduct 2) 0 =
      -((l.map Subtype.val).foldl (bchProduct 2) 0) := by
  induction l with
  | nil => simp
  | cons w l ih =>
    simp only [List.map_cons, List.reverse_cons, List.map_append, List.map_nil,
      List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [ih, bchProduct_two_zero_left, foldl_bchProduct_two _ (w : HeisenbergAlgebra),
      neg_bchProduct_two, Submodule.coe_neg]

theorem polygonLength_neg_reverse (l : List horizontal) :
    polygonLength ((l.map fun w => -w).reverse) = polygonLength l := by
  induction l with
  | nil => rfl
  | cons w l ih =>
    rw [List.map_cons, List.reverse_cons, polygonLength_append, ih, polygonLength_cons,
      polygonLength_cons, horizontalInner_apply, horizontalInner_apply, Submodule.coe_neg, neg_x,
      neg_y, neg_mul_neg, neg_mul_neg]
    simp only [polygonLength, List.map_nil, List.sum_nil]
    ring

theorem carnotCaratheodoryDist_comm_le (x y : HeisenbergAlgebra) :
    carnotCaratheodoryDist stratification y x ≤ carnotCaratheodoryDist stratification x y := by
  refine le_carnotCaratheodoryDist (exists_foldl_eq x y) fun l hl => ?_
  refine (carnotCaratheodoryDist_le ((l.map fun w => -w).reverse) ?_).trans_eq
    (polygonLength_neg_reverse l)
  rw [foldl_bchProduct_two, foldl_neg_reverse, (foldl_eq_iff _ x y).1 hl, neg_bchProduct_two,
    neg_neg, bchProduct_two_cancel_left]

theorem carnotCaratheodoryDist_comm (x y : HeisenbergAlgebra) :
    carnotCaratheodoryDist stratification x y = carnotCaratheodoryDist stratification y x :=
  le_antisymm (carnotCaratheodoryDist_comm_le y x) (carnotCaratheodoryDist_comm_le x y)

def dilation (r : ℝ) (v : HeisenbergAlgebra) : HeisenbergAlgebra :=
  ⟨r * v.x, r * v.y, r ^ 2 * v.t⟩

theorem dilation_bchProduct_two (r : ℝ) :
    dilation r (bchProduct 2 v w) = bchProduct 2 (dilation r v) (dilation r w) := by
  ext <;> simp only [dilation, bchProduct_two_x, bchProduct_two_y, bchProduct_two_t] <;> ring

theorem dilation_dilation (r s : ℝ) : dilation r (dilation s v) = dilation (r * s) v := by
  ext <;> simp only [dilation] <;> ring

theorem dilation_one : dilation 1 v = v := by
  ext <;> simp only [dilation] <;> ring

def dilationHorizontal (r : ℝ) (w : horizontal) : horizontal :=
  ⟨dilation r w, by
    have hw : (w : HeisenbergAlgebra).t = 0 := w.2
    change r ^ 2 * (w : HeisenbergAlgebra).t = 0
    rw [hw, mul_zero]⟩

theorem foldl_dilation (r : ℝ) (l : List horizontal) (x : HeisenbergAlgebra) :
    ((l.map (dilationHorizontal r)).map Subtype.val).foldl (bchProduct 2) (dilation r x) =
      dilation r ((l.map Subtype.val).foldl (bchProduct 2) x) := by
  induction l generalizing x with
  | nil => rfl
  | cons w l ih =>
    simp only [List.map_cons, List.foldl_cons]
    rw [show ((dilationHorizontal r w : horizontal) : HeisenbergAlgebra) =
      dilation r (w : HeisenbergAlgebra) from rfl, ← dilation_bchProduct_two, ih]

theorem polygonLength_dilation {r : ℝ} (hr : 0 ≤ r) (l : List horizontal) :
    polygonLength (l.map (dilationHorizontal r)) = r * polygonLength l := by
  induction l with
  | nil => simp [polygonLength]
  | cons w l ih =>
    have h : Real.sqrt (horizontalInner (dilationHorizontal r w) (dilationHorizontal r w)) =
        r * Real.sqrt (horizontalInner w w) := by
      rw [horizontalInner_apply, horizontalInner_apply]
      change Real.sqrt (r * (w : HeisenbergAlgebra).x * (r * (w : HeisenbergAlgebra).x) +
          r * (w : HeisenbergAlgebra).y * (r * (w : HeisenbergAlgebra).y)) = _
      rw [show r * (w : HeisenbergAlgebra).x * (r * (w : HeisenbergAlgebra).x) +
          r * (w : HeisenbergAlgebra).y * (r * (w : HeisenbergAlgebra).y) =
          r ^ 2 * ((w : HeisenbergAlgebra).x * (w : HeisenbergAlgebra).x +
            (w : HeisenbergAlgebra).y * (w : HeisenbergAlgebra).y) by ring,
        Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr]
    rw [List.map_cons, polygonLength_cons, polygonLength_cons, h, ih]
    ring

theorem carnotCaratheodoryDist_dilation_le {r : ℝ} (hr : 0 < r) (x y : HeisenbergAlgebra) :
    carnotCaratheodoryDist stratification (dilation r x) (dilation r y) ≤
      r * carnotCaratheodoryDist stratification x y := by
  have h : carnotCaratheodoryDist stratification (dilation r x) (dilation r y) / r ≤
      carnotCaratheodoryDist stratification x y :=
    le_carnotCaratheodoryDist (exists_foldl_eq x y) fun l hl => by
      rw [div_le_iff₀ hr]
      calc carnotCaratheodoryDist stratification (dilation r x) (dilation r y)
          ≤ polygonLength (l.map (dilationHorizontal r)) :=
            carnotCaratheodoryDist_le _ (by rw [foldl_dilation, hl])
        _ = polygonLength l * r := by rw [polygonLength_dilation hr.le, mul_comm]
  rwa [div_le_iff₀ hr, mul_comm] at h

theorem carnotCaratheodoryDist_dilation {r : ℝ} (hr : 0 < r) (x y : HeisenbergAlgebra) :
    carnotCaratheodoryDist stratification (dilation r x) (dilation r y) =
      r * carnotCaratheodoryDist stratification x y := by
  refine le_antisymm (carnotCaratheodoryDist_dilation_le hr x y) ?_
  have h := carnotCaratheodoryDist_dilation_le (inv_pos.2 hr) (dilation r x) (dilation r y)
  rw [dilation_dilation, dilation_dilation, inv_mul_cancel₀ hr.ne', dilation_one,
    dilation_one] at h
  calc r * carnotCaratheodoryDist stratification x y
      ≤ r * (r⁻¹ * carnotCaratheodoryDist stratification (dilation r x) (dilation r y)) :=
        mul_le_mul_of_nonneg_left h hr.le
    _ = carnotCaratheodoryDist stratification (dilation r x) (dilation r y) := by
        rw [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]

end HeisenbergAlgebra

end B0206.Base
