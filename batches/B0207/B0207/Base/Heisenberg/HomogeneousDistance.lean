module

public import B0207.Base.Heisenberg.CarnotCaratheodory
public import B0207.Base.Heisenberg.Dilation

@[expose] public section

namespace B0207

open HeisenbergAlgebra Filter Topology

theorem realHeisenbergMul_neg_self (x : ℝ × ℝ × ℝ) : realHeisenbergMul (-x) x = 0 := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [realHeisenbergMul, Prod.fst_neg,
    Prod.snd_neg, Prod.fst_zero, Prod.snd_zero] <;> ring

def toHeisenbergAlgebra (p : ℝ × ℝ × ℝ) : HeisenbergAlgebra :=
  ⟨p.1, p.2.1, p.2.2⟩

theorem bchProduct_two_toHeisenbergAlgebra (x y : ℝ × ℝ × ℝ) :
    bchProduct 2 (toHeisenbergAlgebra x) (toHeisenbergAlgebra y) =
      toHeisenbergAlgebra (realHeisenbergMul x y) := by
  ext <;> simp only [bchProduct_two_x, bchProduct_two_y, bchProduct_two_t, toHeisenbergAlgebra,
    realHeisenbergMul]

theorem neg_toHeisenbergAlgebra (x : ℝ × ℝ × ℝ) :
    -toHeisenbergAlgebra x = toHeisenbergAlgebra (-x) := by
  ext <;> simp [toHeisenbergAlgebra]

theorem dilation_toHeisenbergAlgebra (r : ℝ) (x : ℝ × ℝ × ℝ) :
    dilation r (toHeisenbergAlgebra x) = toHeisenbergAlgebra (heisenbergDilation r x) :=
  rfl

theorem bchProduct_two_neg_bchProduct_two (p x y : HeisenbergAlgebra) :
    bchProduct 2 (-bchProduct 2 p x) (bchProduct 2 p y) = bchProduct 2 (-x) y := by
  rw [neg_bchProduct_two, bchProduct_two_assoc, bchProduct_two_neg_cancel_left]

theorem carnotCaratheodoryDist_bchProduct_left (p x y : HeisenbergAlgebra) :
    carnotCaratheodoryDist stratification (bchProduct 2 p x) (bchProduct 2 p y) =
      carnotCaratheodoryDist stratification x y := by
  rw [carnotCaratheodoryDist_def, carnotCaratheodoryDist_def]
  congr 1
  ext ℓ
  constructor <;> rintro ⟨l, hl, rfl⟩ <;> refine ⟨l, ?_, rfl⟩
  · rw [foldl_eq_iff] at hl ⊢
    rwa [bchProduct_two_neg_bchProduct_two] at hl
  · rw [foldl_eq_iff] at hl ⊢
    rwa [bchProduct_two_neg_bchProduct_two]

noncomputable def heisenbergDistance (x y : ℝ × ℝ × ℝ) : ℝ :=
  carnotCaratheodoryDist stratification (toHeisenbergAlgebra x) (toHeisenbergAlgebra y)

theorem heisenbergDistance_mul_left (p x y : ℝ × ℝ × ℝ) :
    heisenbergDistance (realHeisenbergMul p x) (realHeisenbergMul p y) =
      heisenbergDistance x y := by
  rw [heisenbergDistance, heisenbergDistance, ← bchProduct_two_toHeisenbergAlgebra,
    ← bchProduct_two_toHeisenbergAlgebra, carnotCaratheodoryDist_bchProduct_left]

theorem heisenbergDistance_dilation {r : ℝ} (hr : 0 < r) (x y : ℝ × ℝ × ℝ) :
    heisenbergDistance (heisenbergDilation r x) (heisenbergDilation r y) =
      r * heisenbergDistance x y := by
  rw [heisenbergDistance, heisenbergDistance, ← dilation_toHeisenbergAlgebra,
    ← dilation_toHeisenbergAlgebra, carnotCaratheodoryDist_dilation hr]

theorem heisenbergDistance_comm (x y : ℝ × ℝ × ℝ) :
    heisenbergDistance x y = heisenbergDistance y x :=
  carnotCaratheodoryDist_comm _ _

theorem heisenbergDistance_triangle (x y z : ℝ × ℝ × ℝ) :
    heisenbergDistance x z ≤ heisenbergDistance x y + heisenbergDistance y z :=
  carnotCaratheodoryDist_triangle _ _ _

theorem heisenbergDistance_self (x : ℝ × ℝ × ℝ) : heisenbergDistance x x = 0 :=
  carnotCaratheodoryDist_self _

theorem heisenbergDistance_nonneg (x y : ℝ × ℝ × ℝ) : 0 ≤ heisenbergDistance x y := by
  have h := heisenbergDistance_triangle x y x
  rw [heisenbergDistance_self, heisenbergDistance_comm y x] at h
  linarith

noncomputable def heisenbergGauge (q : ℝ × ℝ × ℝ) : ℝ :=
  |q.1| + |q.2.1| + 4 * Real.sqrt |q.2.2 - q.1 * q.2.1 / 2|

theorem continuous_heisenbergGauge : Continuous heisenbergGauge := by
  unfold heisenbergGauge
  fun_prop

theorem heisenbergGauge_zero : heisenbergGauge 0 = 0 := by
  simp [heisenbergGauge]

theorem heisenbergDistance_le_heisenbergGauge (x y : ℝ × ℝ × ℝ) :
    heisenbergDistance x y ≤ heisenbergGauge (realHeisenbergMul (-x) y) := by
  have h := carnotCaratheodoryDist_le_of_eq (x := toHeisenbergAlgebra x)
    (y := toHeisenbergAlgebra y) (q := toHeisenbergAlgebra (realHeisenbergMul (-x) y))
    (by rw [neg_toHeisenbergAlgebra, bchProduct_two_toHeisenbergAlgebra])
  exact h

theorem le_heisenbergDistance (x y : ℝ × ℝ × ℝ) :
    max |(realHeisenbergMul (-x) y).1| (max |(realHeisenbergMul (-x) y).2.1|
      (Real.sqrt |(realHeisenbergMul (-x) y).2.2|)) ≤ heisenbergDistance x y := by
  have h := le_carnotCaratheodoryDist_of_eq (x := toHeisenbergAlgebra x)
    (y := toHeisenbergAlgebra y) (q := toHeisenbergAlgebra (realHeisenbergMul (-x) y))
    (by rw [neg_toHeisenbergAlgebra, bchProduct_two_toHeisenbergAlgebra])
  exact h

theorem one_le_heisenbergDistance_vertical (x : ℝ × ℝ × ℝ) :
    1 ≤ heisenbergDistance x (realHeisenbergMul x (0, 0, 1)) := by
  refine le_trans ?_ (le_heisenbergDistance _ _)
  rw [← realHeisenbergMul_assoc, realHeisenbergMul_neg_self, zero_realHeisenbergMul]
  simp

theorem heisenbergDistance_horizontalPoint_le (x : ℝ × ℝ × ℝ) (t : ℝ) (v : ℝ × ℝ) :
    heisenbergDistance x (realHeisenbergMul x (horizontalPoint (t • v))) ≤
      |t| * (|v.1| + |v.2|) := by
  have hl : (([horizontalVector (t * v.1) (t * v.2)].map Subtype.val).foldl (bchProduct 2)
      (toHeisenbergAlgebra x)) = toHeisenbergAlgebra (realHeisenbergMul x
        (horizontalPoint (t • v))) := by
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
    ext <;> simp [bchProduct_two_x, bchProduct_two_y, bchProduct_two_t, toHeisenbergAlgebra,
      realHeisenbergMul, horizontalPoint]
  refine (carnotCaratheodoryDist_le _ hl).trans ?_
  simp only [polygonLength, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    sqrt_horizontalInner_horizontalVector]
  have e : |t| * (|v.1| + |v.2|) = |t * v.1| + |t * v.2| := by rw [abs_mul, abs_mul]; ring
  rw [e]
  calc Real.sqrt (t * v.1 * (t * v.1) + t * v.2 * (t * v.2)) ≤
        Real.sqrt ((|t * v.1| + |t * v.2|) ^ 2) := Real.sqrt_le_sqrt (by
          nlinarith [abs_nonneg (t * v.1), abs_nonneg (t * v.2), sq_abs (t * v.1),
            sq_abs (t * v.2)])
    _ = |t * v.1| + |t * v.2| := Real.sqrt_sq (by positivity)

theorem eventually_heisenbergDistance_lt (y₀ : ℝ × ℝ × ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 y₀, heisenbergDistance y₀ y < ε := by
  have hc : Continuous fun y => heisenbergGauge (realHeisenbergMul (-y₀) y) :=
    continuous_heisenbergGauge.comp (contDiff_realHeisenbergMul_left (-y₀) (n := 0)).continuous
  have h0 : heisenbergGauge (realHeisenbergMul (-y₀) y₀) = 0 := by
    rw [realHeisenbergMul_neg_self, heisenbergGauge_zero]
  have hmem : (fun y => heisenbergGauge (realHeisenbergMul (-y₀) y)) ⁻¹' Set.Iio ε ∈ 𝓝 y₀ :=
    hc.continuousAt.preimage_mem_nhds (Iio_mem_nhds (by rw [h0]; exact hε))
  filter_upwards [hmem] with y hy
  exact (heisenbergDistance_le_heisenbergGauge y₀ y).trans_lt hy

end B0207
