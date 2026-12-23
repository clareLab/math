module

public import B0049.Median.Attain
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

@[expose] public section

namespace B0068

open MeasureTheory ProbabilityTheory Real Set B0049
open scoped RealInnerProductSpace

theorem ite_three_eq {α : Type*} [DecidableEq α] {y : Fin 3 → α} (hy : Function.Injective y)
    {z : α} {j : Fin 3} (h : z = y j) :
    (if z = y 0 then 0 else if z = y 1 then 1 else 2 : Fin 3) = j := by
  subst h
  rcases fin_three_cases j with rfl | rfl | rfl
  · simp
  · simp [hy.ne (show (1 : Fin 3) ≠ 0 by decide)]
  · simp [hy.ne (show (2 : Fin 3) ≠ 0 by decide), hy.ne (show (2 : Fin 3) ≠ 1 by decide)]

theorem eq_ite_three {α : Type*} [DecidableEq α] {y : Fin 3 → α} (hy : Function.Injective y)
    {z : α} (h : z ∈ range y) :
    z = y (if z = y 0 then 0 else if z = y 1 then 1 else 2 : Fin 3) := by
  obtain ⟨j, rfl⟩ := h
  rw [ite_three_eq hy rfl]

theorem le_blockSum_of_imp {α : Type*} [DecidableEq α] {k : ℕ} {w : Fin k → ℝ}
    (hw : ∀ i, 0 ≤ w i) {x : Fin k → α} {z : α} {β : Fin k → Fin 3} {j : Fin 3}
    (h : ∀ i, x i = z → β i = j) : ∑ i with x i = z, w i ≤ blockSum w β j := by
  unfold blockSum
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ ?_) fun i _ _ ↦ hw i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact h i hi

theorem blockSum_eq_sum_filter {k : ℕ} (w : Fin k → ℝ) {β : Fin k → Fin 3} {j : Fin 3}
    {p : Fin k → Prop} [DecidablePred p] (h : ∀ i, β i = j ↔ p i) :
    blockSum w β j = ∑ i with p i, w i := by
  unfold blockSum
  exact Finset.sum_congr (Finset.filter_congr fun i _ ↦ h i) fun _ _ ↦ rfl

section Inner

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem inner_le_of_mem_convexHull {s : Set E} {z g : E} {c : ℝ} (hz : z ∈ convexHull ℝ s)
    (h : ∀ p ∈ s, ⟪p, g⟫ ≤ c) : ⟪z, g⟫ ≤ c :=
  convexHull_min (t := {p : E | ⟪p, g⟫ ≤ c}) h
    (convex_halfSpace_le (f := fun p : E ↦ ⟪p, g⟫)
      ⟨fun a b ↦ inner_add_left a b g, fun r a ↦ real_inner_smul_left a g r⟩ c) hz

theorem norm_add_unit_eq {u v : E} (hu : u ≠ 0) (hv : v ≠ 0) :
    ‖‖u‖⁻¹ • u + ‖v‖⁻¹ • v‖ = 2 * cos (InnerProductGeometry.angle u v / 2) := by
  have hc : 0 ≤ cos (InnerProductGeometry.angle u v / 2) :=
    cos_nonneg_of_mem_Icc ⟨by linarith [InnerProductGeometry.angle_nonneg u v, pi_pos],
      by linarith [InnerProductGeometry.angle_le_pi u v]⟩
  have hu1 : ‖‖u‖⁻¹ • u‖ = 1 := norm_smul_inv_norm hu
  have hv1 : ‖‖v‖⁻¹ • v‖ = 1 := norm_smul_inv_norm hv
  refine (pow_left_inj₀ (norm_nonneg _) (mul_nonneg zero_le_two hc) two_ne_zero).1 ?_
  rw [norm_add_sq_real, hu1, hv1, real_inner_smul_left,
    real_inner_smul_right, mul_pow, cos_sq (InnerProductGeometry.angle u v / 2),
    show 2 * (InnerProductGeometry.angle u v / 2) = InnerProductGeometry.angle u v by ring,
    InnerProductGeometry.cos_angle]
  have e : ‖u‖⁻¹ * (‖v‖⁻¹ * ⟪u, v⟫) = ⟪u, v⟫ / (‖u‖ * ‖v‖) := by
    rw [div_eq_mul_inv, mul_inv]
    ring
  rw [e]
  ring

end Inner

section Norm

variable {E : Type} [NormedAddCommGroup E]

theorem medianValue_mono {k : ℕ} {s A : Fin k → ℝ} (hs : ∀ i, 0 ≤ s i) (h : ∀ i, s i ≤ A i)
    (x : Fin k → E) : medianValue s x ≤ medianValue A x :=
  le_medianValue x fun z ↦ (medianValue_le_sum hs x z).trans
    (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (h i) (norm_nonneg _))

theorem medianValue_congr_of_pos {k : ℕ} {w : Fin k → ℝ} (hw : ∀ i, 0 ≤ w i) {x x' : Fin k → E}
    (h : ∀ i, 0 < w i → x i = x' i) : medianValue w x = medianValue w x' := by
  unfold medianValue
  congr 1
  ext z
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases (hw i).eq_or_lt with h0 | h0
  · rw [← h0, zero_mul, zero_mul]
  · rw [h i h0]

end Norm

section Volume

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [BorelSpace E] in
theorem neZero_of_firstIntrinsicVolume_pos {k : ℕ} {x : Fin k → E}
    (h : 0 < firstIntrinsicVolume x) : NeZero k := by
  refine ⟨fun hk ↦ ?_⟩
  subst hk
  simp [firstIntrinsicVolume_def, supportFun] at h

theorem firstIntrinsicVolume_const {k : ℕ} [NeZero k] (c : E) :
    firstIntrinsicVolume (fun _ : Fin k ↦ c) = 0 := by
  have h := firstIntrinsicVolume_add_const (fun _ : Fin k ↦ (0 : E)) c
  simp only [zero_add] at h
  rw [h, firstIntrinsicVolume_def]
  simp only [supportFun_zero, integral_zero, mul_zero]

theorem exists_ne_of_firstIntrinsicVolume_pos {k : ℕ} [NeZero k] {x : Fin k → E}
    (h : 0 < firstIntrinsicVolume x) (y : E) : ∃ l, x l ≠ y := by
  by_contra hc
  push Not at hc
  have hx : x = fun _ ↦ y := funext hc
  rw [hx, firstIntrinsicVolume_const] at h
  exact lt_irrefl 0 h

theorem gaussianMass_normalCone_le_half {k : ℕ} {x : Fin k → E} {y : E} {l : Fin k}
    (hl : x l ≠ y) : gaussianMass (normalCone x y) ≤ 1 / 2 :=
  gaussianMass_le_half (sub_ne_zero.2 hl.symm) fun g hg ↦ by
    show 0 ≤ ⟪y - x l, g⟫
    rw [inner_sub_left]
    exact sub_nonneg.2 (hg l)

theorem firstIntrinsicVolume_le_of_mem_convexHull {k : ℕ} [NeZero k] {x : Fin k → E}
    {y : Fin 3 → E} (hx : ∀ i, x i ∈ convexHull ℝ (range y)) :
    firstIntrinsicVolume x ≤ (‖y 0 - y 1‖ + ‖y 1 - y 2‖ + ‖y 2 - y 0‖) / 2 := by
  have hle : ∀ g, supportFun x g ≤ supportFun y g := fun g ↦
    (supportFun_le_iff _ _ _).2 fun i ↦ inner_le_of_mem_convexHull (hx i) (by
      rintro _ ⟨j, rfl⟩
      exact inner_le_supportFun y g j)
  have h1 := integral_mono (integrable_supportFun x) (integrable_supportFun y) hle
  have h2 := firstIntrinsicVolume_le_three y id
  rw [firstIntrinsicVolume_def] at h2 ⊢
  exact (mul_le_mul_of_nonneg_left h1 (sqrt_nonneg _)).trans h2

end Volume

end B0068
