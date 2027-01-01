module

public import B0206.Base.Homogeneous.Ball
public import B0206.Base.Homogeneous.DistributionalDerivative
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Topology.Algebra.Module.Determinant

@[expose] public section

namespace B0206.Base

namespace HomogeneousGroup

open MeasureTheory Set Function Metric Filter Topology
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {m : ℕ} [HomogeneousGroup E m]

noncomputable def dilationHomeomorph {r : ℝ} (hr : r ≠ 0) : E ≃ₜ E where
  toFun := dilation r
  invFun := dilation r⁻¹
  left_inv x := by rw [dilation_dilation, inv_mul_cancel₀ hr, dilation_one]
  right_inv := dilation_dilation_inv hr
  continuous_toFun := (dilation r).continuous
  continuous_invFun := (dilation r⁻¹).continuous

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [HomogeneousGroup E m] in
theorem det_comp_eq_mul (A B : E →L[ℝ] E) : (A.comp B).det = A.det * B.det := by
  show LinearMap.det ((A : E →ₗ[ℝ] E).comp (B : E →ₗ[ℝ] E)) = _
  exact LinearMap.det_comp _ _

theorem det_dilation_mul (r t : ℝ) :
    (dilation (E := E) (r * t)).det = (dilation (E := E) r).det * (dilation (E := E) t).det := by
  have e : dilation (E := E) (r * t) = (dilation r).comp (dilation t) := by
    ext1 x
    rw [ContinuousLinearMap.comp_apply, dilation_dilation]
  rw [e, det_comp_eq_mul]

theorem det_dilation_one : (dilation (E := E) 1).det = 1 := by
  have e : dilation (E := E) 1 = ContinuousLinearMap.id ℝ E := by
    ext1 x
    exact dilation_one x
  rw [e]
  exact LinearMap.det_id

theorem det_dilation_mul_inv {r : ℝ} (hr : r ≠ 0) :
    (dilation (E := E) r).det * (dilation (E := E) r⁻¹).det = 1 := by
  rw [← det_dilation_mul, mul_inv_cancel₀ hr, det_dilation_one]

theorem det_dilation_pos {r : ℝ} (hr : 0 < r) : 0 < (dilation (E := E) r).det := by
  have hs : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hr.le
  have hne : (dilation (E := E) (Real.sqrt r)).det ≠ 0 := by
    intro h
    have := det_dilation_mul_inv (E := E) (Real.sqrt_pos.2 hr).ne'
    rw [h, zero_mul] at this
    exact zero_ne_one this
  rw [← hs, det_dilation_mul]
  exact mul_self_pos.2 hne

theorem det_dilation_inv {r : ℝ} (hr : 0 < r) :
    (dilation (E := E) r⁻¹).det = ((dilation (E := E) r).det)⁻¹ := by
  have h := det_dilation_mul_inv (E := E) hr.ne'
  have hne := (det_dilation_pos (E := E) hr).ne'
  calc (dilation (E := E) r⁻¹).det = ((dilation (E := E) r).det)⁻¹ *
        ((dilation (E := E) r).det * (dilation (E := E) r⁻¹).det) := by
        rw [inv_mul_cancel_left₀ hne]
    _ = ((dilation (E := E) r).det)⁻¹ := by rw [h, mul_one]

theorem map_dilation_volume {r : ℝ} (hr : 0 < r) :
    Measure.map (dilation (E := E) r) volume =
      ENNReal.ofReal ((dilation (E := E) r).det)⁻¹ • volume := by
  have h := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure E)
    (f := (dilation (E := E) r : E →ₗ[ℝ] E)) (det_dilation_pos hr).ne'
  rw [ContinuousLinearMap.coe_coe] at h
  rw [h]
  congr 2
  rw [abs_of_pos (inv_pos.2 (det_dilation_pos (E := E) hr))]

theorem integral_comp_dilation {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {r : ℝ}
    (hr : 0 < r) (h : E → F) :
    ∫ x, h (dilation r x) = ((dilation (E := E) r).det)⁻¹ • ∫ y, h y := by
  have hme : MeasurableEmbedding (dilation (E := E) r) :=
    (dilationHomeomorph (E := E) hr.ne').measurableEmbedding
  rw [← hme.integral_map, map_dilation_volume hr, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_pos.2 (det_dilation_pos hr)).le]

theorem leftInvariantField_comp_dilation {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ψ : E → F} (hψ : Differentiable ℝ ψ) (s : ℝ) (p : E) (v : EuclideanSpace ℝ (Fin m)) (y : E) :
    leftInvariantField v (fun y => ψ (dilation s (groupMul p y))) y =
      s • leftInvariantField v ψ (dilation s (groupMul p y)) := by
  have hT : Differentiable ℝ fun y => dilation s (groupMul p y) :=
    (dilation s).differentiable.comp
      ((contDiff_groupMul_left (n := 1) p).differentiable one_ne_zero)
  have h1 := leftInvariantField_eq_deriv (hψ.comp hT) y v
  have e : (fun t : ℝ => (ψ ∘ fun y => dilation s (groupMul p y))
      (groupMul y (horizontal (t • v)))) =
      fun t => ψ (groupMul (dilation s (groupMul p y)) (horizontal ((s * t) • v))) := by
    funext t
    simp only [Function.comp_apply]
    rw [← groupMul_assoc, dilation_groupMul, dilation_horizontal, smul_smul]
  rw [e] at h1
  have h2 := (hasDerivAt_horizontalLine hψ (dilation s (groupMul p y)) v (s * 0)).scomp (0 : ℝ)
    ((hasDerivAt_id (0 : ℝ)).const_mul s)
  simp only [mul_zero, mul_one, groupMul_horizontal_zero] at h2
  exact h1.unique h2

theorem distance_zero_neg (y : E) : distance 0 (-y) = distance 0 y := by
  have h := distance_groupMul_left (-y) y 0
  rw [neg_groupMul, groupMul_zero] at h
  rw [h, distance_comm]

theorem exists_norm_lt_of_distance_lt {r : ℝ} (hr : 0 < r) :
    ∃ ρ > 0, ∀ w : E, distance 0 w < ρ → ‖w‖ < r := by
  set K := homogeneousBall E 1 ∩ {w : E | r ≤ ‖w‖} with hK
  have hKc : IsCompact K :=
    (isCompact_homogeneousBall one_pos).inter_right (isClosed_le continuous_const continuous_norm)
  by_cases hne : K.Nonempty
  · obtain ⟨w₀, hw₀, hmin⟩ := hKc.exists_isMinOn hne continuous_distance_zero.continuousOn
    have hw₀0 : w₀ ≠ 0 := fun h => by
      have := hw₀.2
      rw [mem_ofPred_eq, h, norm_zero] at this
      linarith
    have hρ₀ : 0 < distance 0 w₀ := distance_pos _ _ hw₀0.symm
    refine ⟨min 1 (distance 0 w₀), lt_min one_pos hρ₀, fun w hw => ?_⟩
    by_contra hge
    have hwK : w ∈ K := ⟨mem_homogeneousBall.2 (hw.le.trans (min_le_left _ _)), not_lt.1 hge⟩
    have := hmin hwK
    simp only [mem_ofPred_eq] at this
    linarith [min_le_right 1 (distance 0 w₀)]
  · refine ⟨1, one_pos, fun w hw => ?_⟩
    by_contra hge
    exact hne ⟨w, mem_homogeneousBall.2 hw.le, not_lt.1 hge⟩

theorem exists_subset_homogeneousBall {K : Set E} (hK : IsCompact K) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → K ⊆ homogeneousBall E ((n : ℝ) + 1) := by
  obtain ⟨M, hM⟩ := hK.bddAbove_image continuous_distance_zero.continuousOn
  refine ⟨⌈M⌉₊, fun n hn x hx => ?_⟩
  have h1 : distance 0 x ≤ M := hM ⟨x, hx, rfl⟩
  have h2 : M ≤ ⌈M⌉₊ := Nat.le_ceil M
  have h3 : (⌈M⌉₊ : ℝ) ≤ n := by exact_mod_cast hn
  rw [mem_homogeneousBall]
  linarith

variable (E) in
noncomputable def ballRadius : ℝ :=
  max ((isBounded_homogeneousBall (E := E) one_pos).subset_closedBall 0).choose 0

theorem ballRadius_nonneg : 0 ≤ ballRadius E := le_max_right _ _

theorem norm_le_ballRadius {x : E} (hx : x ∈ homogeneousBall E 1) : ‖x‖ ≤ ballRadius E := by
  have h := ((isBounded_homogeneousBall (E := E) one_pos).subset_closedBall 0).choose_spec hx
  rw [mem_closedBall, dist_zero_right] at h
  exact h.trans (le_max_left _ _)

variable (E) in
noncomputable def unitBump : ContDiffBump (0 : E) :=
  ⟨ballRadius E + 1, ballRadius E + 2, by linarith [ballRadius_nonneg (E := E)], by linarith⟩

variable (E) in
theorem exists_distance_le_of_unitBump : ∃ D : ℝ, 0 ≤ D ∧
    ∀ w : E, unitBump E w ≠ 0 → distance 0 w ≤ D := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E) (ballRadius E + 2)).bddAbove_image
    continuous_distance_zero.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun w hw => ?_⟩
  have hws : w ∈ closedBall (0 : E) (ballRadius E + 2) := by
    by_contra hns
    rw [mem_closedBall, dist_zero_right, not_le] at hns
    exact hw ((unitBump E).zero_of_le_dist (by rw [dist_zero_right]; exact hns.le))
  exact (hM ⟨w, hws, rfl⟩).trans (le_max_left _ _)

noncomputable def localBump (s : ℝ) (y : E) : ℝ :=
  unitBump E (dilation s⁻¹ y)

theorem contDiff_localBump (s : ℝ) : ContDiff ℝ ∞ (localBump (E := E) s) :=
  (unitBump E).contDiff.comp (dilation s⁻¹).contDiff

theorem localBump_nonneg (s : ℝ) (y : E) : 0 ≤ localBump s y :=
  (unitBump E).nonneg

theorem localBump_le_one (s : ℝ) (y : E) : localBump s y ≤ 1 :=
  (unitBump E).le_one

theorem localBump_eq_one {s : ℝ} (hs : 0 < s) {y : E} (hy : y ∈ homogeneousBall E s) :
    localBump s y = 1 := by
  refine (unitBump E).one_of_mem_closedBall ?_
  rw [mem_closedBall, dist_zero_right]
  have h1 : dilation s⁻¹ y ∈ homogeneousBall E 1 := by
    rw [mem_homogeneousBall, distance_zero_dilation (inv_pos.2 hs), inv_mul_le_iff₀ hs, mul_one]
    exact hy
  exact (norm_le_ballRadius h1).trans (by show ballRadius E ≤ ballRadius E + 1; linarith)

theorem localBump_neg (s : ℝ) (y : E) : localBump s (-y) = localBump s y := by
  rw [localBump, localBump, map_neg, (unitBump E).neg]

theorem distance_le_of_localBump_ne_zero {s : ℝ} (hs : 0 < s) {D : ℝ}
    (hD : ∀ w : E, unitBump E w ≠ 0 → distance 0 w ≤ D) {y : E} (hy : localBump s y ≠ 0) :
    distance 0 y ≤ s * D := by
  have h := hD _ hy
  rw [distance_zero_dilation (inv_pos.2 hs), inv_mul_le_iff₀ hs] at h
  exact h

theorem hasCompactSupport_localBump {s : ℝ} (hs : 0 < s) :
    HasCompactSupport (localBump (E := E) s) := by
  obtain ⟨D, hD0, hD⟩ := exists_distance_le_of_unitBump E
  refine HasCompactSupport.intro (isCompact_homogeneousBall (E := E)
    (R := s * D + 1) (by nlinarith [mul_nonneg hs.le hD0])) ?_
  intro y hy
  by_contra h0
  exact hy (mem_homogeneousBall.2 ((distance_le_of_localBump_ne_zero hs hD h0).trans
    (by linarith)))

theorem integral_localBump {s : ℝ} (hs : 0 < s) :
    ∫ y, localBump (E := E) s y = (dilation (E := E) s).det * ∫ y, unitBump E y := by
  rw [show (fun y => localBump (E := E) s y) = fun y => unitBump E (dilation s⁻¹ y) from rfl,
    integral_comp_dilation (inv_pos.2 hs), det_dilation_inv hs, inv_inv, smul_eq_mul]

theorem integral_unitBump_pos : 0 < ∫ y, unitBump E y :=
  (unitBump E).integral_pos

end HomogeneousGroup

end B0206.Base
