module

public import B0207.Base.Heisenberg.HeisenbergBox
public import B0207.Base.Heisenberg.LeftInvariantCommutator
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

namespace B0207

open MeasureTheory Set Module

def heisenbergDilation (r : ℝ) (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (r * x.1, r * x.2.1, r ^ 2 * x.2.2)

theorem heisenbergDilation_realHeisenbergMul (r : ℝ) (x y : ℝ × ℝ × ℝ) :
    heisenbergDilation r (realHeisenbergMul x y) =
      realHeisenbergMul (heisenbergDilation r x) (heisenbergDilation r y) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [heisenbergDilation, realHeisenbergMul] <;>
    ring

theorem heisenbergDilation_heisenbergDilation (r s : ℝ) (x : ℝ × ℝ × ℝ) :
    heisenbergDilation r (heisenbergDilation s x) = heisenbergDilation (r * s) x := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [heisenbergDilation] <;> ring

theorem heisenbergDilation_one (x : ℝ × ℝ × ℝ) : heisenbergDilation 1 x = x := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [heisenbergDilation]

theorem heisenbergDilation_inv_cancel {r : ℝ} (hr : r ≠ 0) (x : ℝ × ℝ × ℝ) :
    heisenbergDilation r (heisenbergDilation r⁻¹ x) = x := by
  rw [heisenbergDilation_heisenbergDilation, mul_inv_cancel₀ hr, heisenbergDilation_one]

theorem heisenbergDilation_inv_cancel_left {r : ℝ} (hr : r ≠ 0) (x : ℝ × ℝ × ℝ) :
    heisenbergDilation r⁻¹ (heisenbergDilation r x) = x := by
  rw [heisenbergDilation_heisenbergDilation, inv_mul_cancel₀ hr, heisenbergDilation_one]

theorem heisenbergDilation_neg (r : ℝ) (x : ℝ × ℝ × ℝ) :
    heisenbergDilation r (-x) = -heisenbergDilation r x := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [heisenbergDilation]

theorem heisenbergDilation_horizontalPoint (r : ℝ) (v : ℝ × ℝ) :
    heisenbergDilation r (horizontalPoint v) = horizontalPoint (r • v) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [heisenbergDilation, horizontalPoint]

theorem continuous_heisenbergDilation (r : ℝ) : Continuous (heisenbergDilation r) := by
  unfold heisenbergDilation
  fun_prop

theorem contDiff_heisenbergDilation (r : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (heisenbergDilation r) := by
  unfold heisenbergDilation
  fun_prop

theorem heisenbergDilation_mem_heisenbergBox {r a b : ℝ} (hr : 0 ≤ r) {x : ℝ × ℝ × ℝ}
    (hx : x ∈ heisenbergBox a b) : heisenbergDilation r x ∈ heisenbergBox (r * a) (r ^ 2 * b) := by
  rw [mem_heisenbergBox] at hx ⊢
  simp only [heisenbergDilation, abs_mul, abs_of_nonneg hr, abs_of_nonneg (sq_nonneg r)]
  exact ⟨mul_le_mul_of_nonneg_left hx.1 hr, mul_le_mul_of_nonneg_left hx.2.1 hr,
    mul_le_mul_of_nonneg_left hx.2.2 (sq_nonneg r)⟩

noncomputable def heisenbergDilationLinearMap (r : ℝ) : (ℝ × ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ × ℝ) :=
  LinearMap.prodMap (r • LinearMap.id) (LinearMap.prodMap (r • LinearMap.id) (r ^ 2 • LinearMap.id))

theorem coe_heisenbergDilationLinearMap (r : ℝ) :
    ⇑(heisenbergDilationLinearMap r) = heisenbergDilation r := by
  funext x
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp [heisenbergDilationLinearMap, heisenbergDilation]

theorem det_heisenbergDilationLinearMap (r : ℝ) :
    LinearMap.det (heisenbergDilationLinearMap r) = r ^ 4 := by
  rw [heisenbergDilationLinearMap, LinearMap.det_prodMap, LinearMap.det_prodMap]
  simp only [LinearMap.det_smul, LinearMap.det_id, finrank_self]
  ring

instance isAddHaarMeasure_volume_realHeisenberg : (volume : Measure (ℝ × ℝ × ℝ)).IsAddHaarMeasure :=
  inferInstanceAs ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod volume)).IsAddHaarMeasure

theorem map_heisenbergDilation_volume {r : ℝ} (hr : r ≠ 0) :
    Measure.map (heisenbergDilation r) volume = ENNReal.ofReal |(r ^ 4)⁻¹| • volume := by
  have h := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (ℝ × ℝ × ℝ))
    (f := heisenbergDilationLinearMap r) (by rw [det_heisenbergDilationLinearMap]; positivity)
  rwa [det_heisenbergDilationLinearMap, coe_heisenbergDilationLinearMap] at h

noncomputable def heisenbergDilationHomeomorph {r : ℝ} (hr : r ≠ 0) :
    (ℝ × ℝ × ℝ) ≃ₜ (ℝ × ℝ × ℝ) where
  toFun := heisenbergDilation r
  invFun := heisenbergDilation r⁻¹
  left_inv := heisenbergDilation_inv_cancel_left hr
  right_inv := heisenbergDilation_inv_cancel hr
  continuous_toFun := continuous_heisenbergDilation r
  continuous_invFun := continuous_heisenbergDilation r⁻¹

theorem integral_comp_heisenbergDilation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} (hr : 0 < r) (h : ℝ × ℝ × ℝ → E) :
    ∫ x, h (heisenbergDilation r x) = (r ^ 4)⁻¹ • ∫ y, h y := by
  have hme : MeasurableEmbedding (heisenbergDilation r) :=
    (heisenbergDilationHomeomorph hr.ne').measurableEmbedding
  rw [← hme.integral_map, map_heisenbergDilation_volume hr.ne', integral_smul_measure,
    ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (by positivity)]

theorem leftInvariantField_comp_dilation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ψ : ℝ × ℝ × ℝ → E} (hψ : Differentiable ℝ ψ) (s : ℝ) (p : ℝ × ℝ × ℝ) (v : ℝ × ℝ)
    (y : ℝ × ℝ × ℝ) :
    leftInvariantField v (fun y => ψ (heisenbergDilation s (realHeisenbergMul p y))) y =
      s • leftInvariantField v ψ (heisenbergDilation s (realHeisenbergMul p y)) := by
  have hT : Differentiable ℝ fun y => heisenbergDilation s (realHeisenbergMul p y) :=
    ((contDiff_heisenbergDilation s (n := 1)).comp
      (contDiff_realHeisenbergMul_left p)).differentiable one_ne_zero
  have h1 := hasDerivAt_horizontalLine (hψ.comp hT) y v 0
  rw [realHeisenbergMul_horizontalPoint_zero] at h1
  have e : (fun t : ℝ => (ψ ∘ fun y => heisenbergDilation s (realHeisenbergMul p y))
      (realHeisenbergMul y (horizontalPoint (t • v)))) =
      fun t => ψ (realHeisenbergMul (heisenbergDilation s (realHeisenbergMul p y))
        (horizontalPoint ((s * t) • v))) := by
    funext t
    simp only [Function.comp_apply]
    rw [← realHeisenbergMul_assoc, heisenbergDilation_realHeisenbergMul,
      heisenbergDilation_horizontalPoint, smul_smul]
  rw [e] at h1
  have h2 := (hasDerivAt_horizontalLine hψ (heisenbergDilation s (realHeisenbergMul p y)) v
    (s * 0)).scomp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_mul s)
  simp only [mul_zero, mul_one, realHeisenbergMul_horizontalPoint_zero] at h2
  exact h1.unique h2

end B0207
