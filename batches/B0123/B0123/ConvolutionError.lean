module

public import B0123.BoundaryConvolution
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

noncomputable section

namespace B0123

open Filter Topology Set MeasureTheory

theorem abs_sub_le_of_bound {u : ℝ → ℝ} {Cu : ℝ} (hub : ∀ t, |u t| ≤ Cu * (|t| + 2))
    (t y : ℝ) : |u t - u (t - y)| ≤ Cu * (2 * |t| + |y| + 4) := by
  have hCu : 0 ≤ Cu := by
    have := (abs_nonneg _).trans (hub 0)
    simp only [abs_zero, zero_add] at this
    linarith
  have h3 : |t - y| ≤ |t| + |y| := abs_sub _ _
  calc |u t - u (t - y)| ≤ |u t| + |u (t - y)| := abs_sub _ _
    _ ≤ Cu * (|t| + 2) + Cu * (|t - y| + 2) := add_le_add (hub t) (hub (t - y))
    _ ≤ Cu * (|t| + 2) + Cu * (|t| + |y| + 2) := by gcongr
    _ = Cu * (2 * |t| + |y| + 4) := by ring

theorem integral_abs_sub_le_const {u : ℝ → ℝ} (hu : Measurable u) {Cu T y : ℝ} (hT : 0 ≤ T)
    (hub : ∀ t, |u t| ≤ Cu * (|t| + 2)) :
    ∫ t in Ioc T (2 * T), |u t - u (t - y)| ≤ T * (Cu * (4 * T + |y| + 4)) := by
  have hb : ∀ t ∈ Ioc T (2 * T), |u t - u (t - y)| ≤ Cu * (4 * T + |y| + 4) := by
    intro t ht
    have hCu : 0 ≤ Cu := by
      have := (abs_nonneg _).trans (hub 0)
      simp only [abs_zero, zero_add] at this
      linarith
    have h4 : |t| ≤ 2 * T := by rw [abs_of_nonneg (by linarith [ht.1])]; exact ht.2
    refine (abs_sub_le_of_bound hub t y).trans ?_
    exact mul_le_mul_of_nonneg_left (by linarith) hCu
  have hmeas : Measurable fun t => |u t - u (t - y)| :=
    (hu.sub (hu.comp (measurable_id.sub_const y))).abs
  calc ∫ t in Ioc T (2 * T), |u t - u (t - y)|
      ≤ ∫ _ in Ioc T (2 * T), Cu * (4 * T + |y| + 4) := by
        refine setIntegral_mono_on ?_ (integrableOn_const (by simp)) measurableSet_Ioc hb
        refine Measure.integrableOn_of_bounded (M := Cu * (4 * T + |y| + 4)) (by simp)
          hmeas.aestronglyMeasurable ?_
        rw [ae_restrict_iff' measurableSet_Ioc]
        exact Eventually.of_forall fun t ht => by
          rw [Real.norm_eq_abs, abs_abs]; exact hb t ht
    _ = T * (Cu * (4 * T + |y| + 4)) := by
        rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]
        ring

theorem integral_abs_sub_convolution_le {u : ℝ → ℝ} (hu : Measurable u) {Cu : ℝ}
    (hCu : 0 ≤ Cu) (hub : ∀ t, |u t| ≤ Cu * (|t| + 2)) {R T V : ℝ} (hR : 0 < R) (hT : 8 ≤ T)
    (hV : 0 ≤ V)
    (hinc : ∀ y : ℝ, |y| ≤ T / 2 → ∫ t in T..2 * T, |u t - u (t - y)| ≤ |y| * V) :
    ∫ t in T..2 * T, |u t - ∫ y, R * jacksonKernel (R * y) * u (t - y)| ≤
      V * ((∫ y, |y| * jacksonKernel y) / R) +
        20 * Cu * ((∫ y, y ^ 2 * jacksonKernel y) / R ^ 2) := by
  have hK0 : ∀ y, 0 ≤ R * jacksonKernel (R * y) := fun y =>
    mul_nonneg hR.le (jacksonKernel_nonneg _)
  have hKc : Continuous fun y => R * jacksonKernel (R * y) := by
    have := continuous_jacksonKernel
    fun_prop
  have hFm : Measurable fun p : ℝ × ℝ =>
      R * jacksonKernel (R * p.1) * |u p.2 - u (p.2 - p.1)| :=
    (hKc.measurable.comp measurable_fst).mul
      ((hu.comp measurable_snd).sub (hu.comp (measurable_snd.sub measurable_fst))).abs
  have hint1 : Integrable (fun p : ℝ × ℝ =>
      (R * jacksonKernel (R * p.1) * (Cu * (|p.1| + 4))) * (1 : ℝ))
      (volume.prod (volume.restrict (Ioc T (2 * T)))) := by
    refine Integrable.mul_prod (f := fun y => R * jacksonKernel (R * y) * (Cu * (|y| + 4)))
      (g := fun _ => (1 : ℝ)) ?_ (integrable_const 1)
    have h1 := (integrable_abs_mul_scaledKernel hR).const_mul Cu
    have h2 := (integrable_scaledKernel hR).const_mul (4 * Cu)
    refine (h1.add h2).congr (Eventually.of_forall fun y => ?_)
    simp only [Pi.add_apply]
    ring
  have hint2 : Integrable (fun p : ℝ × ℝ => (Cu * (R * jacksonKernel (R * p.1))) * (2 * |p.2|))
      (volume.prod (volume.restrict (Ioc T (2 * T)))) :=
    Integrable.mul_prod ((integrable_scaledKernel hR).const_mul Cu)
      ((continuous_const.mul continuous_abs).integrableOn_Ioc)
  have hFi : Integrable (Function.uncurry fun y t =>
      R * jacksonKernel (R * y) * |u t - u (t - y)|)
      (volume.prod (volume.restrict (Ioc T (2 * T)))) := by
    refine (hint1.add hint2).mono' hFm.aestronglyMeasurable
      (Eventually.of_forall fun p => ?_)
    have hk := hK0 p.1
    have h4 := abs_sub_le_of_bound hub p.2 p.1
    simp only [Pi.add_apply]
    change ‖R * jacksonKernel (R * p.1) * |u p.2 - u (p.2 - p.1)|‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg hk]
    calc R * jacksonKernel (R * p.1) * |u p.2 - u (p.2 - p.1)| ≤
          R * jacksonKernel (R * p.1) * (Cu * (2 * |p.2| + |p.1| + 4)) :=
          mul_le_mul_of_nonneg_left h4 hk
      _ = _ := by ring
  have hswap := integral_integral_swap hFi
  have hpt : ∀ t, |u t - ∫ y, R * jacksonKernel (R * y) * u (t - y)| ≤
      ∫ y, R * jacksonKernel (R * y) * |u t - u (t - y)| := by
    intro t
    have hKi := integrable_scaledKernel hR
    have hKu : Integrable fun y => R * jacksonKernel (R * y) * u (t - y) := by
      refine ((hKi.const_mul (Cu * (|t| + 2))).add
        ((integrable_abs_mul_scaledKernel hR).const_mul Cu)).mono'
        ((hKc.measurable.mul (hu.comp (measurable_const.sub measurable_id)))).aestronglyMeasurable
        (Eventually.of_forall fun y => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK0 y)]
      have h1 := hub (t - y)
      have h2 : |t - y| ≤ |t| + |y| := abs_sub _ _
      simp only [Pi.add_apply]
      calc R * jacksonKernel (R * y) * |u (t - y)| ≤
            R * jacksonKernel (R * y) * (Cu * (|t| + |y| + 2)) :=
            mul_le_mul_of_nonneg_left
              (h1.trans (mul_le_mul_of_nonneg_left (by linarith) hCu)) (hK0 y)
        _ = _ := by ring
    have e : u t - ∫ y, R * jacksonKernel (R * y) * u (t - y) =
        ∫ y, R * jacksonKernel (R * y) * (u t - u (t - y)) := by
      have h1 : ∫ y, R * jacksonKernel (R * y) * u t = u t := by
        rw [integral_mul_const, integral_scaledKernel hR, one_mul]
      have hfun : (fun y => R * jacksonKernel (R * y) * (u t - u (t - y))) =
          fun y => R * jacksonKernel (R * y) * u t - R * jacksonKernel (R * y) * u (t - y) := by
        funext y
        ring
      rw [hfun, integral_sub (hKi.mul_const _) hKu, h1]
    rw [e]
    refine (abs_integral_le_integral_abs).trans (le_of_eq ?_)
    congr 1
    funext y
    rw [abs_mul, abs_of_nonneg (hK0 y)]
  have hinner : ∀ y, ∫ t, R * jacksonKernel (R * y) * |u t - u (t - y)|
      ∂(volume.restrict (Ioc T (2 * T))) ≤
      R * jacksonKernel (R * y) * (|y| * V + 20 * Cu * y ^ 2) := by
    intro y
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (hK0 y)
    have hpos : 0 ≤ 20 * Cu * y ^ 2 := by positivity
    have hpos' : 0 ≤ |y| * V := mul_nonneg (abs_nonneg y) hV
    rcases le_or_gt |y| (T / 2) with hy | hy
    · have := hinc y hy
      rw [intervalIntegral.integral_of_le (by linarith)] at this
      linarith
    · have h := integral_abs_sub_le_const hu (T := T) (y := y) (by linarith) hub
      have hy2 : T < 2 * |y| := by linarith
      have h5 : 4 * T + |y| + 4 ≤ 10 * |y| := by linarith
      have h6 : T * (Cu * (4 * T + |y| + 4)) ≤ (2 * |y|) * (Cu * (10 * |y|)) := by
        have : 0 ≤ Cu * (4 * T + |y| + 4) := by positivity
        calc T * (Cu * (4 * T + |y| + 4)) ≤ (2 * |y|) * (Cu * (4 * T + |y| + 4)) := by
              gcongr
          _ ≤ (2 * |y|) * (Cu * (10 * |y|)) := by gcongr
      have h7 : (2 * |y|) * (Cu * (10 * |y|)) = 20 * Cu * y ^ 2 := by
        rw [show y ^ 2 = |y| ^ 2 from (sq_abs y).symm]
        ring
      linarith
  have hgi : Integrable fun y => R * jacksonKernel (R * y) * (|y| * V + 20 * Cu * y ^ 2) := by
    have h1 := (integrable_abs_mul_scaledKernel hR).mul_const V
    have h2 := (integrable_sq_mul_scaledKernel hR).const_mul (20 * Cu)
    refine (h1.add h2).congr (Eventually.of_forall fun y => ?_)
    simp only [Pi.add_apply]
    ring
  calc ∫ t in T..2 * T, |u t - ∫ y, R * jacksonKernel (R * y) * u (t - y)|
      = ∫ t in Ioc T (2 * T), |u t - ∫ y, R * jacksonKernel (R * y) * u (t - y)| :=
        intervalIntegral.integral_of_le (by linarith)
    _ ≤ ∫ t in Ioc T (2 * T), ∫ y, R * jacksonKernel (R * y) * |u t - u (t - y)| :=
        integral_mono_of_nonneg (Eventually.of_forall fun t => abs_nonneg _)
          hFi.integral_prod_right (Eventually.of_forall hpt)
    _ = ∫ y, ∫ t in Ioc T (2 * T), R * jacksonKernel (R * y) * |u t - u (t - y)| :=
        hswap.symm
    _ ≤ ∫ y, R * jacksonKernel (R * y) * (|y| * V + 20 * Cu * y ^ 2) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun y => ?_) hgi
          (Eventually.of_forall hinner)
        exact integral_nonneg fun t => mul_nonneg (hK0 y) (abs_nonneg _)
    _ = V * ((∫ y, |y| * jacksonKernel y) / R) +
          20 * Cu * ((∫ y, y ^ 2 * jacksonKernel y) / R ^ 2) := by
        have h1 := (integrable_abs_mul_scaledKernel hR).mul_const V
        have h2 := (integrable_sq_mul_scaledKernel hR).const_mul (20 * Cu)
        have e : ∀ y, R * jacksonKernel (R * y) * (|y| * V + 20 * Cu * y ^ 2) =
            |y| * (R * jacksonKernel (R * y)) * V +
              20 * Cu * (y ^ 2 * (R * jacksonKernel (R * y))) := fun y => by ring
        simp_rw [e]
        rw [integral_add h1 h2, integral_mul_const, integral_const_mul,
          integral_abs_mul_scaledKernel hR, integral_sq_mul_scaledKernel hR]
        ring

end B0123
