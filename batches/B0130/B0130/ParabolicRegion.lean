module

public import B0130.PlaneCoordinates

@[expose] public section

namespace B0130

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped RealInnerProductSpace
open B0070

theorem inner_single_apply_two (i : Fin 2) (z : EuclideanSpace ℝ (Fin 2)) :
    ⟪EuclideanSpace.single i (1 : ℝ), z⟫ = z i := by
  simp [EuclideanSpace.inner_single_left]

theorem continuous_apply_two (i : Fin 2) :
    Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x i := by
  have h : (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) =
      fun x ↦ ⟪EuclideanSpace.single i (1 : ℝ), x⟫ := by
    funext x
    rw [inner_single_apply_two]
  rw [h]
  exact continuous_const.inner continuous_id

theorem measurableSet_parabolic (t c : ℝ) :
    MeasurableSet {x : EuclideanSpace ℝ (Fin 2) | t * (x 1 ^ 2 - 1) + c ≤ x 0} :=
  measurableSet_le ((continuous_const.mul (((continuous_apply_two 1).pow 2).sub
    continuous_const)).add continuous_const).measurable (continuous_apply_two 0).measurable

theorem abs_indicator_one_le {α : Type*} (s : Set α) (x : α) :
    |s.indicator (1 : α → ℝ) x| ≤ 1 := by
  by_cases hx : x ∈ s <;> simp [hx]

theorem indicator_parabolic_toLp_two (t c x y : ℝ) :
    {z : EuclideanSpace ℝ (Fin 2) | t * (z 1 ^ 2 - 1) + c ≤ z 0}.indicator
        (1 : EuclideanSpace ℝ (Fin 2) → ℝ) (WithLp.toLp 2 ![x, y] : EuclideanSpace ℝ (Fin 2)) =
      (Ici (t * (y ^ 2 - 1) + c)).indicator 1 x := by
  by_cases hx : t * (y ^ 2 - 1) + c ≤ x
  · rw [indicator_of_mem (by exact hx), indicator_of_mem (mem_Ici.2 hx)]
    rfl
  · rw [indicator_of_notMem (by exact hx), indicator_of_notMem (fun k ↦ hx (mem_Ici.1 k))]

theorem continuous_normalCdf_parabolic (t c : ℝ) :
    Continuous fun y : ℝ ↦ normalCdf (t * (y ^ 2 - 1) + c) :=
  continuous_normalCdf.comp ((continuous_const.mul ((continuous_pow 2).sub continuous_const)).add
    continuous_const)

theorem abs_normalCdf_le_one (z : ℝ) : |normalCdf z| ≤ 1 := by
  rw [abs_of_nonneg (normalCdf_nonneg z)]
  exact normalCdf_le_one z

theorem integrable_normalCdf_parabolic (t c : ℝ) :
    Integrable (fun y : ℝ ↦ normalCdf (t * (y ^ 2 - 1) + c)) (gaussianReal 0 1) :=
  integrable_of_abs_le_one (continuous_normalCdf_parabolic t c).aestronglyMeasurable
    fun _ ↦ abs_normalCdf_le_one _

theorem stdGaussian_real_parabolic (t c : ℝ) :
    (γ[2]).real {z : EuclideanSpace ℝ (Fin 2) | t * (z 1 ^ 2 - 1) + c ≤ z 0} =
      1 - ∫ y, normalCdf (t * (y ^ 2 - 1) + c) ∂gaussianReal 0 1 := by
  rw [← integral_indicator_one (measurableSet_parabolic t c), integral_stdGaussian_two
    (F := {z : EuclideanSpace ℝ (Fin 2) | t * (z 1 ^ 2 - 1) + c ≤ z 0}.indicator 1)
    (integrable_of_abs_le_one ((measurable_const.indicator
      (measurableSet_parabolic t c)).aestronglyMeasurable) fun z ↦ abs_indicator_one_le _ z)]
  simp_rw [indicator_parabolic_toLp_two]
  simp_rw [integral_indicator_one measurableSet_Ici, gaussianReal_real_Ici]
  rw [integral_sub (integrable_const 1) (integrable_normalCdf_parabolic t c)]
  simp

theorem strictMono_integral_normalCdf (t : ℝ) :
    StrictMono fun c ↦ ∫ y, normalCdf (t * (y ^ 2 - 1) + c) ∂gaussianReal 0 1 := by
  intro c c' hcc'
  have hi := integrable_normalCdf_parabolic t
  rw [← sub_pos, ← integral_sub (hi c') (hi c)]
  refine (integral_pos_iff_support_of_nonneg (fun y ↦ ?_) ((hi c').sub (hi c))).2 ?_
  · exact sub_nonneg.2 (strictMono_normalCdf.monotone (by linarith))
  · have h : Function.support ((fun y : ℝ ↦ normalCdf (t * (y ^ 2 - 1) + c')) -
        fun y ↦ normalCdf (t * (y ^ 2 - 1) + c)) = univ :=
      eq_univ_of_forall fun y ↦ (sub_pos.2 (strictMono_normalCdf (by linarith))).ne'
    rw [h, measure_univ]
    exact zero_lt_one

theorem continuous_integral_normalCdf (t : ℝ) :
    Continuous fun c ↦ ∫ y, normalCdf (t * (y ^ 2 - 1) + c) ∂gaussianReal 0 1 :=
  MeasureTheory.continuous_of_dominated (bound := fun _ ↦ 1)
    (fun c ↦ (continuous_normalCdf_parabolic t c).aestronglyMeasurable)
    (fun c ↦ ae_of_all _ fun y ↦ by
      rw [Real.norm_eq_abs]
      exact abs_normalCdf_le_one _)
    (integrable_const 1)
    (ae_of_all _ fun y ↦ continuous_normalCdf.comp (continuous_const.add continuous_id))

theorem integral_parabolic_mean (t c : ℝ) :
    ∫ y, (t * (y ^ 2 - 1) + c) ∂gaussianReal 0 1 = c := by
  have e : (fun y : ℝ ↦ t * (y ^ 2 - 1) + c) =
      fun y ↦ (c - t) + t * y ^ 2 + 0 * y ^ 4 + 0 * y ^ 6 + 0 * y ^ 8 := by
    funext y
    ring
  rw [e, integral_even_poly_gaussianReal]
  ring

theorem integrable_parabolic (t c : ℝ) :
    Integrable (fun y : ℝ ↦ t * (y ^ 2 - 1) + c) (gaussianReal 0 1) :=
  (integrable_even_poly_gaussianReal (c - t) t 0 0 0).congr (ae_of_all _ fun y ↦ by ring)

theorem abs_normalCdf_parabolic_sub_le {t : ℝ} (ht : 0 ≤ t) (c y : ℝ) :
    |normalCdf (t * (y ^ 2 - 1) + c) - 1 / 2 - phi 0 * (t * (y ^ 2 - 1) + c)| ≤
      2 * phi 0 / 3 * (t ^ 3 * (11 / 4 * (y ^ 2 - 1) ^ 2 + (y ^ 2 - 1) ^ 4 / 11) + |c| ^ 3) := by
  set g := y ^ 2 - 1
  have h1 := abs_normalCdf_sub_le (t * g + c)
  have ha : 0 ≤ |g| := abs_nonneg g
  have hz : |t * g + c| ≤ t * |g| + |c| := by
    calc |t * g + c| ≤ |t * g| + |c| := abs_add_le _ _
      _ = t * |g| + |c| := by rw [abs_mul, abs_of_nonneg ht]
  have hz3 : |t * g + c| ^ 3 ≤ (t * |g| + |c|) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hz 3
  have hp : 0 ≤ t * |g| := mul_nonneg ht ha
  have hq : 0 ≤ |c| := abs_nonneg c
  have h4 : (t * |g| + |c|) ^ 3 ≤ 4 * ((t * |g|) ^ 3 + |c| ^ 3) := by
    nlinarith [mul_nonneg (add_nonneg hp hq) (sq_nonneg (t * |g| - |c|))]
  have h5 : |g| ^ 3 ≤ 11 / 4 * g ^ 2 + g ^ 4 / 11 := by
    have e2 : g ^ 2 = |g| ^ 2 := (sq_abs g).symm
    have e4 : g ^ 4 = |g| ^ 4 := by
      rw [show g ^ 4 = (g ^ 2) ^ 2 by ring, e2]
      ring
    rw [e2, e4]
    nlinarith [sq_nonneg (11 * |g| / 2 - |g| ^ 2)]
  have ht3 : 0 ≤ t ^ 3 := pow_nonneg ht 3
  have hφ := phi_pos 0
  calc _ ≤ phi 0 * |t * g + c| ^ 3 / 6 := h1
    _ ≤ phi 0 * (4 * ((t * |g|) ^ 3 + |c| ^ 3)) / 6 := by
        have := mul_le_mul_of_nonneg_left (hz3.trans h4) hφ.le
        linarith
    _ = 2 * phi 0 / 3 * (t ^ 3 * |g| ^ 3 + |c| ^ 3) := by ring
    _ ≤ _ := by
        have := mul_le_mul_of_nonneg_left h5 ht3
        exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)

theorem abs_integral_normalCdf_parabolic_sub_le {t : ℝ} (ht : 0 ≤ t) (c : ℝ) :
    |∫ y, normalCdf (t * (y ^ 2 - 1) + c) ∂gaussianReal 0 1 - 1 / 2 - phi 0 * c| ≤
      2 * phi 0 / 3 * (241 / 22 * t ^ 3 + |c| ^ 3) := by
  have hi := integrable_normalCdf_parabolic t c
  have hh := integrable_parabolic t c
  set k := 2 * phi 0 / 3 * t ^ 3 with hk
  have eB : (fun y : ℝ ↦ 2 * phi 0 / 3 *
      (t ^ 3 * (11 / 4 * (y ^ 2 - 1) ^ 2 + (y ^ 2 - 1) ^ 4 / 11) + |c| ^ 3)) =
      fun y ↦ (k * (11 / 4 + 1 / 11) + 2 * phi 0 / 3 * |c| ^ 3) +
        k * (-11 / 2 - 4 / 11) * y ^ 2 + k * (11 / 4 + 6 / 11) * y ^ 4 +
        k * (-4 / 11) * y ^ 6 + k * (1 / 11) * y ^ 8 := by
    funext y
    rw [hk]
    ring
  have hB : Integrable (fun y : ℝ ↦ 2 * phi 0 / 3 *
      (t ^ 3 * (11 / 4 * (y ^ 2 - 1) ^ 2 + (y ^ 2 - 1) ^ 4 / 11) + |c| ^ 3))
      (gaussianReal 0 1) := by
    rw [eB]
    exact integrable_even_poly_gaussianReal _ _ _ _ _
  have e : ∫ y, normalCdf (t * (y ^ 2 - 1) + c) ∂gaussianReal 0 1 - 1 / 2 - phi 0 * c =
      ∫ y, (normalCdf (t * (y ^ 2 - 1) + c) - 1 / 2 - phi 0 * (t * (y ^ 2 - 1) + c))
        ∂gaussianReal 0 1 := by
    have h1 : Integrable (fun y : ℝ ↦ normalCdf (t * (y ^ 2 - 1) + c) - 1 / 2)
        (gaussianReal 0 1) := hi.sub (integrable_const _)
    have h2 : Integrable (fun y : ℝ ↦ phi 0 * (t * (y ^ 2 - 1) + c)) (gaussianReal 0 1) :=
      hh.const_mul _
    rw [integral_sub h1 h2,
      integral_sub hi (integrable_const _), integral_const_mul, integral_parabolic_mean]
    simp
  rw [e]
  calc _ ≤ ∫ y, 2 * phi 0 / 3 *
        (t ^ 3 * (11 / 4 * (y ^ 2 - 1) ^ 2 + (y ^ 2 - 1) ^ 4 / 11) + |c| ^ 3)
          ∂gaussianReal 0 1 := by
        rw [← Real.norm_eq_abs]
        exact norm_integral_le_of_norm_le hB (ae_of_all _ fun y ↦ by
          rw [Real.norm_eq_abs]
          exact abs_normalCdf_parabolic_sub_le ht c y)
    _ = _ := by
        rw [eB, integral_even_poly_gaussianReal, hk]
        ring

theorem integral_normalCdf_lt_integral_normalCdf (t : ℝ) {c c' : ℝ} (h : c < c') :
    ∫ y, normalCdf (t * (y ^ 2 - 1) + c) ∂gaussianReal 0 1 <
      ∫ y, normalCdf (t * (y ^ 2 - 1) + c') ∂gaussianReal 0 1 :=
  strictMono_integral_normalCdf t h

theorem sixth_pow_le {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 4) : t ^ 6 ≤ 1 / 4096 := by
  have h := pow_le_pow_left₀ ht0.le ht1 6
  norm_num at h
  linarith

theorem half_lt_integral_normalCdf_parabolic {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 4) :
    1 / 2 < ∫ y, normalCdf (t * (y ^ 2 - 1) + 20 * t ^ 3) ∂gaussianReal 0 1 := by
  have h := abs_integral_normalCdf_parabolic_sub_le ht0.le (20 * t ^ 3)
  rw [abs_le] at h
  have ht6 := sixth_pow_le ht0 ht1
  have key : 0 < 20 - 2 / 3 * (241 / 22) - 2 / 3 * 8000 * t ^ 6 := by linarith
  have hpos : 0 < phi 0 * (20 * t ^ 3) -
      2 * phi 0 / 3 * (241 / 22 * t ^ 3 + |20 * t ^ 3| ^ 3) := by
    rw [abs_of_nonneg (by positivity)]
    have e : phi 0 * (20 * t ^ 3) - 2 * phi 0 / 3 * (241 / 22 * t ^ 3 + (20 * t ^ 3) ^ 3) =
        phi 0 * t ^ 3 * (20 - 2 / 3 * (241 / 22) - 2 / 3 * 8000 * t ^ 6) := by ring
    rw [e]
    exact mul_pos (mul_pos (phi_pos 0) (pow_pos ht0 3)) key
  linarith [h.1]

theorem integral_normalCdf_parabolic_lt_half {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 4) :
    ∫ y, normalCdf (t * (y ^ 2 - 1) + -(20 * t ^ 3)) ∂gaussianReal 0 1 < 1 / 2 := by
  have h := abs_integral_normalCdf_parabolic_sub_le ht0.le (-(20 * t ^ 3))
  rw [abs_le] at h
  have ht6 := sixth_pow_le ht0 ht1
  have key : 0 < 20 - 2 / 3 * (241 / 22) - 2 / 3 * 8000 * t ^ 6 := by linarith
  have hpos : 0 < phi 0 * (20 * t ^ 3) -
      2 * phi 0 / 3 * (241 / 22 * t ^ 3 + |-(20 * t ^ 3)| ^ 3) := by
    rw [abs_neg, abs_of_nonneg (by positivity)]
    have e : phi 0 * (20 * t ^ 3) - 2 * phi 0 / 3 * (241 / 22 * t ^ 3 + (20 * t ^ 3) ^ 3) =
        phi 0 * t ^ 3 * (20 - 2 / 3 * (241 / 22) - 2 / 3 * 8000 * t ^ 6) := by ring
    rw [e]
    exact mul_pos (mul_pos (phi_pos 0) (pow_pos ht0 3)) key
  linarith [h.2]

theorem stdGaussian_real_parabolic_eq_half_iff (t c : ℝ) :
    (γ[2]).real {z : EuclideanSpace ℝ (Fin 2) | t * (z 1 ^ 2 - 1) + c ≤ z 0} = 1 / 2 ↔
      ∫ y, normalCdf (t * (y ^ 2 - 1) + c) ∂gaussianReal 0 1 = 1 / 2 := by
  rw [stdGaussian_real_parabolic]
  constructor <;> intro h <;> linarith

theorem existsUnique_parabolic_half {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 4) :
    ∃! c : ℝ, (γ[2]).real {z : EuclideanSpace ℝ (Fin 2) | t * (z 1 ^ 2 - 1) + c ≤ z 0} =
      1 / 2 := by
  have hlo := integral_normalCdf_parabolic_lt_half ht0 ht1
  have hhi := half_lt_integral_normalCdf_parabolic ht0 ht1
  have hab : -(20 * t ^ 3) ≤ 20 * t ^ 3 := by
    have := pow_pos ht0 3
    linarith
  obtain ⟨c, -, hc⟩ := intermediate_value_Icc hab (continuous_integral_normalCdf t).continuousOn
    ⟨hlo.le, hhi.le⟩
  refine ⟨c, (stdGaussian_real_parabolic_eq_half_iff t c).2 hc, fun c' hc' ↦ ?_⟩
  exact (strictMono_integral_normalCdf t).injective
    (((stdGaussian_real_parabolic_eq_half_iff t c').1 hc').trans hc.symm)

theorem abs_le_of_parabolic_half {t c : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 4)
    (h : (γ[2]).real {z : EuclideanSpace ℝ (Fin 2) | t * (z 1 ^ 2 - 1) + c ≤ z 0} = 1 / 2) :
    |c| ≤ 20 * t ^ 3 := by
  rw [stdGaussian_real_parabolic_eq_half_iff] at h
  have hlo := integral_normalCdf_parabolic_lt_half ht0 ht1
  have hhi := half_lt_integral_normalCdf_parabolic ht0 ht1
  rw [abs_le]
  constructor
  · by_contra hlt
    rw [not_le] at hlt
    have := integral_normalCdf_lt_integral_normalCdf t hlt
    linarith
  · by_contra hlt
    rw [not_le] at hlt
    have := integral_normalCdf_lt_integral_normalCdf t hlt
    linarith

theorem integral_mul_indicator_Ici_gaussianReal (a : ℝ) :
    ∫ x, x * (Ici a).indicator 1 x ∂gaussianReal 0 1 = phi a := by
  calc ∫ x, x * (Ici a).indicator 1 x ∂gaussianReal 0 1 =
        ∫ x, (Ici a).indicator 1 x * x ∂gaussianReal 0 1 := by
        congr 1
        funext x
        ring
    _ = ∫ x in Ici a, x * phi x := integral_indicator_Ici_mul_gaussianReal (fun x ↦ x) a
    _ = phi a := by rw [integral_Ici_eq_integral_Ioi, integral_Ioi_mul_phi]

theorem setIntegral_parabolic_apply (t c : ℝ) (i : Fin 2) :
    (∫ x in {z : EuclideanSpace ℝ (Fin 2) | t * (z 1 ^ 2 - 1) + c ≤ z 0}, x ∂γ[2]) i =
      ∫ y, ∫ x, (WithLp.toLp 2 ![x, y] : EuclideanSpace ℝ (Fin 2)) i *
        (Ici (t * (y ^ 2 - 1) + c)).indicator 1 x ∂gaussianReal 0 1 ∂gaussianReal 0 1 := by
  have hA := measurableSet_parabolic t c
  have h1 := integral_inner_mul_indicator hA (EuclideanSpace.single i (1 : ℝ))
  rw [inner_single_apply_two] at h1
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      ⟪EuclideanSpace.single i (1 : ℝ), x⟫ *
        {z : EuclideanSpace ℝ (Fin 2) | t * (z 1 ^ 2 - 1) + c ≤ z 0}.indicator 1 x) γ[2] :=
    (integrable_inner_stdGaussian _).norm.mono'
      (((continuous_const.inner continuous_id).measurable).mul
        (measurable_const.indicator hA)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (abs_indicator_one_le _ _))
  rw [← h1, integral_stdGaussian_two hint]
  simp_rw [inner_single_apply_two, indicator_parabolic_toLp_two]

theorem integral_mul_one_sub_normalCdf_parabolic (t c : ℝ) :
    ∫ y, y * (1 - normalCdf (t * (y ^ 2 - 1) + c)) ∂gaussianReal 0 1 = 0 := by
  have hmap : (gaussianReal 0 1).map (fun x : ℝ ↦ -x) = gaussianReal 0 1 := by
    rw [gaussianReal_map_neg, neg_zero]
  have hc : Continuous fun y : ℝ ↦ y * (1 - normalCdf (t * (y ^ 2 - 1) + c)) :=
    continuous_id.mul (continuous_const.sub (continuous_normalCdf_parabolic t c))
  have h1 : ∫ y, y * (1 - normalCdf (t * (y ^ 2 - 1) + c)) ∂gaussianReal 0 1 =
      ∫ y, (-y) * (1 - normalCdf (t * ((-y) ^ 2 - 1) + c)) ∂gaussianReal 0 1 := by
    conv_lhs => rw [← hmap]
    rw [integral_map measurable_neg.aemeasurable hc.aestronglyMeasurable]
  have h2 : ∫ y, (-y) * (1 - normalCdf (t * ((-y) ^ 2 - 1) + c)) ∂gaussianReal 0 1 =
      -∫ y, y * (1 - normalCdf (t * (y ^ 2 - 1) + c)) ∂gaussianReal 0 1 := by
    rw [← integral_neg]
    congr 1
    funext y
    rw [neg_sq]
    ring
  linarith

theorem setIntegral_parabolic_apply_zero (t c : ℝ) :
    (∫ x in {z : EuclideanSpace ℝ (Fin 2) | t * (z 1 ^ 2 - 1) + c ≤ z 0}, x ∂γ[2]) 0 =
      ∫ y, phi (t * (y ^ 2 - 1) + c) ∂gaussianReal 0 1 := by
  rw [setIntegral_parabolic_apply]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  exact integral_mul_indicator_Ici_gaussianReal _

theorem setIntegral_parabolic_apply_one (t c : ℝ) :
    (∫ x in {z : EuclideanSpace ℝ (Fin 2) | t * (z 1 ^ 2 - 1) + c ≤ z 0}, x ∂γ[2]) 1 = 0 := by
  have h : ∀ y : ℝ, ∫ x, (WithLp.toLp 2 ![x, y] : EuclideanSpace ℝ (Fin 2)) 1 *
      (Ici (t * (y ^ 2 - 1) + c)).indicator 1 x ∂gaussianReal 0 1 =
        y * (1 - normalCdf (t * (y ^ 2 - 1) + c)) := fun y ↦ by
    change ∫ x, y * (Ici (t * (y ^ 2 - 1) + c)).indicator 1 x ∂gaussianReal 0 1 = _
    rw [integral_const_mul, integral_indicator_one measurableSet_Ici, gaussianReal_real_Ici]
  rw [setIntegral_parabolic_apply, integral_congr_ae (ae_of_all _ h)]
  exact integral_mul_one_sub_normalCdf_parabolic t c

theorem setIntegral_parabolic (t c : ℝ) :
    ∫ x in {z : EuclideanSpace ℝ (Fin 2) | t * (z 1 ^ 2 - 1) + c ≤ z 0}, x ∂γ[2] =
      (∫ y, phi (t * (y ^ 2 - 1) + c) ∂gaussianReal 0 1) •
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
  refine PiLp.ext ?_
  rw [Fin.forall_fin_two]
  refine ⟨?_, ?_⟩
  · rw [setIntegral_parabolic_apply_zero]
    simp
  · rw [setIntegral_parabolic_apply_one]
    simp

theorem integral_phi_parabolic_pos (t c : ℝ) :
    0 < ∫ y, phi (t * (y ^ 2 - 1) + c) ∂gaussianReal 0 1 := by
  have hcont : Continuous fun y : ℝ ↦ phi (t * (y ^ 2 - 1) + c) :=
    continuous_phi.comp ((continuous_const.mul ((continuous_pow 2).sub continuous_const)).add
      continuous_const)
  have hi : Integrable (fun y : ℝ ↦ phi (t * (y ^ 2 - 1) + c)) (gaussianReal 0 1) :=
    integrable_of_abs_le_one hcont.aestronglyMeasurable fun y ↦ by
      rw [abs_of_nonneg (phi_nonneg _)]
      linarith [phi_le (t * (y ^ 2 - 1) + c), phi_zero_le_half]
  refine (integral_pos_iff_support_of_nonneg (fun y ↦ phi_nonneg _) hi).2 ?_
  have h : Function.support (fun y : ℝ ↦ phi (t * (y ^ 2 - 1) + c)) = univ :=
    eq_univ_of_forall fun y ↦ (phi_pos _).ne'
  rw [h, measure_univ]
  exact zero_lt_one

theorem parabolic_half_properties {t c : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 4)
    (h : (γ[2]).real {z : EuclideanSpace ℝ (Fin 2) | t * (z 1 ^ 2 - 1) + c ≤ z 0} = 1 / 2) :
    |c| ≤ 20 * t ^ 3 ∧ ∃ τ : ℝ, 0 < τ ∧
      ∫ x in {z : EuclideanSpace ℝ (Fin 2) | t * (z 1 ^ 2 - 1) + c ≤ z 0}, x ∂γ[2] =
        τ • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) :=
  ⟨abs_le_of_parabolic_half ht0 ht1 h, _, integral_phi_parabolic_pos t c,
    setIntegral_parabolic t c⟩

end B0130
