module

public import B0130.ParabolicRegion

@[expose] public section

namespace B0130

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped Interval
open B0070

attribute [local fun_prop] continuous_normalCdf continuous_phi

noncomputable def bivariateNormalRectangle (ρ a b : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..a,
    (normalCdf ((b - ρ * x) / √(1 - ρ ^ 2)) - normalCdf (-(ρ * x) / √(1 - ρ ^ 2))) * phi x

theorem abs_le_of_mem_uIoc {x k : ℝ} (h : x ∈ Ι 0 k) : |x| ≤ |k| := by
  rcases le_total 0 k with hk | hk
  · rw [uIoc_of_le hk] at h
    rw [abs_of_pos h.1, abs_of_nonneg hk]
    exact h.2
  · rw [uIoc_of_ge hk] at h
    rw [abs_of_nonpos h.2, abs_of_nonpos hk]
    linarith [h.1]

theorem phi_mul_phi (x u : ℝ) : phi x * phi u = phi 0 ^ 2 * exp (-((x ^ 2 + u ^ 2) / 2)) := by
  have p0 : phi 0 = (√(2 * π))⁻¹ := by simp [phi]
  rw [p0]
  unfold phi
  rw [show (√(2 * π))⁻¹ * exp (-x ^ 2 / 2) * ((√(2 * π))⁻¹ * exp (-u ^ 2 / 2)) =
      (√(2 * π))⁻¹ ^ 2 * (exp (-x ^ 2 / 2) * exp (-u ^ 2 / 2)) by ring, ← exp_add]
  congr 2
  ring

theorem sq_add_sq_div_le {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (x x' : ℝ) :
    x ^ 2 + ((x' - ρ * x) / √(1 - ρ ^ 2)) ^ 2 ≤ (x ^ 2 + x' ^ 2) / (1 - ρ) := by
  have h1 : 0 < 1 - ρ := by linarith
  have h2 : 0 < 1 - ρ ^ 2 := by nlinarith
  have h1' : 1 - ρ ≠ 0 := h1.ne'
  have h2' : 1 - ρ ^ 2 ≠ 0 := h2.ne'
  rw [div_pow, Real.sq_sqrt h2.le]
  have e : (x ^ 2 + x' ^ 2) / (1 - ρ) - (x ^ 2 + (x' - ρ * x) ^ 2 / (1 - ρ ^ 2)) =
      ρ * (x + x') ^ 2 / (1 - ρ ^ 2) := by
    field_simp
    ring
  have : 0 ≤ ρ * (x + x') ^ 2 / (1 - ρ ^ 2) := div_nonneg (mul_nonneg hρ0 (sq_nonneg _)) h2.le
  linarith

theorem abs_phi_mul_phi_sub_le {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (x x' : ℝ) :
    |phi x * (phi ((x' - ρ * x) / √(1 - ρ ^ 2)) * (1 / √(1 - ρ ^ 2))) -
        phi 0 ^ 2 / √(1 - ρ ^ 2)| ≤
      phi 0 ^ 2 / √(1 - ρ ^ 2) * ((x ^ 2 + x' ^ 2) / (2 * (1 - ρ))) := by
  have hs : 0 < √(1 - ρ ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  have hK : 0 ≤ phi 0 ^ 2 / √(1 - ρ ^ 2) := div_nonneg (sq_nonneg _) hs.le
  have e : phi x * (phi ((x' - ρ * x) / √(1 - ρ ^ 2)) * (1 / √(1 - ρ ^ 2))) -
      phi 0 ^ 2 / √(1 - ρ ^ 2) = phi 0 ^ 2 / √(1 - ρ ^ 2) *
        (exp (-((x ^ 2 + ((x' - ρ * x) / √(1 - ρ ^ 2)) ^ 2) / 2)) - 1) := by
    rw [← mul_assoc, phi_mul_phi]
    ring
  rw [e, abs_mul, abs_of_nonneg hK]
  refine mul_le_mul_of_nonneg_left ?_ hK
  have hq0 : 0 ≤ (x ^ 2 + ((x' - ρ * x) / √(1 - ρ ^ 2)) ^ 2) / 2 := by positivity
  have h1 := add_one_le_exp (-((x ^ 2 + ((x' - ρ * x) / √(1 - ρ ^ 2)) ^ 2) / 2))
  have h2 : exp (-((x ^ 2 + ((x' - ρ * x) / √(1 - ρ ^ 2)) ^ 2) / 2)) ≤ 1 :=
    exp_le_one_iff.2 (by linarith)
  have h3 := sq_add_sq_div_le hρ0 hρ1 x x'
  rw [abs_of_nonpos (by linarith)]
  have h4 : (x ^ 2 + x' ^ 2) / (1 - ρ) / 2 = (x ^ 2 + x' ^ 2) / (2 * (1 - ρ)) := by
    rw [div_div, mul_comm]
  linarith

theorem abs_normalCdf_sub_mul_phi_sub_le {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (x b : ℝ) :
    |(normalCdf ((b - ρ * x) / √(1 - ρ ^ 2)) - normalCdf (-(ρ * x) / √(1 - ρ ^ 2))) * phi x -
        phi 0 ^ 2 / √(1 - ρ ^ 2) * b| ≤
      phi 0 ^ 2 / √(1 - ρ ^ 2) * ((x ^ 2 + b ^ 2) / (2 * (1 - ρ))) * |b| := by
  have hs : 0 < √(1 - ρ ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  have hK : 0 ≤ phi 0 ^ 2 / √(1 - ρ ^ 2) := div_nonneg (sq_nonneg _) hs.le
  have hd : ∀ x' ∈ uIcc (0 : ℝ) b, HasDerivAt (fun x' ↦ normalCdf ((x' - ρ * x) / √(1 - ρ ^ 2)))
      (phi ((x' - ρ * x) / √(1 - ρ ^ 2)) * (1 / √(1 - ρ ^ 2))) x' := by
    intro x' _
    exact (hasDerivAt_normalCdf _).comp x' (((hasDerivAt_id' x').sub_const (ρ * x)).div_const _)
  have hcont : Continuous (fun x' ↦ phi ((x' - ρ * x) / √(1 - ρ ^ 2)) * (1 / √(1 - ρ ^ 2))) := by
    fun_prop
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable 0 b)
  rw [show (0 - ρ * x) / √(1 - ρ ^ 2) = -(ρ * x) / √(1 - ρ ^ 2) by ring] at hint
  have e : (normalCdf ((b - ρ * x) / √(1 - ρ ^ 2)) - normalCdf (-(ρ * x) / √(1 - ρ ^ 2))) *
        phi x - phi 0 ^ 2 / √(1 - ρ ^ 2) * b =
      ∫ x' in (0 : ℝ)..b, (phi x * (phi ((x' - ρ * x) / √(1 - ρ ^ 2)) * (1 / √(1 - ρ ^ 2))) -
        phi 0 ^ 2 / √(1 - ρ ^ 2)) := by
    have hc2 : Continuous fun x' ↦
        phi x * (phi ((x' - ρ * x) / √(1 - ρ ^ 2)) * (1 / √(1 - ρ ^ 2))) :=
      continuous_const.mul hcont
    have hc3 : Continuous fun _ : ℝ ↦ phi 0 ^ 2 / √(1 - ρ ^ 2) := continuous_const
    rw [intervalIntegral.integral_sub (hc2.intervalIntegrable 0 b) (hc3.intervalIntegrable 0 b),
      intervalIntegral.integral_const_mul, hint]
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    ring
  rw [e]
  have hb : ∀ x' ∈ Ι (0 : ℝ) b,
      ‖phi x * (phi ((x' - ρ * x) / √(1 - ρ ^ 2)) * (1 / √(1 - ρ ^ 2))) -
        phi 0 ^ 2 / √(1 - ρ ^ 2)‖ ≤
        phi 0 ^ 2 / √(1 - ρ ^ 2) * ((x ^ 2 + b ^ 2) / (2 * (1 - ρ))) := by
    intro x' hx'
    rw [Real.norm_eq_abs]
    refine (abs_phi_mul_phi_sub_le hρ0 hρ1 x x').trans (mul_le_mul_of_nonneg_left ?_ hK)
    have hx2 : x' ^ 2 ≤ b ^ 2 := sq_le_sq.2 (abs_le_of_mem_uIoc hx')
    have h1ρ : 0 < 2 * (1 - ρ) := by linarith
    exact div_le_div_of_nonneg_right (by linarith) h1ρ.le
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [Real.norm_eq_abs, sub_zero] at h
  exact h

theorem continuous_normalCdf_sub_mul_phi (ρ b : ℝ) :
    Continuous fun x ↦ (normalCdf ((b - ρ * x) / √(1 - ρ ^ 2)) -
      normalCdf (-(ρ * x) / √(1 - ρ ^ 2))) * phi x := by
  fun_prop

theorem abs_mul_abs_mul_le (a b : ℝ) : |a| * |b| * (a ^ 2 + b ^ 2) ≤ a ^ 4 + b ^ 4 := by
  have ha := abs_nonneg a
  have hb := abs_nonneg b
  have e4a : a ^ 4 = |a| ^ 4 := by
    rw [show a ^ 4 = (a ^ 2) ^ 2 by ring, ← sq_abs a]
    ring
  have e4b : b ^ 4 = |b| ^ 4 := by
    rw [show b ^ 4 = (b ^ 2) ^ 2 by ring, ← sq_abs b]
    ring
  rw [e4a, e4b, ← sq_abs a, ← sq_abs b]
  nlinarith [mul_nonneg (sq_nonneg (|a| - |b|))
    (add_nonneg (add_nonneg (sq_nonneg |a|) (mul_nonneg ha hb)) (sq_nonneg |b|))]

theorem abs_bivariateNormalRectangle_sub_le {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (a b : ℝ) :
    |bivariateNormalRectangle ρ a b - phi 0 ^ 2 / √(1 - ρ ^ 2) * a * b| ≤
      phi 0 ^ 2 / √(1 - ρ ^ 2) * (a ^ 4 + b ^ 4) / (2 * (1 - ρ)) := by
  have hs : 0 < √(1 - ρ ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  have hK : 0 ≤ phi 0 ^ 2 / √(1 - ρ ^ 2) := div_nonneg (sq_nonneg _) hs.le
  have h1ρ : 0 < 2 * (1 - ρ) := by linarith
  have hcont := continuous_normalCdf_sub_mul_phi ρ b
  have e : bivariateNormalRectangle ρ a b - phi 0 ^ 2 / √(1 - ρ ^ 2) * a * b =
      ∫ x in (0 : ℝ)..a, ((normalCdf ((b - ρ * x) / √(1 - ρ ^ 2)) -
        normalCdf (-(ρ * x) / √(1 - ρ ^ 2))) * phi x - phi 0 ^ 2 / √(1 - ρ ^ 2) * b) := by
    unfold bivariateNormalRectangle
    have hc3 : Continuous fun _ : ℝ ↦ phi 0 ^ 2 / √(1 - ρ ^ 2) * b := continuous_const
    rw [intervalIntegral.integral_sub (hcont.intervalIntegrable 0 a) (hc3.intervalIntegrable 0 a)]
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    ring
  rw [e]
  have hb : ∀ x ∈ Ι (0 : ℝ) a,
      ‖(normalCdf ((b - ρ * x) / √(1 - ρ ^ 2)) - normalCdf (-(ρ * x) / √(1 - ρ ^ 2))) * phi x -
        phi 0 ^ 2 / √(1 - ρ ^ 2) * b‖ ≤
      phi 0 ^ 2 / √(1 - ρ ^ 2) * ((a ^ 2 + b ^ 2) / (2 * (1 - ρ))) * |b| := by
    intro x hx
    rw [Real.norm_eq_abs]
    refine (abs_normalCdf_sub_mul_phi_sub_le hρ0 hρ1 x b).trans ?_
    have hx2 : x ^ 2 ≤ a ^ 2 := sq_le_sq.2 (abs_le_of_mem_uIoc hx)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (by linarith) h1ρ.le) hK) (abs_nonneg b)
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [Real.norm_eq_abs, sub_zero] at h
  refine h.trans ?_
  calc phi 0 ^ 2 / √(1 - ρ ^ 2) * ((a ^ 2 + b ^ 2) / (2 * (1 - ρ))) * |b| * |a| =
        phi 0 ^ 2 / √(1 - ρ ^ 2) * (|a| * |b| * (a ^ 2 + b ^ 2)) / (2 * (1 - ρ)) := by ring
    _ ≤ phi 0 ^ 2 / √(1 - ρ ^ 2) * (a ^ 4 + b ^ 4) / (2 * (1 - ρ)) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (abs_mul_abs_mul_le a b) hK)
          h1ρ.le

theorem abs_normalCdf_sub_normalCdf_le_one (u v : ℝ) : |normalCdf u - normalCdf v| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith [normalCdf_nonneg u, normalCdf_nonneg v, normalCdf_le_one u,
    normalCdf_le_one v]

theorem bivariateNormalRectangle_eq_integral (ρ a b : ℝ) :
    bivariateNormalRectangle ρ a b =
      ∫ x, ((Ici 0).indicator 1 x - (Ici a).indicator 1 x) *
        (normalCdf ((b - ρ * x) / √(1 - ρ ^ 2)) - normalCdf (-(ρ * x) / √(1 - ρ ^ 2)))
          ∂gaussianReal 0 1 := by
  have hc : Continuous fun x ↦ normalCdf ((b - ρ * x) / √(1 - ρ ^ 2)) -
      normalCdf (-(ρ * x) / √(1 - ρ ^ 2)) := by fun_prop
  exact (integral_indicator_sub_mul_gaussianReal hc
    (fun x ↦ abs_normalCdf_sub_normalCdf_le_one _ _) a).symm

theorem abs_indicator_sub_indicator_le (s s' : Set ℝ) (x : ℝ) :
    |s.indicator (1 : ℝ → ℝ) x - s'.indicator 1 x| ≤ 1 := by
  by_cases hx : x ∈ s <;> by_cases hx' : x ∈ s' <;> simp [hx, hx']

theorem abs_bivariateNormalRectangle_le_one (ρ a b : ℝ) :
    |bivariateNormalRectangle ρ a b| ≤ 1 := by
  rw [bivariateNormalRectangle_eq_integral, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := 1) (ae_of_all _ fun x ↦ ?_)).trans (by simp)
  rw [Real.norm_eq_abs, abs_mul]
  exact (mul_le_mul (abs_indicator_sub_indicator_le _ _ x) (abs_normalCdf_sub_normalCdf_le_one _ _)
    (abs_nonneg _) zero_le_one).trans (by norm_num)

theorem measurable_indicator_Ici_fst_fst :
    Measurable fun p : (ℝ × ℝ) × ℝ ↦ (Ici p.1.1).indicator (1 : ℝ → ℝ) p.2 := by
  have e : (fun p : (ℝ × ℝ) × ℝ ↦ (Ici p.1.1).indicator (1 : ℝ → ℝ) p.2) =
      {p : (ℝ × ℝ) × ℝ | p.1.1 ≤ p.2}.indicator 1 := by
    funext p
    by_cases hp : p.1.1 ≤ p.2
    · rw [indicator_of_mem (mem_Ici.2 hp), indicator_of_mem (show p ∈ {p : (ℝ × ℝ) × ℝ |
        p.1.1 ≤ p.2} from hp)]
      rfl
    · rw [indicator_of_notMem (fun k ↦ hp (mem_Ici.1 k)), indicator_of_notMem (show p ∉
        {p : (ℝ × ℝ) × ℝ | p.1.1 ≤ p.2} from hp)]
  rw [e]
  exact measurable_const.indicator (measurableSet_le (by fun_prop) (by fun_prop))

theorem measurable_bivariateNormalRectangle (ρ : ℝ) :
    Measurable fun q : ℝ × ℝ ↦ bivariateNormalRectangle ρ q.1 q.2 := by
  have e : (fun q : ℝ × ℝ ↦ bivariateNormalRectangle ρ q.1 q.2) = fun q ↦
      ∫ x, ((Ici 0).indicator 1 x - (Ici q.1).indicator 1 x) *
        (normalCdf ((q.2 - ρ * x) / √(1 - ρ ^ 2)) - normalCdf (-(ρ * x) / √(1 - ρ ^ 2)))
          ∂gaussianReal 0 1 := by
    funext q
    exact bivariateNormalRectangle_eq_integral ρ q.1 q.2
  rw [e]
  have hm : Measurable fun p : (ℝ × ℝ) × ℝ ↦ ((Ici 0).indicator (1 : ℝ → ℝ) p.2 -
      (Ici p.1.1).indicator 1 p.2) *
        (normalCdf ((p.1.2 - ρ * p.2) / √(1 - ρ ^ 2)) - normalCdf (-(ρ * p.2) / √(1 - ρ ^ 2))) :=
    ((((measurable_const.indicator measurableSet_Ici).comp measurable_snd).sub
      measurable_indicator_Ici_fst_fst)).mul (by fun_prop)
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

end B0130
