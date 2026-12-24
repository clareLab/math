module

public import B0095.Zeros
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

noncomputable section

namespace B0095

open Complex Set Filter Topology MeasureTheory B0072

theorem norm_sum_exp_sq (F : Finset ℂ) (r θ : ℂ → ℝ) :
    ‖∑ ρ ∈ F, (r ρ : ℂ) * Complex.exp ((θ ρ : ℂ) * I)‖ ^ 2 =
      ∑ ρ ∈ F, ∑ ρ' ∈ F, r ρ * r ρ' * Real.cos (θ ρ - θ ρ') := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  have hre : (∑ ρ ∈ F, (r ρ : ℂ) * Complex.exp ((θ ρ : ℂ) * I)).re =
      ∑ ρ ∈ F, r ρ * Real.cos (θ ρ) := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  have him : (∑ ρ ∈ F, (r ρ : ℂ) * Complex.exp ((θ ρ : ℂ) * I)).im =
      ∑ ρ ∈ F, r ρ * Real.sin (θ ρ) := by
    rw [Complex.im_sum]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  rw [hre, him, ← sq, ← sq, sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ρ' _ => ?_
  rw [Real.cos_sub]
  ring

theorem zeroTerm_exp (α L t : ℝ) (ρ : ℂ) :
    zeroTerm (Real.exp (α * L)) t ρ =
      ((zeroWeight ρ * pairKernel (t - ρ.im) : ℝ) : ℂ) *
        Complex.exp (((α * L * ρ.im : ℝ) : ℂ) * I) := by
  rw [zeroTerm, cpow_def_of_ne_zero (ofReal_ne_zero.mpr (Real.exp_pos _).ne'),
    ← ofReal_log (Real.exp_pos _).le, Real.log_exp]
  push_cast
  ring_nf

def pairIntegral (γ γ' : ℝ) : ℝ := ∫ t : ℝ, pairKernel (t - γ) * pairKernel (t - γ')

theorem continuous_pairKernel : Continuous pairKernel := by
  unfold pairKernel
  exact continuous_const.div (by fun_prop) fun t => by positivity

theorem integrable_pairKernel (γ : ℝ) : Integrable fun t : ℝ => pairKernel (t - γ) := by
  have h := integrable_inv_one_add_sq.comp_sub_right γ
  refine h.congr (Eventually.of_forall fun t => ?_)
  simp [pairKernel]

theorem integrable_pairKernel_mul (γ γ' : ℝ) :
    Integrable fun t : ℝ => pairKernel (t - γ) * pairKernel (t - γ') := by
  refine (integrable_pairKernel γ).mono' ?_ (Eventually.of_forall fun t => ?_)
  · exact Continuous.aestronglyMeasurable
      ((continuous_pairKernel.comp (continuous_id.sub continuous_const)).mul
        (continuous_pairKernel.comp (continuous_id.sub continuous_const)))
  · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pairKernel_pos _).le (pairKernel_pos _).le)]
    exact mul_le_of_le_one_right (pairKernel_pos _).le (pairKernel_le_one _)

theorem pairIntegral_nonneg (γ γ' : ℝ) : 0 ≤ pairIntegral γ γ' :=
  integral_nonneg fun _ => mul_nonneg (pairKernel_pos _).le (pairKernel_pos _).le

theorem tendsto_div_two_mul_one_add_sq {l : Filter ℝ}
    (hl : Tendsto (fun t : ℝ => |t|) l atTop) :
    Tendsto (fun t : ℝ => t / (2 * (1 + t ^ 2))) l (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ => 1 / (1 + |t|)) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _ hl)
  refine squeeze_zero_norm (fun t => ?_) h1
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (1 + t ^ 2)),
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_abs t, abs_nonneg t, sq_nonneg (|t| - 1)]

theorem integral_pairKernel_sq : ∫ t : ℝ, pairKernel t * pairKernel t = Real.pi / 2 := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun t => t / (2 * (1 + t ^ 2)) + Real.arctan t / 2)
      (pairKernel t * pairKernel t) t := by
    intro t
    have hd : HasDerivAt (fun t : ℝ => 2 * (1 + t ^ 2)) (2 * (2 * t)) t := by
      have := ((hasDerivAt_pow 2 t).const_add 1).const_mul 2
      simpa using this
    have h1 := (hasDerivAt_id' t).fun_div hd (by positivity)
    have h2 := (Real.hasDerivAt_arctan t).div_const 2
    convert h1.fun_add h2 using 1
    unfold pairKernel
    field_simp
    ring
  have hint : Integrable fun t : ℝ => pairKernel t * pairKernel t := by
    simpa using integrable_pairKernel_mul 0 0
  have htop : Tendsto (fun t : ℝ => t / (2 * (1 + t ^ 2)) + Real.arctan t / 2) atTop
      (𝓝 (0 + Real.pi / 2 / 2)) :=
    (tendsto_div_two_mul_one_add_sq tendsto_abs_atTop_atTop).add
      ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).div_const 2)
  have hbot : Tendsto (fun t : ℝ => t / (2 * (1 + t ^ 2)) + Real.arctan t / 2) atBot
      (𝓝 (0 + -(Real.pi / 2) / 2)) :=
    (tendsto_div_two_mul_one_add_sq tendsto_abs_atBot_atTop).add
      ((Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).div_const 2)
  rw [integral_of_hasDerivAt_of_tendsto hderiv hint hbot htop]
  ring

theorem pairIntegral_self (γ : ℝ) : pairIntegral γ γ = Real.pi / 2 := by
  rw [pairIntegral, integral_sub_right_eq_self (fun t => pairKernel t * pairKernel t) γ,
    integral_pairKernel_sq]

def pairSum (T α : ℝ) : ℝ :=
  ∫ t : ℝ, ‖zeroSumTrunc T (Real.exp (α * Real.log T)) t‖ ^ 2

theorem pairSum_eq (T α : ℝ) :
    pairSum T α = ∑ ρ ∈ (zetaZeros_finite T).toFinset, ∑ ρ' ∈ (zetaZeros_finite T).toFinset,
      zeroWeight ρ * zeroWeight ρ' * pairIntegral ρ.im ρ'.im *
        Real.cos (α * Real.log T * (ρ.im - ρ'.im)) := by
  set F := (zetaZeros_finite T).toFinset
  have hpt : ∀ t : ℝ, ‖zeroSumTrunc T (Real.exp (α * Real.log T)) t‖ ^ 2 =
      ∑ ρ ∈ F, ∑ ρ' ∈ F, zeroWeight ρ * zeroWeight ρ' *
        Real.cos (α * Real.log T * (ρ.im - ρ'.im)) *
          (pairKernel (t - ρ.im) * pairKernel (t - ρ'.im)) := by
    intro t
    rw [zeroSumTrunc]
    simp only [zeroTerm_exp]
    rw [norm_sum_exp_sq]
    refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun ρ' _ => ?_
    rw [show α * Real.log T * ρ.im - α * Real.log T * ρ'.im =
      α * Real.log T * (ρ.im - ρ'.im) by ring]
    ring
  rw [pairSum, integral_congr_ae (Eventually.of_forall hpt)]
  rw [integral_finsetSum _ fun ρ _ => integrable_finsetSum _ fun ρ' _ =>
    (integrable_pairKernel_mul _ _).const_mul _]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [integral_finsetSum _ fun ρ' _ => (integrable_pairKernel_mul _ _).const_mul _]
  refine Finset.sum_congr rfl fun ρ' _ => ?_
  rw [integral_const_mul, pairIntegral]
  ring

theorem pairSum_neg (T α : ℝ) : pairSum T (-α) = pairSum T α := by
  rw [pairSum_eq, pairSum_eq]
  refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun ρ' _ => ?_
  rw [show -α * Real.log T * (ρ.im - ρ'.im) = -(α * Real.log T * (ρ.im - ρ'.im)) by ring,
    Real.cos_neg]

theorem continuous_pairSum (T : ℝ) : Continuous (pairSum T) := by
  have h : pairSum T = fun α => ∑ ρ ∈ (zetaZeros_finite T).toFinset,
      ∑ ρ' ∈ (zetaZeros_finite T).toFinset, zeroWeight ρ * zeroWeight ρ' *
        pairIntegral ρ.im ρ'.im * Real.cos (α * Real.log T * (ρ.im - ρ'.im)) :=
    funext (pairSum_eq T)
  rw [h]
  fun_prop

theorem inner_cos_integral (a c β : ℝ) :
    ∫ β' in (0 : ℝ)..a, Real.cos ((β - β') * c) =
      Real.cos (β * c) * (∫ β' in (0 : ℝ)..a, Real.cos (β' * c)) +
        Real.sin (β * c) * ∫ β' in (0 : ℝ)..a, Real.sin (β' * c) := by
  have hpt : ∀ β' : ℝ, Real.cos ((β - β') * c) =
      Real.cos (β * c) * Real.cos (β' * c) + Real.sin (β * c) * Real.sin (β' * c) := by
    intro β'
    rw [show (β - β') * c = β * c - β' * c by ring, Real.cos_sub]
  simp_rw [hpt]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

theorem double_cos_integral (a c : ℝ) :
    ∫ β in (0 : ℝ)..a, ∫ β' in (0 : ℝ)..a, Real.cos ((β - β') * c) =
      (∫ β in (0 : ℝ)..a, Real.cos (β * c)) ^ 2 + (∫ β in (0 : ℝ)..a, Real.sin (β * c)) ^ 2 := by
  simp_rw [inner_cos_integral]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
  ring

def fejerIntegral (T a : ℝ) : ℝ :=
  ∫ β in (0 : ℝ)..a, ∫ β' in (0 : ℝ)..a, pairSum T (β - β')

theorem inner_pairSum_eq (T a β : ℝ) :
    ∫ β' in (0 : ℝ)..a, pairSum T (β - β') =
      ∑ ρ ∈ (zetaZeros_finite T).toFinset, ∑ ρ' ∈ (zetaZeros_finite T).toFinset,
        zeroWeight ρ * zeroWeight ρ' * pairIntegral ρ.im ρ'.im *
          ∫ β' in (0 : ℝ)..a, Real.cos ((β - β') * (Real.log T * (ρ.im - ρ'.im))) := by
  simp_rw [pairSum_eq]
  rw [intervalIntegral.integral_finsetSum fun ρ _ => by
    apply Continuous.intervalIntegrable; fun_prop]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [intervalIntegral.integral_finsetSum fun ρ' _ => by
    apply Continuous.intervalIntegrable; fun_prop]
  refine Finset.sum_congr rfl fun ρ' _ => ?_
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun β' _ => ?_
  rw [show (β - β') * Real.log T * (ρ.im - ρ'.im) =
    (β - β') * (Real.log T * (ρ.im - ρ'.im)) by ring]

theorem continuous_inner_pairSum (T a : ℝ) :
    Continuous fun β => ∫ β' in (0 : ℝ)..a, pairSum T (β - β') := by
  have h : (fun β => ∫ β' in (0 : ℝ)..a, pairSum T (β - β')) = fun β =>
      ∑ ρ ∈ (zetaZeros_finite T).toFinset, ∑ ρ' ∈ (zetaZeros_finite T).toFinset,
        zeroWeight ρ * zeroWeight ρ' * pairIntegral ρ.im ρ'.im *
          (Real.cos (β * (Real.log T * (ρ.im - ρ'.im))) *
              (∫ β' in (0 : ℝ)..a, Real.cos (β' * (Real.log T * (ρ.im - ρ'.im)))) +
            Real.sin (β * (Real.log T * (ρ.im - ρ'.im))) *
              ∫ β' in (0 : ℝ)..a, Real.sin (β' * (Real.log T * (ρ.im - ρ'.im)))) := by
    funext β
    rw [inner_pairSum_eq]
    simp_rw [inner_cos_integral]
  rw [h]
  fun_prop

theorem fejerIntegral_eq (T a : ℝ) :
    fejerIntegral T a = ∑ ρ ∈ (zetaZeros_finite T).toFinset, ∑ ρ' ∈ (zetaZeros_finite T).toFinset,
      zeroWeight ρ * zeroWeight ρ' * pairIntegral ρ.im ρ'.im *
        ((∫ β in (0 : ℝ)..a, Real.cos (β * (Real.log T * (ρ.im - ρ'.im)))) ^ 2 +
          (∫ β in (0 : ℝ)..a, Real.sin (β * (Real.log T * (ρ.im - ρ'.im)))) ^ 2) := by
  rw [fejerIntegral]
  simp_rw [inner_pairSum_eq]
  rw [intervalIntegral.integral_finsetSum fun ρ _ => by
    apply Continuous.intervalIntegrable
    refine continuous_finsetSum _ fun ρ' _ => ?_
    refine continuous_const.mul ?_
    simp_rw [inner_cos_integral]
    fun_prop]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [intervalIntegral.integral_finsetSum fun ρ' _ => by
    apply Continuous.intervalIntegrable
    refine continuous_const.mul ?_
    simp_rw [inner_cos_integral]
    fun_prop]
  refine Finset.sum_congr rfl fun ρ' _ => ?_
  rw [intervalIntegral.integral_const_mul, double_cos_integral]

theorem fejerIntegral_ge (T a : ℝ) :
    Real.pi / 2 * a ^ 2 * ∑ ρ ∈ (zetaZeros_finite T).toFinset, zeroWeight ρ ^ 2 ≤
      fejerIntegral T a := by
  rw [fejerIntegral_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun ρ hρ => ?_
  have hnn : ∀ ρ' ∈ (zetaZeros_finite T).toFinset, 0 ≤ zeroWeight ρ * zeroWeight ρ' *
      pairIntegral ρ.im ρ'.im *
        ((∫ β in (0 : ℝ)..a, Real.cos (β * (Real.log T * (ρ.im - ρ'.im)))) ^ 2 +
          (∫ β in (0 : ℝ)..a, Real.sin (β * (Real.log T * (ρ.im - ρ'.im)))) ^ 2) :=
    fun ρ' _ => mul_nonneg (mul_nonneg (mul_nonneg (zeroWeight_nonneg ρ) (zeroWeight_nonneg ρ'))
      (pairIntegral_nonneg _ _)) (by positivity)
  refine le_trans (le_of_eq ?_) (Finset.single_le_sum hnn hρ)
  rw [pairIntegral_self, sub_self, mul_zero]
  simp
  ring

theorem integral_abs_sub_eq {U : ℝ → ℝ} (hU : Continuous U) {a β : ℝ} (hβ0 : 0 ≤ β)
    (hβa : β ≤ a) :
    ∫ β' in (0 : ℝ)..a, U |β - β'| =
      (∫ u in (0 : ℝ)..β, U u) + ∫ u in (0 : ℝ)..(a - β), U u := by
  have hc : Continuous fun β' : ℝ => U |β - β'| := hU.comp (by fun_prop)
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := β)
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  congr 1
  · rw [intervalIntegral.integral_congr (g := fun β' => U (β - β')) fun β' hβ' => by
      rw [uIcc_of_le hβ0] at hβ'
      simp only
      rw [abs_of_nonneg (by linarith [hβ'.2])]]
    rw [intervalIntegral.integral_comp_sub_left (fun u => U u) β]
    simp
  · rw [intervalIntegral.integral_congr (g := fun β' => U (β' - β)) fun β' hβ' => by
      rw [uIcc_of_le hβa] at hβ'
      simp only
      rw [abs_sub_comm, abs_of_nonneg (by linarith [hβ'.1])]]
    rw [intervalIntegral.integral_comp_sub_right (fun u => U u) β]
    simp

theorem integral_primitive_eq {U : ℝ → ℝ} (hU : Continuous U) (a : ℝ) :
    ∫ β in (0 : ℝ)..a, (∫ u in (0 : ℝ)..β, U u) = ∫ u in (0 : ℝ)..a, (a - u) * U u := by
  have hG : ∀ β : ℝ, HasDerivAt (fun s => ∫ u in (0 : ℝ)..s, U u) (U β) β :=
    fun β => (hU.integral_hasStrictDerivAt 0 β).hasDerivAt
  have hGc : Continuous fun s => ∫ u in (0 : ℝ)..s, U u :=
    continuous_iff_continuousAt.mpr fun β => (hG β).continuousAt
  have hd : ∀ β ∈ uIcc (0 : ℝ) a, HasDerivAt (fun s => (s - a) * ∫ u in (0 : ℝ)..s, U u)
      ((∫ u in (0 : ℝ)..β, U u) + (β - a) * U β) β := by
    intro β _
    have := ((hasDerivAt_id' β).sub_const a).fun_mul (hG β)
    simpa using this
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((hGc.add ((continuous_id.sub continuous_const).mul hU)).intervalIntegrable _ _)
  simp only [sub_self, zero_mul, intervalIntegral.integral_same, mul_zero] at hint
  rw [intervalIntegral.integral_add (f := fun y => ∫ u in (0 : ℝ)..y, U u)
    (g := fun y => (y - a) * U y) (hGc.intervalIntegrable _ _)
    (((continuous_id.sub continuous_const).mul hU).intervalIntegrable _ _)] at hint
  have e : ∫ u in (0 : ℝ)..a, (a - u) * U u = -∫ u in (0 : ℝ)..a, (u - a) * U u := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun u _ => ?_
    ring
  rw [e]
  linarith

theorem fejerIntegral_le {T a : ℝ} (ha : 0 ≤ a) {U : ℝ → ℝ} (hU : Continuous U)
    (hle : ∀ u ∈ Icc 0 a, pairSum T u ≤ U u) :
    fejerIntegral T a ≤ 2 * ∫ u in (0 : ℝ)..a, (a - u) * U u := by
  have hG : Continuous fun s => ∫ u in (0 : ℝ)..s, U u :=
    continuous_iff_continuousAt.mpr fun β =>
      (hU.integral_hasStrictDerivAt 0 β).hasDerivAt.continuousAt
  have hinner : ∀ β ∈ Icc (0 : ℝ) a, ∫ β' in (0 : ℝ)..a, pairSum T (β - β') ≤
      (∫ u in (0 : ℝ)..β, U u) + ∫ u in (0 : ℝ)..(a - β), U u := by
    intro β hβ
    rw [← integral_abs_sub_eq hU hβ.1 hβ.2]
    refine intervalIntegral.integral_mono_on ha
      (((continuous_pairSum T).comp (continuous_const.sub continuous_id)).intervalIntegrable _ _)
      ((hU.comp (by fun_prop)).intervalIntegrable _ _) fun β' hβ' => ?_
    have habs : pairSum T (β - β') = pairSum T |β - β'| := by
      rcases le_total 0 (β - β') with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, pairSum_neg]
    rw [habs]
    refine hle _ ⟨abs_nonneg _, ?_⟩
    rw [abs_le]
    constructor <;> linarith [hβ.1, hβ.2, hβ'.1, hβ'.2]
  have hcont2 : Continuous fun β : ℝ =>
      (∫ u in (0 : ℝ)..β, U u) + ∫ u in (0 : ℝ)..(a - β), U u :=
    hG.add (hG.comp (continuous_const.sub continuous_id))
  calc fejerIntegral T a ≤ ∫ β in (0 : ℝ)..a,
        ((∫ u in (0 : ℝ)..β, U u) + ∫ u in (0 : ℝ)..(a - β), U u) :=
        intervalIntegral.integral_mono_on ha ((continuous_inner_pairSum T a).intervalIntegrable _ _)
          (hcont2.intervalIntegrable _ _) hinner
    _ = 2 * ∫ u in (0 : ℝ)..a, (a - u) * U u := by
        rw [intervalIntegral.integral_add (f := fun β => ∫ u in (0 : ℝ)..β, U u)
          (g := fun β => ∫ u in (0 : ℝ)..(a - β), U u) (hG.intervalIntegrable _ _)
          ((hG.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _),
          intervalIntegral.integral_comp_sub_left (fun β => ∫ u in (0 : ℝ)..β, U u) a]
        simp only [sub_self, sub_zero]
        rw [integral_primitive_eq hU]
        ring

end B0095
