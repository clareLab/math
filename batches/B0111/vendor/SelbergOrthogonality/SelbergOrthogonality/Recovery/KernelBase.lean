module

public import SelbergDefinitions.Recovery.KernelBase
public import SelbergOrthogonality.Recovery.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

@[expose] public section

noncomputable section

open MeasureTheory Real Set Filter
open scoped ContDiff

namespace Selberg

theorem dyadT_nonneg (k : ℕ) : 0 ≤ dyadT k := by
  cases k with
  | zero => simp [dyadT]
  | succ k => simp only [dyadT]; positivity

theorem dyadT_lower (k : ℕ) : (2 : ℝ) ^ k / 2 ≤ 1 + dyadT k := by
  cases k with
  | zero => norm_num [dyadT]
  | succ k =>
    simp only [dyadT, pow_succ]
    linarith [pow_pos (two_pos (α := ℝ)) k]

theorem omegaBump_contDiff : ContDiff ℝ ∞ omegaBump :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

theorem omegaBump_eq_one {t : ℝ} (ht : |t| ≤ 1) : omegaBump t = 1 := by
  apply Real.smoothTransition.one_of_one_le
  rw [le_div_iff₀ (by norm_num)]
  nlinarith [sq_abs t, abs_nonneg t]

theorem omegaBump_eq_zero {t : ℝ} (ht : 2 ≤ |t|) : omegaBump t = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  rw [div_le_iff₀ (by norm_num)]
  nlinarith [sq_abs t, abs_nonneg t]

theorem omegaBump_anti {s t : ℝ} (h : |s| ≤ |t|) : omegaBump t ≤ omegaBump s := by
  apply Real.smoothTransition.monotone
  have := sq_le_sq.mpr h
  linarith

theorem omegaCut_nonneg (k : ℕ) (t : ℝ) : 0 ≤ omegaCut k t := by
  cases k with
  | zero => exact Real.smoothTransition.nonneg _
  | succ k =>
    simp only [omegaCut, sub_nonneg]
    apply omegaBump_anti
    rw [abs_div, abs_div, abs_mul, abs_two]
    gcongr
    linarith [abs_nonneg t]

theorem omegaCut_sum (t : ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), omegaCut k t = omegaBump (2 * t / 2 ^ n) := by
  induction n with
  | zero => simp [omegaCut]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [omegaCut]
    rw [show 2 * t / 2 ^ (n + 1) = t / 2 ^ n by rw [pow_succ]; field_simp]
    ring

theorem omegaCut_contDiff (k : ℕ) : ContDiff ℝ ∞ (omegaCut k) := by
  cases k with
  | zero => exact omegaBump_contDiff.comp (by fun_prop)
  | succ k =>
    exact (omegaBump_contDiff.comp (by fun_prop)).sub (omegaBump_contDiff.comp (by fun_prop))

theorem omegaCut_hasSum (t : ℝ) : HasSum (fun k => omegaCut k t) 1 := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 * |t|) (one_lt_two (α := ℝ))
  have hsmall : ∀ m : ℕ, n ≤ m → |2 * t / 2 ^ m| ≤ 1 := by
    intro m hm
    have hp : (0:ℝ) < 2 ^ m := by positivity
    rw [abs_div, abs_mul, abs_two, abs_of_pos hp, div_le_one hp]
    exact hn.le.trans (pow_le_pow_right₀ one_le_two hm)
  have hz : ∀ b ∉ Finset.range (n + 1), omegaCut b t = 0 := by
    intro b hb
    obtain ⟨m, rfl⟩ : ∃ m, b = m + 1 := ⟨b - 1, by simp at hb; omega⟩
    have hm : n ≤ m := by simp at hb; omega
    have h2 := hsmall m hm
    have h1 : |t / 2 ^ m| ≤ 1 := by
      refine le_trans ?_ h2
      rw [abs_div, abs_div, abs_mul, abs_two]
      gcongr
      linarith [abs_nonneg t]
    simp only [omegaCut, omegaBump_eq_one h1, omegaBump_eq_one h2, sub_self]
  have h : HasSum (fun k => omegaCut k t) (∑ k ∈ Finset.range (n + 1), omegaCut k t) :=
    hasSum_sum_of_ne_finset_zero hz
  rwa [omegaCut_sum, omegaBump_eq_one (hsmall n le_rfl)] at h

theorem omegaCut_zero_support {t : ℝ} (ht : omegaCut 0 t ≠ 0) : |t| < 1 := by
  by_contra h
  apply ht
  simp only [omegaCut]
  apply omegaBump_eq_zero
  rw [abs_mul, abs_two]
  linarith

theorem omegaCut_support_strict {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht : omegaCut k t ≠ 0) :
    dyadT k / 2 < |t| ∧ |t| < 2 * dyadT k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  simp only [dyadT]
  have hp : (0 : ℝ) < 2 ^ m := by positivity
  constructor
  · by_contra h
    apply ht
    have h2 : |2 * t / 2 ^ m| ≤ 1 := by
      rw [abs_div, abs_mul, abs_two, abs_of_pos hp, div_le_one hp]
      linarith
    have h1 : |t / 2 ^ m| ≤ 1 := by
      rw [abs_div, abs_of_pos hp, div_le_one hp]
      linarith [abs_nonneg t]
    simp only [omegaCut, omegaBump_eq_one h1, omegaBump_eq_one h2, sub_self]
  · by_contra h
    apply ht
    have h1 : 2 ≤ |t / 2 ^ m| := by
      rw [abs_div, abs_of_pos hp, le_div_iff₀ hp]
      linarith
    have h2 : 2 ≤ |2 * t / 2 ^ m| := by
      rw [abs_div, abs_mul, abs_two, abs_of_pos hp, le_div_iff₀ hp]
      linarith [abs_nonneg t]
    simp only [omegaCut, omegaBump_eq_zero h1, omegaBump_eq_zero h2, sub_self]

theorem omegaCut_eq_zero_of_le {k : ℕ} {t : ℝ} (ht : 2 * dyadT k + 2 ≤ |t|) : omegaCut k t = 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [dyadT, mul_zero, zero_add] at ht
    simp only [omegaCut]
    apply omegaBump_eq_zero
    rw [abs_mul, abs_two]
    linarith
  · by_contra h
    have := (omegaCut_support_strict hk h).2
    linarith

theorem omegaCut_hasCompactSupport (k : ℕ) : HasCompactSupport (omegaCut k) := by
  refine HasCompactSupport.intro (K := Icc (-(2 * dyadT k + 2)) (2 * dyadT k + 2)) isCompact_Icc ?_
  intro t ht
  apply omegaCut_eq_zero_of_le
  rw [mem_Icc, not_and_or, not_le, not_le] at ht
  rcases ht with h | h
  · rw [abs_of_neg (by linarith [dyadT_nonneg k])]; linarith
  · rw [abs_of_pos (by linarith [dyadT_nonneg k])]; linarith

theorem omegaBump_iteratedDeriv_bound (i : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ,
    |iteratedDeriv i omegaBump t| ≤ M := by
  have hc : Continuous (iteratedDeriv i omegaBump) :=
    omegaBump_contDiff.continuous_iteratedDeriv i (by exact_mod_cast le_top)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun t => ?_⟩
  by_cases ht : t ∈ Icc (-2 : ℝ) 2
  · exact (hM t ht).trans (le_max_left _ _)
  · have hz : iteratedDeriv i omegaBump t = 0 := by
      have he : omegaBump =ᶠ[nhds t] fun _ => 0 := by
        rw [mem_Icc, not_and_or, not_le, not_le] at ht
        rcases ht with h | h
        · filter_upwards [Iio_mem_nhds h] with x hx
          exact omegaBump_eq_zero (by rw [abs_of_neg (by linarith [mem_Iio.mp hx])]; linarith [mem_Iio.mp hx])
        · filter_upwards [Ioi_mem_nhds h] with x hx
          exact omegaBump_eq_zero (by rw [abs_of_pos (by linarith [mem_Ioi.mp hx])]; linarith [mem_Ioi.mp hx])
      rw [he.iteratedDeriv_eq]
      cases i with
      | zero => simp
      | succ i => rw [iteratedDeriv_const]; simp
    rw [hz, abs_zero]
    exact le_max_right _ _

theorem omegaCut_deriv_bound (i : ℕ) : ∃ C : ℝ, ∀ k : ℕ, ∀ t : ℝ,
    |iteratedDeriv i (omegaCut k) t| ≤ C * (1 + dyadT k) ^ (-(i : ℝ)) := by
  obtain ⟨M, hM0, hM⟩ := omegaBump_iteratedDeriv_bound i
  have hsc : ∀ c : ℝ, iteratedDeriv i (fun t => omegaBump (c * t)) =
      fun t => c ^ i * iteratedDeriv i omegaBump (c * t) := fun c =>
    iteratedDeriv_comp_const_mul (omegaBump_contDiff.of_le (by exact_mod_cast le_top)) c
  refine ⟨2 ^ i * (1 + 2 ^ i) * M, fun k t => ?_⟩
  cases k with
  | zero =>
    simp only [dyadT, add_zero, Real.one_rpow, mul_one]
    have : omegaCut 0 = fun t => omegaBump (2 * t) := rfl
    rw [this, hsc, abs_mul, abs_pow, abs_two]
    calc (2:ℝ) ^ i * |iteratedDeriv i omegaBump (2 * t)| ≤ 2 ^ i * M := by gcongr; exact hM _
      _ = 2 ^ i * M * 1 := by ring
      _ ≤ 2 ^ i * M * (1 + 2 ^ i) := by
        gcongr
        linarith [pow_pos (two_pos (α := ℝ)) i]
      _ = 2 ^ i * (1 + 2 ^ i) * M := by ring
  | succ k =>
    have hp : (0:ℝ) < 2 ^ k := by positivity
    have : omegaCut (k + 1) = fun t => omegaBump ((2 ^ k)⁻¹ * t) - omegaBump (2 * (2 ^ k)⁻¹ * t) := by
      funext t; simp only [omegaCut]; congr 1 <;> congr 1 <;> field_simp
    have hcd : ∀ c : ℝ, ContDiffAt ℝ i (fun t => omegaBump (c * t)) t := fun c =>
      (omegaBump_contDiff.comp (contDiff_const.mul contDiff_id)).contDiffAt.of_le
        (by exact_mod_cast le_top)
    rw [this, iteratedDeriv_fun_sub (hcd _) (hcd _), congrFun (hsc _) t, congrFun (hsc _) t]
    simp only [dyadT]
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
    have h1 : |((2:ℝ) ^ k)⁻¹ ^ i * iteratedDeriv i omegaBump ((2 ^ k)⁻¹ * t) -
        (2 * (2 ^ k)⁻¹) ^ i * iteratedDeriv i omegaBump (2 * (2 ^ k)⁻¹ * t)| ≤
        ((2 ^ k)⁻¹ ^ i + (2 * (2 ^ k)⁻¹) ^ i) * M := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ ((2:ℝ) ^ k)⁻¹ ^ i),
        abs_of_nonneg (by positivity : (0:ℝ) ≤ (2 * ((2:ℝ) ^ k)⁻¹) ^ i), add_mul]
      gcongr <;> exact hM _
    refine h1.trans ?_
    have h2 : (1 + (2:ℝ) ^ k) ≤ 2 * 2 ^ k := by linarith [one_le_pow₀ (one_le_two (α := ℝ)) (n := k)]
    have h3 : ((1 + (2:ℝ) ^ k) ^ i)⁻¹ ≥ ((2 * 2 ^ k) ^ i)⁻¹ := by
      gcongr
    have h4 : ((2:ℝ) ^ k)⁻¹ ^ i + (2 * (2 ^ k)⁻¹) ^ i = (1 + 2 ^ i) * 2 ^ i * ((2 * 2 ^ k) ^ i)⁻¹ := by
      rw [mul_pow, mul_pow, inv_pow, mul_inv]
      field_simp
    rw [h4]
    calc (1 + 2 ^ i) * 2 ^ i * ((2 * 2 ^ k) ^ i)⁻¹ * M
        = 2 ^ i * (1 + 2 ^ i) * M * ((2 * 2 ^ k) ^ i)⁻¹ := by ring
      _ ≤ 2 ^ i * (1 + 2 ^ i) * M * ((1 + 2 ^ k) ^ i)⁻¹ := by gcongr

theorem omegaCut_continuous (k : ℕ) : Continuous (omegaCut k) :=
  (omegaCut_contDiff k).continuous

theorem line_continuous (σ : ℝ) : Continuous (fun y : ℝ => line σ y) := by
  unfold line; fun_prop

theorem gammaQuot_varpi_continuous (d L e : ℕ) :
    Continuous (fun y : ℝ => gammaQuot d L e (line constructionVarpi y)) :=
  gammaQuot_line_continuous d L e (by norm_num [constructionVarpi]) (by norm_num [constructionVarpi])

def kernelProfile (d L e k : ℕ) (y : ℝ) : ℂ :=
  gammaQuot d L e (line constructionVarpi y) * (omegaCut k y : ℂ)

theorem kernelProfile_continuous (d L e k : ℕ) : Continuous (kernelProfile d L e k) :=
  (gammaQuot_varpi_continuous d L e).mul (Complex.continuous_ofReal.comp (omegaCut_continuous k))

theorem kernelProfile_hasCompactSupport (d L e k : ℕ) : HasCompactSupport (kernelProfile d L e k) := by
  have h : HasCompactSupport (fun y => (omegaCut k y : ℂ)) :=
    (omegaCut_hasCompactSupport k).comp_left Complex.ofReal_zero
  exact h.mul_left

def kernelMoment (d L e k j : ℕ) (v : ℝ) : ℂ :=
  (1 / (2 * π)) • ∫ y : ℝ, (-(line constructionVarpi y)) ^ j *
    ((v : ℂ) ^ (-(line constructionVarpi y)) * kernelProfile d L e k y)

theorem kernelPiece_eq_moment (d L e k : ℕ) (v : ℝ) :
    kernelPiece d L e k v = kernelMoment d L e k 0 v := by
  unfold kernelPiece kernelMoment mellinInv kernelProfile
  congr 2
  funext y
  simp [line, smul_eq_mul]

theorem norm_ofReal_cpow_line {v : ℝ} (hv : 0 < v) (σ y : ℝ) :
    ‖(v : ℂ) ^ (-(line σ y))‖ = v ^ (-σ) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hv]
  simp

theorem kernelMoment_hasDerivAt (d L e k j : ℕ) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (kernelMoment d L e k j) (kernelMoment d L e k (j + 1) v / v) v := by
  set φ := kernelProfile d L e k
  have hφc : Continuous φ := kernelProfile_continuous d L e k
  have hφs : HasCompactSupport φ := kernelProfile_hasCompactSupport d L e k
  have hlc := line_continuous constructionVarpi
  set F : ℝ → ℝ → ℂ := fun w y => (-(line constructionVarpi y)) ^ j * ((w : ℂ) ^ (-(line constructionVarpi y)) * φ y)
  set F' : ℝ → ℝ → ℂ := fun w y =>
    (-(line constructionVarpi y)) ^ j * ((-(line constructionVarpi y)) * (w : ℂ) ^ (-(line constructionVarpi y) - 1) * φ y)
  have hcpow : ∀ w : ℝ, 0 < w → ∀ c : ℂ, HasDerivAt (fun x : ℝ => (x : ℂ) ^ c) (c * (w : ℂ) ^ (c - 1)) w := by
    intro w hw c
    have h := ((hasDerivAt_id (w : ℂ)).cpow_const (c := c)
      (by simpa using Complex.ofReal_mem_slitPlane.mpr hw)).comp_ofReal
    simpa using h
  have hFc : ∀ w : ℝ, 0 < w → Continuous (F w) := by
    intro w hw
    have hw0 : (w : ℂ) ≠ 0 := by exact_mod_cast hw.ne'
    exact ((hlc.neg).pow j).mul ((hlc.neg.const_cpow (Or.inl hw0)).mul hφc)
  have hF's : ∀ w, HasCompactSupport (F' w) := fun w => (hφs.mul_left).mul_left
  have hball : Metric.ball v (v / 2) ∈ nhds v := Metric.ball_mem_nhds v (half_pos hv)
  have hpos : ∀ w ∈ Metric.ball v (v / 2), v / 2 < w := by
    intro w hw
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hw
    linarith [hw.1]
  set bound : ℝ → ℝ := fun y => (v / 2) ^ (-constructionVarpi - 1) * (‖line constructionVarpi y‖ ^ (j + 1) * ‖φ y‖)
  have hbc : Continuous bound := continuous_const.mul (((continuous_norm.comp hlc).pow _).mul hφc.norm)
  have hbs : HasCompactSupport bound := (hφs.norm.mul_left).mul_left
  have hmeas : ∀ᶠ w in nhds v, AEStronglyMeasurable (F w) volume := by
    filter_upwards [Ioi_mem_nhds hv] with w hw
    exact (hFc w hw).aestronglyMeasurable
  have hint : Integrable (F v) volume :=
    (hFc v hv).integrable_of_hasCompactSupport ((hφs.mul_left).mul_left)
  have hv0 : (v : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  have hF'c : Continuous (F' v) :=
    ((hlc.neg).pow j).mul ((hlc.neg.mul ((hlc.neg.sub continuous_const).const_cpow (Or.inl hv0))).mul hφc)
  have hbd : ∀ y : ℝ, ∀ w ∈ Metric.ball v (v / 2), ‖F' w y‖ ≤ bound y := by
    intro y w hw
    have hw' := hpos w hw
    have hw0 : 0 < w := by linarith
    simp only [F', bound]
    simp only [norm_mul, norm_pow, norm_neg]
    have hc : ‖(w : ℂ) ^ (-(line constructionVarpi y) - 1)‖ = w ^ (-constructionVarpi - 1) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hw0]
      simp
    rw [hc]
    have hr : w ^ (-constructionVarpi - 1) ≤ (v / 2) ^ (-constructionVarpi - 1) :=
      Real.rpow_le_rpow_of_nonpos (half_pos hv) hw'.le (by norm_num [constructionVarpi])
    calc ‖line constructionVarpi y‖ ^ j * (‖line constructionVarpi y‖ * w ^ (-constructionVarpi - 1) * ‖φ y‖)
        = w ^ (-constructionVarpi - 1) * (‖line constructionVarpi y‖ ^ (j + 1) * ‖φ y‖) := by ring
      _ ≤ (v / 2) ^ (-constructionVarpi - 1) * (‖line constructionVarpi y‖ ^ (j + 1) * ‖φ y‖) := by gcongr
  have hdf : ∀ y : ℝ, ∀ w ∈ Metric.ball v (v / 2), HasDerivAt (F · y) (F' w y) w := by
    intro y w hw
    have hw0 : 0 < w := by linarith [hpos w hw]
    have h := ((hcpow w hw0 (-(line constructionVarpi y))).mul_const (φ y)).const_mul ((-(line constructionVarpi y)) ^ j)
    convert h using 1
  obtain ⟨-, hder⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (F := F) (F' := F')
    (x₀ := v) (bound := bound) hball hmeas hint hF'c.aestronglyMeasurable
    (Eventually.of_forall hbd) (hbc.integrable_of_hasCompactSupport hbs) (Eventually.of_forall hdf)
  have hderiv := hder.const_smul (1 / (2 * π))
  have heq : (1 / (2 * π)) • ∫ y, F' v y = kernelMoment d L e k (j + 1) v / v := by
    unfold kernelMoment
    rw [smul_div_assoc, ← integral_div]
    congr 2
    funext y
    simp only [F', φ]
    rw [Complex.cpow_sub _ _ hv0, Complex.cpow_one]
    ring
  rw [heq] at hderiv
  exact hderiv

theorem kernelPiece_vDeriv_eq (d L e k j : ℕ) {v : ℝ} (hv : 0 < v) :
    (vDeriv^[j]) (kernelPiece d L e k) v = kernelMoment d L e k j v := by
  induction j generalizing v with
  | zero => exact kernelPiece_eq_moment d L e k v
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have he : (vDeriv^[j]) (kernelPiece d L e k) =ᶠ[nhds v] kernelMoment d L e k j := by
      filter_upwards [Ioi_mem_nhds hv] with w hw
      exact ih hw
    rw [show vDeriv ((vDeriv^[j]) (kernelPiece d L e k)) v =
      v * deriv ((vDeriv^[j]) (kernelPiece d L e k)) v from rfl,
      he.deriv_eq, (kernelMoment_hasDerivAt d L e k j hv).deriv]
    have hv0 : (v : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
    field_simp

theorem kernelPiece_vDeriv_hasDerivAt (d L e k j : ℕ) {v : ℝ} (hv : 0 < v) :
    HasDerivAt ((vDeriv^[j]) (kernelPiece d L e k)) (deriv ((vDeriv^[j]) (kernelPiece d L e k)) v) v := by
  have he : (vDeriv^[j]) (kernelPiece d L e k) =ᶠ[nhds v] kernelMoment d L e k j := by
    filter_upwards [Ioi_mem_nhds hv] with w hw
    exact kernelPiece_vDeriv_eq d L e k j hw
  exact hasDerivAt_deriv_iff.mpr
    ((kernelMoment_hasDerivAt d L e k j hv).differentiableAt.congr_of_eventuallyEq he)

theorem recKernel_hasSum {d : ℕ} (hd : 3 ≤ d) {L : ℕ} (hL : 1 ≤ L) (e : ℕ) {v : ℝ} (hv : 0 < v) :
    HasSum (fun k => kernelPiece d L e k v) (recKernel d L e v) := by
  rw [recKernel_ofReal d L e hv]
  have hk : ∀ k, kernelPiece d L e k v = (1 / (2 * π)) • ∫ y : ℝ,
      (v : ℂ) ^ (-(line constructionVarpi y)) * gammaQuot d L e (line constructionVarpi y) * (omegaCut k y : ℂ) := by
    intro k
    rw [kernelPiece_eq_moment]
    unfold kernelMoment kernelProfile
    simp only [pow_zero, one_mul, mul_assoc]
  have hm : mellinInv constructionVarpi (gammaQuot d L e) v = (1 / (2 * π)) • ∫ y : ℝ,
      (v : ℂ) ^ (-(line constructionVarpi y)) * gammaQuot d L e (line constructionVarpi y) := by
    unfold mellinInv line
    simp only [smul_eq_mul]
  simp only [hk, hm]
  apply HasSum.const_smul
  have hv0 : (v : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  have hlc := line_continuous constructionVarpi
  have hgc : Continuous (fun y : ℝ => (v : ℂ) ^ (-(line constructionVarpi y)) * gammaQuot d L e (line constructionVarpi y)) :=
    (hlc.neg.const_cpow (Or.inl hv0)).mul (gammaQuot_varpi_continuous d L e)
  have hnorm : ∀ y : ℝ, ‖(v : ℂ) ^ (-(line constructionVarpi y)) * gammaQuot d L e (line constructionVarpi y)‖ =
      v ^ (-constructionVarpi) * ‖gammaQuot d L e (line constructionVarpi y)‖ := by
    intro y
    rw [norm_mul, norm_ofReal_cpow_line hv]
  refine hasSum_integral_of_dominated_convergence
    (fun k y => ‖(v : ℂ) ^ (-(line constructionVarpi y)) * gammaQuot d L e (line constructionVarpi y)‖ * omegaCut k y)
    (fun k => (hgc.mul (Complex.continuous_ofReal.comp (omegaCut_continuous k))).aestronglyMeasurable)
    (fun k => Eventually.of_forall fun y => ?_) (Eventually.of_forall fun y => ?_) ?_
    (Eventually.of_forall fun y => ?_)
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (omegaCut_nonneg k y)]
  · exact (omegaCut_hasSum y).summable.mul_left _
  · have he : (fun y => ∑' k, ‖(v : ℂ) ^ (-(line constructionVarpi y)) * gammaQuot d L e (line constructionVarpi y)‖ *
        omegaCut k y) = fun y => v ^ (-constructionVarpi) * ‖gammaQuot d L e (line constructionVarpi y)‖ := by
      funext y
      rw [tsum_mul_left, (omegaCut_hasSum y).tsum_eq, mul_one, hnorm]
    rw [he]
    exact (gammaQuot_integrable hd hL e).norm.const_mul _
  · have h := (Complex.hasSum_ofReal.mpr (omegaCut_hasSum y)).mul_left
      ((v : ℂ) ^ (-(line constructionVarpi y)) * gammaQuot d L e (line constructionVarpi y))
    simpa using h

theorem kernelB_nonneg (d L k : ℕ) : 0 ≤ kernelB d L k := by
  unfold kernelB
  have := dyadT_nonneg k
  apply div_nonneg (le_min (by linarith) (by positivity)) (by positivity)

theorem kernelB_le {d : ℕ} (hd : 5 ≤ d) {L : ℕ} (hL : 1 ≤ L) (k : ℕ) :
    kernelB d L k ≤ (1 + dyadT k) ^ (1 / 2 - constructionEll d) := by
  have hT := dyadT_nonneg k
  set x := 1 + dyadT k with hx
  have hx0 : 0 < x := by linarith
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  set y := (L : ℝ) + dyadT k with hy
  have hxy : x ≤ y := by linarith
  have hy0 : 0 < y := by linarith
  set a : ℝ := 1 / 2 - constructionVarpi with ha
  have ha' : a = 499 / 1000 := by norm_num [a, constructionVarpi]
  set g : ℝ := ((d / 2 : ℕ) : ℝ) with hg
  set δ : ℝ := ((d % 2 : ℕ) : ℝ) with hδ
  have hg2 : 2 ≤ g := by
    have : 2 ≤ d / 2 := by omega
    rw [hg]; exact_mod_cast this
  have hd2 : δ + 2 * g = d := by
    rw [hg, hδ]; exact_mod_cast (show d % 2 + 2 * (d / 2) = d by omega)
  unfold kernelB
  rw [div_le_iff₀ (by positivity)]
  have key : y ^ (1 - 2 * g * a) ≤ x ^ (1 - 2 * g * a) :=
    Real.rpow_le_rpow_of_nonpos hx0 hxy (by rw [ha']; nlinarith)
  have e1 : y = y ^ (1 - 2 * g * a) * y ^ (2 * g * a) := by
    rw [← Real.rpow_add hy0]; simp
  have e2 : x ^ (1 / 2 - constructionEll d) * x ^ (δ * a) = x ^ (1 - 2 * g * a) * x ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
    congr 1
    unfold constructionEll
    rw [← hd2]
    ring
  calc min x (y * x ^ (-(1 / 2 : ℝ))) ≤ y * x ^ (-(1 / 2 : ℝ)) := min_le_right _ _
    _ = y ^ (1 - 2 * g * a) * y ^ (2 * g * a) * x ^ (-(1 / 2 : ℝ)) := by rw [← e1]
    _ ≤ x ^ (1 - 2 * g * a) * y ^ (2 * g * a) * x ^ (-(1 / 2 : ℝ)) := by gcongr
    _ = x ^ (1 / 2 - constructionEll d) * (y ^ (2 * g * a) * x ^ (δ * a)) := by
      rw [show x ^ (1 / 2 - constructionEll d) * (y ^ (2 * g * a) * x ^ (δ * a)) =
        x ^ (1 / 2 - constructionEll d) * x ^ (δ * a) * y ^ (2 * g * a) by ring, e2]
      ring

theorem recEps1_le {d : ℕ} (hd : 5 ≤ d) : constructionEps d ≤ 1 / 200000 := by
  have hd' : (5 : ℝ) ≤ d := by exact_mod_cast hd
  unfold constructionEps tau
  have h : (2000 : ℝ) ≤ 100 * d * (d - 1) := by nlinarith
  have h1 : 1 / (100 * (d : ℝ) * (d - 1)) ≤ 1 / 2000 := one_div_le_one_div_of_le (by norm_num) h
  linarith

theorem recEps1_pos {d : ℕ} (hd : 5 ≤ d) : 0 < constructionEps d := by
  have hd' : (5 : ℝ) ≤ d := by exact_mod_cast hd
  unfold constructionEps tau
  have : 0 < 100 * (d : ℝ) * (d - 1) := by nlinarith
  positivity

theorem min_sq_le_rpow {u : ℝ} (hu : 0 < u) : min (u ^ 2) u ≤ u ^ (199 / 100 : ℝ) := by
  rcases le_total u 1 with h | h
  · refine (min_le_left _ _).trans ?_
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge hu h (by norm_num)
  · exact (min_le_right _ _).trans (Real.self_le_rpow_of_one_le h (by norm_num))

theorem kernelB_sum {d : ℕ} (hd : 5 ≤ d) : ∃ C : ℝ, ∀ L : ℕ, 1 ≤ L → ∀ l : ℝ, 0 < l → l ≤ 1 →
    Summable (fun k => (1 + dyadT k) ^ constructionEps d * kernelB d L k *
      min ((l * (1 + dyadT k)) ^ 2) (l * (1 + dyadT k))) ∧
    ∑' k, (1 + dyadT k) ^ constructionEps d * kernelB d L k *
      min ((l * (1 + dyadT k)) ^ 2) (l * (1 + dyadT k)) ≤ C * l ^ (199 / 100 : ℝ) := by
  set γ : ℝ := constructionEps d + (1 / 2 - constructionEll d) + 199 / 100 with hγdef
  have hd' : (5 : ℝ) ≤ d := by exact_mod_cast hd
  have hγ : γ < 0 := by
    have := recEps1_le hd
    unfold constructionEll at hγdef
    rw [hγdef]
    norm_num [constructionVarpi]
    nlinarith
  have hq0 : 0 < (2 : ℝ) ^ γ := by positivity
  have hq1 : (2 : ℝ) ^ γ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hγ
  refine ⟨(2 : ℝ) ^ (-γ) * (1 - 2 ^ γ)⁻¹, fun L hL l hl0 hl1 => ?_⟩
  set f : ℕ → ℝ := fun k => (1 + dyadT k) ^ constructionEps d * kernelB d L k *
      min ((l * (1 + dyadT k)) ^ 2) (l * (1 + dyadT k))
  have hb : ∀ k, 0 ≤ f k ∧ f k ≤ l ^ (199 / 100 : ℝ) * ((2 : ℝ) ^ (-γ) * ((2 : ℝ) ^ γ) ^ k) := by
    intro k
    have hT := dyadT_nonneg k
    set x := 1 + dyadT k with hx
    have hx0 : 0 < x := by linarith
    have hB0 := kernelB_nonneg d L k
    have hm0 : 0 ≤ min ((l * x) ^ 2) (l * x) := le_min (by positivity) (by positivity)
    refine ⟨by positivity, ?_⟩
    have h1 : f k ≤ x ^ constructionEps d * x ^ (1 / 2 - constructionEll d) * (l ^ (199 / 100 : ℝ) * x ^ (199 / 100 : ℝ)) := by
      have hm := min_sq_le_rpow (mul_pos hl0 hx0)
      rw [Real.mul_rpow hl0.le hx0.le] at hm
      exact mul_le_mul (mul_le_mul_of_nonneg_left (kernelB_le hd hL k) (by positivity)) hm hm0
        (by positivity)
    have h2 : x ^ constructionEps d * x ^ (1 / 2 - constructionEll d) * (l ^ (199 / 100 : ℝ) * x ^ (199 / 100 : ℝ)) =
        l ^ (199 / 100 : ℝ) * x ^ γ := by
      rw [hγdef, Real.rpow_add hx0, Real.rpow_add hx0]
      ring
    have hxl : (2 : ℝ) ^ k / 2 ≤ x := dyadT_lower k
    have h3 : x ^ γ ≤ ((2 : ℝ) ^ k / 2) ^ γ := Real.rpow_le_rpow_of_nonpos (by positivity) hxl hγ.le
    have h4 : ((2 : ℝ) ^ k / 2) ^ γ = (2 : ℝ) ^ (-γ) * ((2 : ℝ) ^ γ) ^ k := by
      rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_natCast, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num), Real.rpow_neg (by norm_num),
        mul_comm (k : ℝ) γ]
      ring
    rw [h4] at h3
    calc f k ≤ l ^ (199 / 100 : ℝ) * x ^ γ := h2 ▸ h1
      _ ≤ l ^ (199 / 100 : ℝ) * ((2 : ℝ) ^ (-γ) * ((2 : ℝ) ^ γ) ^ k) := by gcongr
  have hs : Summable (fun k : ℕ => l ^ (199 / 100 : ℝ) * ((2 : ℝ) ^ (-γ) * ((2 : ℝ) ^ γ) ^ k)) :=
    ((summable_geometric_of_lt_one hq0.le hq1).mul_left _).mul_left _
  have hfs : Summable f := Summable.of_nonneg_of_le (fun k => (hb k).1) (fun k => (hb k).2) hs
  refine ⟨hfs, ?_⟩
  calc ∑' k, f k ≤ ∑' k : ℕ, l ^ (199 / 100 : ℝ) * ((2 : ℝ) ^ (-γ) * ((2 : ℝ) ^ γ) ^ k) :=
        Summable.tsum_le_tsum (fun k => (hb k).2) hfs hs
    _ = (2 : ℝ) ^ (-γ) * (1 - 2 ^ γ)⁻¹ * l ^ (199 / 100 : ℝ) := by
      rw [tsum_mul_left, tsum_mul_left, tsum_geometric_of_lt_one hq0.le hq1]
      ring

end Selberg
