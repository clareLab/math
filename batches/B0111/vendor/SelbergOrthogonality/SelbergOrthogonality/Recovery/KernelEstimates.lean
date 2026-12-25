module

public import SelbergOrthogonality.Recovery.KernelBase
public import SelbergOrthogonality.Recovery.GammaPhase
public import SelbergOrthogonality.Recovery.NonStationary
public import SelbergOrthogonality.OscillationPhaseBounds
public import Mathlib.Analysis.Complex.Liouville

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate

namespace Selberg

theorem omegaBump_neg (t : ℝ) : omegaBump (-t) = omegaBump t := by
  simp [omegaBump]

theorem omegaCut_neg (k : ℕ) (t : ℝ) : omegaCut k (-t) = omegaCut k t := by
  cases k with
  | zero => simp only [omegaCut, mul_neg, omegaBump_neg]
  | succ k => simp only [omegaCut, neg_div, mul_neg, omegaBump_neg]

def kernelIntegrand (d L e k j : ℕ) (v y : ℝ) : ℂ :=
  (-(line constructionVarpi y)) ^ j * ((v : ℂ) ^ (-(line constructionVarpi y)) * kernelProfile d L e k y)

theorem kernelMoment_eq (d L e k j : ℕ) (v : ℝ) :
    kernelMoment d L e k j v = (1 / (2 * Real.pi)) • ∫ y : ℝ, kernelIntegrand d L e k j v y := rfl

theorem cpow_line_continuous {v : ℝ} (hv : 0 < v) :
    Continuous (fun y : ℝ => (v : ℂ) ^ (-(line constructionVarpi y))) := by
  have hv0 : (v : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  exact (line_continuous constructionVarpi).neg.const_cpow (Or.inl hv0)

theorem kernelIntegrand_continuous (d L e k j : ℕ) {v : ℝ} (hv : 0 < v) :
    Continuous (kernelIntegrand d L e k j v) := by
  unfold kernelIntegrand
  exact ((line_continuous constructionVarpi).neg.pow j).mul
    ((cpow_line_continuous hv).mul (kernelProfile_continuous d L e k))

theorem line_neg (σ y : ℝ) : line σ (-y) = conj (line σ y) := by
  unfold line
  apply Complex.ext <;> simp

theorem cpow_conj_ofReal {v : ℝ} (hv : 0 < v) (z : ℂ) :
    (v : ℂ) ^ (conj z) = conj ((v : ℂ) ^ z) := by
  have hv0 : (v : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  rw [Complex.cpow_def_of_ne_zero hv0, Complex.cpow_def_of_ne_zero hv0, ← Complex.exp_conj,
    map_mul, ← Complex.ofReal_log hv.le, Complex.conj_ofReal]

theorem kernelIntegrand_neg (d L e k j : ℕ) {v : ℝ} (hv : 0 < v) (y : ℝ) :
    kernelIntegrand d L e k j v (-y) = conj (kernelIntegrand d L e k j v y) := by
  unfold kernelIntegrand kernelProfile
  rw [line_neg, omegaCut_neg, gammaQuot_conj, ← map_neg, cpow_conj_ofReal hv]
  simp only [map_mul, map_pow, map_neg, Complex.conj_ofReal]

theorem kernelIntegrand_ne_zero {d L e k j : ℕ} {v y : ℝ} (h : kernelIntegrand d L e k j v y ≠ 0) :
    omegaCut k y ≠ 0 := by
  intro h0
  apply h
  simp [kernelIntegrand, kernelProfile, h0]

theorem integral_symm_le {F : ℝ → ℂ} (hF : Continuous F) (hsym : ∀ y, F (-y) = conj (F y))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hsupp : ∀ y, F y ≠ 0 → a < |y| ∧ |y| < b) :
    ‖∫ y, F y‖ ≤ 2 * ‖∫ y in a..b, F y‖ := by
  have hz : ∀ y, (|y| ≤ a ∨ b ≤ |y|) → F y = 0 := by
    intro y hy
    by_contra h
    have := hsupp y h
    rcases hy with h1 | h1 <;> linarith [this.1, this.2]
  have hsub : Function.support F ⊆ Ioc (-b) b := by
    intro y hy
    have := hsupp y hy
    have h2 := abs_lt.mp this.2
    exact ⟨h2.1, h2.2.le⟩
  have h1 : ∫ y, F y = ∫ y in (-b)..b, F y :=
    (intervalIntegral.integral_eq_integral_of_support_subset hsub).symm
  have hi : ∀ c d : ℝ, IntervalIntegrable F volume c d := fun c d => hF.intervalIntegrable c d
  have h2 : ∫ y in (-b)..b, F y =
      (∫ y in (-b)..(-a), F y) + (∫ y in (-a)..a, F y) + ∫ y in a..b, F y := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _),
      intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)]
  have h3 : ∫ y in (-a)..a, F y = 0 := by
    have : ∫ y in (-a)..a, F y = ∫ y in (-a)..a, (0 : ℂ) := by
      refine intervalIntegral.integral_congr (fun y hy => ?_)
      rw [uIcc_of_le (by linarith)] at hy
      exact hz y (Or.inl (abs_le.mpr ⟨hy.1, hy.2⟩))
    rw [this, intervalIntegral.integral_zero]
  have h4 : ∫ y in (-b)..(-a), F y = conj (∫ y in a..b, F y) := by
    rw [← intervalIntegral.integral_comp_neg]
    simp_rw [hsym]
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab, integral_conj]
  rw [h1, h2, h3, h4, add_zero]
  calc ‖conj (∫ y in a..b, F y) + ∫ y in a..b, F y‖
      ≤ ‖conj (∫ y in a..b, F y)‖ + ‖∫ y in a..b, F y‖ := norm_add_le _ _
    _ = 2 * ‖∫ y in a..b, F y‖ := by rw [Complex.norm_conj]; ring

theorem integral_eq_interval_of_support {F : ℝ → ℂ} {b : ℝ}
    (hsupp : ∀ y, F y ≠ 0 → |y| < b) : ∫ y, F y = ∫ y in (-b)..b, F y := by
  have hsub : Function.support F ⊆ Ioc (-b) b := by
    intro y hy
    have h2 := abs_lt.mp (hsupp y hy)
    exact ⟨h2.1, h2.2.le⟩
  exact (intervalIntegral.integral_eq_integral_of_support_subset hsub).symm

def kernelAmp (j k : ℕ) (y : ℝ) : ℂ := (-(line constructionVarpi y)) ^ j * (omegaCut k y : ℂ)

theorem affine_pow_iteratedDeriv (c0 c1 : ℂ) (j : ℕ) : ∀ i : ℕ,
    iteratedDeriv i (fun y : ℝ => (c0 + c1 * (y : ℂ)) ^ j) =
      fun y : ℝ => (j.descFactorial i : ℂ) * c1 ^ i * (c0 + c1 * (y : ℂ)) ^ (j - i) := by
  intro i
  induction i with
  | zero => funext y; simp
  | succ i ih =>
    rw [iteratedDeriv_succ, ih]
    funext y
    have h0 : HasDerivAt (fun y : ℝ => c0 + c1 * (y : ℂ)) c1 y := by
      have := (((hasDerivAt_id (y : ℂ)).const_mul c1).const_add c0).comp_ofReal
      simpa using this
    have h1 : HasDerivAt (fun y : ℝ => (c0 + c1 * (y : ℂ)) ^ (j - i))
        (((j - i : ℕ) : ℂ) * (c0 + c1 * (y : ℂ)) ^ (j - i - 1) * c1) y := h0.pow (j - i)
    rw [(h1.const_mul ((j.descFactorial i : ℂ) * c1 ^ i)).deriv, Nat.descFactorial_succ, Nat.sub_sub]
    push_cast
    ring

theorem kernelPoly_eq (j : ℕ) : (fun y : ℝ => (-(line constructionVarpi y)) ^ j) =
    fun y : ℝ => ((-(constructionVarpi : ℂ)) + (-Complex.I) * (y : ℂ)) ^ j := by
  funext y
  unfold line
  ring

theorem kernelPoly_iteratedDeriv_bound (j i : ℕ) (y : ℝ) :
    ‖iteratedDeriv i (fun y : ℝ => (-(line constructionVarpi y)) ^ j) y‖ ≤
      (j.descFactorial i : ℝ) * (1 + |y|) ^ (j - i) := by
  rw [kernelPoly_eq, affine_pow_iteratedDeriv]
  rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_neg, Complex.norm_I, one_pow, mul_one,
    Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply pow_le_pow_left₀ (norm_nonneg _)
  have h : -(constructionVarpi : ℂ) + -Complex.I * (y : ℂ) = -(line constructionVarpi y) := by unfold line; ring
  rw [h, norm_neg]
  have := Complex.norm_le_abs_re_add_abs_im (line constructionVarpi y)
  simp only [line_re, line_im] at this
  have h2 : |constructionVarpi| ≤ 1 := by norm_num [constructionVarpi, abs_of_pos]
  linarith

theorem iteratedDeriv_ofReal_comp {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (i : ℕ) :
    iteratedDeriv i (fun y : ℝ => (f y : ℂ)) = fun y : ℝ => ((iteratedDeriv i f y : ℝ) : ℂ) := by
  induction i with
  | zero => funext y; simp
  | succ i ih =>
    rw [iteratedDeriv_succ, ih, iteratedDeriv_succ]
    funext y
    have hd : DifferentiableAt ℝ (iteratedDeriv i f) y :=
      (hf.differentiable_iteratedDeriv i (by exact_mod_cast WithTop.coe_lt_top _)).differentiableAt
    exact hd.hasDerivAt.ofReal_comp.deriv

theorem kernelAmp_contDiff (j k : ℕ) : ContDiff ℝ ∞ (kernelAmp j k) := by
  unfold kernelAmp
  have h1 : ContDiff ℝ ∞ (fun y : ℝ => (-(line constructionVarpi y)) ^ j) := by
    rw [kernelPoly_eq]
    have : ContDiff ℝ ∞ (fun y : ℝ => -(constructionVarpi : ℂ) + -Complex.I * (y : ℂ)) :=
      contDiff_const.add (contDiff_const.mul Complex.ofRealCLM.contDiff)
    exact this.pow j
  have h2 : ContDiff ℝ ∞ (fun y : ℝ => (omegaCut k y : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (omegaCut_contDiff k)
  exact h1.mul h2

theorem kernelAmp_bound (j : ℕ) : ∃ cg : ℕ → ℝ, (∀ m, 0 ≤ cg m) ∧ ∀ k : ℕ, ∀ r : ℝ,
    (1 + dyadT k)⁻¹ ≤ r → ∀ y : ℝ, |y| ≤ 4 * (1 + dyadT k) → ∀ m : ℕ,
      ‖iteratedDeriv m (kernelAmp j k) y‖ ≤ cg m * (1 + dyadT k) ^ j * r ^ m := by
  have hω := fun i => omegaCut_deriv_bound i
  choose Cω hCω using hω
  have hCω0 : ∀ i, 0 ≤ Cω i := by
    intro i
    have h := hCω i 0 0
    have h1 : (0 : ℝ) < (1 + dyadT 0) ^ (-(i : ℝ)) := by
      have := dyadT_nonneg 0; positivity
    have h2 := abs_nonneg (iteratedDeriv i (omegaCut 0) 0)
    by_contra hc
    push Not at hc
    nlinarith
  refine ⟨fun m => ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * ((j ^ i : ℝ) * 5 ^ j) * Cω (m - i),
    fun m => Finset.sum_nonneg (fun i _ => by have := hCω0 (m - i); positivity), ?_⟩
  intro k r hr y hy m
  set T := dyadT k
  have hT : 0 ≤ T := dyadT_nonneg k
  have hT1 : 0 < 1 + T := by linarith
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hp : ∀ i, ‖iteratedDeriv i (fun y : ℝ => (-(line constructionVarpi y)) ^ j) y‖ ≤
      ((j ^ i : ℝ) * 5 ^ j) * (1 + T) ^ j * r ^ i := by
    intro i
    refine (kernelPoly_iteratedDeriv_bound j i y).trans ?_
    by_cases hij : i ≤ j
    · have h1 : (j.descFactorial i : ℝ) ≤ (j : ℝ) ^ i := by exact_mod_cast Nat.descFactorial_le_pow j i
      have h2 : (1 + |y|) ^ (j - i) ≤ (5 * (1 + T)) ^ (j - i) :=
        pow_le_pow_left₀ (by positivity) (by linarith) _
      have h3 : (5 * (1 + T)) ^ (j - i) ≤ 5 ^ j * (1 + T) ^ j * r ^ i := by
        rw [mul_pow]
        have h4 : (5 : ℝ) ^ (j - i) ≤ 5 ^ j := pow_le_pow_right₀ (by norm_num) (Nat.sub_le j i)
        have h5 : (1 + T) ^ (j - i) = (1 + T) ^ j * ((1 + T)⁻¹) ^ i := by
          rw [inv_pow, pow_sub₀ _ hT1.ne' hij]
        have h6 : ((1 + T)⁻¹) ^ i ≤ r ^ i := pow_le_pow_left₀ (by positivity) hr i
        rw [h5]
        calc (5 : ℝ) ^ (j - i) * ((1 + T) ^ j * ((1 + T)⁻¹) ^ i)
            ≤ 5 ^ j * ((1 + T) ^ j * r ^ i) := by gcongr
          _ = 5 ^ j * (1 + T) ^ j * r ^ i := by ring
      calc (j.descFactorial i : ℝ) * (1 + |y|) ^ (j - i)
          ≤ (j : ℝ) ^ i * (5 * (1 + T)) ^ (j - i) := by gcongr
        _ ≤ (j : ℝ) ^ i * (5 ^ j * (1 + T) ^ j * r ^ i) := by gcongr
        _ = ((j ^ i : ℝ) * 5 ^ j) * (1 + T) ^ j * r ^ i := by ring
    · push Not at hij
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr hij]
      simp only [Nat.cast_zero, zero_mul]
      positivity
  have hq : ∀ i, ‖iteratedDeriv i (fun y : ℝ => (omegaCut k y : ℂ)) y‖ ≤ Cω i * r ^ i := by
    intro i
    rw [iteratedDeriv_ofReal_comp (omegaCut_contDiff k), Complex.norm_real, Real.norm_eq_abs]
    refine (hCω i k y).trans ?_
    apply mul_le_mul_of_nonneg_left _ (hCω0 i)
    rw [Real.rpow_neg hT1.le, Real.rpow_natCast, ← inv_pow]
    exact pow_le_pow_left₀ (by positivity) hr i
  have hpd : ContDiffAt ℝ m (fun y : ℝ => (-(line constructionVarpi y)) ^ j) y := by
    rw [kernelPoly_eq]
    have : ContDiff ℝ ∞ (fun y : ℝ => -(constructionVarpi : ℂ) + -Complex.I * (y : ℂ)) :=
      contDiff_const.add (contDiff_const.mul Complex.ofRealCLM.contDiff)
    exact (this.pow j).contDiffAt.of_le (by exact_mod_cast le_top)
  have hqd : ContDiffAt ℝ m (fun y : ℝ => (omegaCut k y : ℂ)) y :=
    (Complex.ofRealCLM.contDiff.comp (omegaCut_contDiff k)).contDiffAt.of_le
      (by exact_mod_cast le_top)
  have e1 : kernelAmp j k = fun y => (-(line constructionVarpi y)) ^ j * (omegaCut k y : ℂ) := rfl
  rw [e1, iteratedDeriv_fun_mul hpd hqd]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum (fun i hi => ?_)
  have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [norm_mul, norm_mul, Complex.norm_natCast]
  have hr' : r ^ i * r ^ (m - i) = r ^ m := by rw [← pow_add, Nat.add_sub_cancel' hi']
  calc (m.choose i : ℝ) * ‖iteratedDeriv i (fun y : ℝ => (-(line constructionVarpi y)) ^ j) y‖ *
        ‖iteratedDeriv (m - i) (fun y : ℝ => (omegaCut k y : ℂ)) y‖
      ≤ (m.choose i : ℝ) * (((j ^ i : ℝ) * 5 ^ j) * (1 + T) ^ j * r ^ i) *
          (Cω (m - i) * r ^ (m - i)) := by
        apply mul_le_mul _ (hq _) (norm_nonneg _)
        · have := hp i; positivity
        · exact mul_le_mul_of_nonneg_left (hp i) (Nat.cast_nonneg _)
    _ = (m.choose i : ℝ) * ((j ^ i : ℝ) * 5 ^ j) * Cω (m - i) * (1 + T) ^ j * (r ^ i * r ^ (m - i)) := by
        ring
    _ = (m.choose i : ℝ) * ((j ^ i : ℝ) * 5 ^ j) * Cω (m - i) * (1 + T) ^ j * r ^ m := by rw [hr']

theorem line_hasDerivAt (σ y : ℝ) : HasDerivAt (fun t : ℝ => line σ t) Complex.I y := by
  have h := (((hasDerivAt_id (y : ℂ)).mul_const Complex.I).const_add (σ : ℂ)).comp_ofReal
  simpa [line] using h

theorem line_mem_slitPlane (y : ℝ) : line constructionVarpi y ∈ Complex.slitPlane :=
  mem_slitPlane_of_re_pos (by simp [constructionVarpi])

theorem one_sub_line_mem_slitPlane (y : ℝ) : 1 - line constructionVarpi y ∈ Complex.slitPlane :=
  mem_slitPlane_of_re_pos (by simp [constructionVarpi]; norm_num)

theorem gammaQuot_line_hasDerivAt (d L e : ℕ) (y : ℝ) :
    HasDerivAt (fun t : ℝ => gammaQuot d L e (line constructionVarpi t))
      (gammaPhase d L e (line constructionVarpi y) * gammaQuot d L e (line constructionVarpi y) * Complex.I) y :=
  (gammaQuot_hasDerivAt d L e (line_mem_slitPlane y) (one_sub_line_mem_slitPlane y)).comp y
    (line_hasDerivAt constructionVarpi y)

theorem gammaPhase_line_hasDerivAt (d L e : ℕ) (y : ℝ) :
    HasDerivAt (fun t : ℝ => gammaPhase d L e (line constructionVarpi t))
      (gammaPhase2 d L e (line constructionVarpi y) * Complex.I) y :=
  (gammaPhase_hasDerivAt d L e (line_mem_slitPlane y) (one_sub_line_mem_slitPlane y)).comp y
    (line_hasDerivAt constructionVarpi y)

theorem gammaPhase_line_continuous (d L e : ℕ) :
    Continuous (fun t : ℝ => gammaPhase d L e (line constructionVarpi t)) :=
  continuous_iff_continuousAt.mpr fun y => (gammaPhase_line_hasDerivAt d L e y).continuousAt

theorem cpow_line_hasDerivAt {v : ℝ} (hv : 0 < v) (y : ℝ) :
    HasDerivAt (fun t : ℝ => (v : ℂ) ^ (-(line constructionVarpi t)))
      ((v : ℂ) ^ (-(line constructionVarpi y)) * (Real.log v : ℂ) * (-Complex.I)) y := by
  have hv0 : (v : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  have h1 : HasDerivAt (fun z : ℂ => (v : ℂ) ^ z)
      ((v : ℂ) ^ (-(line constructionVarpi y)) * Complex.log v) (-(line constructionVarpi y)) :=
    (Complex.hasStrictDerivAt_const_cpow (Or.inl hv0)).hasDerivAt
  have h2 := h1.comp y (line_hasDerivAt constructionVarpi y).neg
  rw [Complex.ofReal_log hv.le]
  exact h2

def kernelWave (d L e : ℕ) (v y : ℝ) : ℂ :=
  (v : ℂ) ^ (-(line constructionVarpi y)) * gammaQuot d L e (line constructionVarpi y)

theorem kernelWave_hasDerivAt (d L e : ℕ) {v : ℝ} (hv : 0 < v) (y : ℝ) :
    HasDerivAt (kernelWave d L e v)
      (Complex.I * (gammaPhase d L e (line constructionVarpi y) - (Real.log v : ℂ)) * kernelWave d L e v y) y := by
  have h := (cpow_line_hasDerivAt hv y).mul (gammaQuot_line_hasDerivAt d L e y)
  have e1 : kernelWave d L e v = fun t => (v : ℂ) ^ (-(line constructionVarpi t)) * gammaQuot d L e (line constructionVarpi t) :=
    rfl
  rw [e1]
  convert h using 1
  ring

theorem kernelWave_continuous (d L e : ℕ) {v : ℝ} (hv : 0 < v) : Continuous (kernelWave d L e v) :=
  continuous_iff_continuousAt.mpr fun y => (kernelWave_hasDerivAt d L e hv y).continuousAt

theorem kernelWave_norm (d L e : ℕ) {v : ℝ} (hv : 0 < v) (y : ℝ) :
    ‖kernelWave d L e v y‖ = v ^ (-constructionVarpi) * ‖gammaQuot d L e (line constructionVarpi y)‖ := by
  unfold kernelWave
  rw [norm_mul, norm_ofReal_cpow_line hv]

theorem kernelIntegrand_eq (d L e k j : ℕ) (v y : ℝ) :
    kernelIntegrand d L e k j v y = kernelAmp j k y * kernelWave d L e v y := by
  unfold kernelIntegrand kernelAmp kernelWave kernelProfile
  ring

def kernelQ (d L e : ℕ) (u : ℝ) (w : ℂ) : ℂ :=
  (Complex.I * (gammaPhase d L e ((constructionVarpi : ℂ) + w * Complex.I) - u))⁻¹

theorem iteratedDeriv_ofReal_eq_of_analytic {F : ℂ → ℂ} {O : Set ℂ} (hO : IsOpen O)
    (hF : AnalyticOnNhd ℂ F O) (m : ℕ) : ∀ y : ℝ, (y : ℂ) ∈ O →
      iteratedDeriv m (fun t : ℝ => F t) y = iteratedDeriv m F y := by
  induction m with
  | zero => intro y _; simp
  | succ m ih =>
    intro y hy
    have hO' : IsOpen ((fun t : ℝ => (t : ℂ)) ⁻¹' O) := hO.preimage Complex.continuous_ofReal
    have he : iteratedDeriv m (fun t : ℝ => F t) =ᶠ[𝓝 y] fun t : ℝ => iteratedDeriv m F t := by
      filter_upwards [hO'.mem_nhds hy] with t ht using ih t ht
    rw [iteratedDeriv_succ, he.deriv_eq, iteratedDeriv_succ]
    have hd : DifferentiableAt ℂ (iteratedDeriv m F) y := by
      rw [iteratedDeriv_eq_iterate]
      exact ((hF.iterated_deriv m) y hy).differentiableAt
    exact hd.hasDerivAt.comp_ofReal.deriv

theorem contDiffAt_ofReal_of_analytic {F : ℂ → ℂ} {z : ℝ} (hF : AnalyticAt ℂ F z) :
    ContDiffAt ℝ ∞ (fun t : ℝ => F t) z := by
  have h1 : ContDiffAt ℂ ∞ F (z : ℂ) := hF.contDiffAt
  have h2 : ContDiffAt ℝ ∞ F (z : ℂ) := h1.restrict_scalars ℝ
  have h3 : ContDiffAt ℝ ∞ (fun t : ℝ => (t : ℂ)) z := Complex.ofRealCLM.contDiff.contDiffAt
  exact h2.comp z h3

theorem kernelQ_bounds (d L e : ℕ) {u c C0 ρ : ℝ} (hρ : 0 < ρ) (hu0 : 0 < |u - c|)
    (hu : 2 * C0 ≤ |u - c|) {y : ℝ}
    (hS : ∀ w ∈ Metric.closedBall (y : ℂ) ρ,
      (constructionVarpi : ℂ) + w * Complex.I ∈ Complex.slitPlane ∧
      1 - ((constructionVarpi : ℂ) + w * Complex.I) ∈ Complex.slitPlane ∧
      ‖gammaPhase d L e ((constructionVarpi : ℂ) + w * Complex.I) - c‖ ≤ C0) :
    ContDiffAt ℝ ∞ (fun t : ℝ => kernelQ d L e u t) y ∧
      ∀ m : ℕ, ‖iteratedDeriv m (fun t : ℝ => kernelQ d L e u t) y‖ ≤
        m.factorial * (2 / |u - c|) * (1 / ρ) ^ m := by
  set φ : ℂ → ℂ := fun w => gammaPhase d L e ((constructionVarpi : ℂ) + w * Complex.I)
  set O1 : Set ℂ := {w | (constructionVarpi : ℂ) + w * Complex.I ∈ Complex.slitPlane ∧
    1 - ((constructionVarpi : ℂ) + w * Complex.I) ∈ Complex.slitPlane}
  have hcont1 : Continuous (fun w : ℂ => (constructionVarpi : ℂ) + w * Complex.I) := by fun_prop
  have hO1 : IsOpen O1 :=
    (Complex.isOpen_slitPlane.preimage hcont1).inter
      (Complex.isOpen_slitPlane.preimage (continuous_const.sub hcont1))
  have hφd : ∀ w ∈ O1, HasDerivAt φ (gammaPhase2 d L e ((constructionVarpi : ℂ) + w * Complex.I) * Complex.I) w := by
    intro w hw
    have h1 : HasDerivAt (fun w : ℂ => (constructionVarpi : ℂ) + w * Complex.I) Complex.I w := by
      simpa using ((hasDerivAt_id w).mul_const Complex.I).const_add (constructionVarpi : ℂ)
    exact (gammaPhase_hasDerivAt d L e hw.1 hw.2).comp w h1
  have hφc : ContinuousOn φ O1 := fun w hw => (hφd w hw).continuousAt.continuousWithinAt
  set O : Set ℂ := O1 ∩ φ ⁻¹' {(u : ℂ)}ᶜ
  have hO : IsOpen O := hφc.isOpen_inter_preimage hO1 isOpen_compl_singleton
  have hQd : DifferentiableOn ℂ (kernelQ d L e u) O := by
    intro w hw
    have hne : Complex.I * (φ w - u) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (sub_ne_zero.mpr hw.2)
    have h1 := (((hφd w hw.1).differentiableAt.sub_const (u : ℂ)).const_mul Complex.I).inv hne
    exact h1.differentiableWithinAt
  have hQa : AnalyticOnNhd ℂ (kernelQ d L e u) O := hQd.analyticOnNhd hO
  have hcu : ‖(c : ℂ) - u‖ = |u - c| := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
  have hfar : ∀ w ∈ Metric.closedBall (y : ℂ) ρ, |u - c| / 2 ≤ ‖φ w - u‖ := by
    intro w hw
    have h1 := (hS w hw).2.2
    have h2 : ‖(c : ℂ) - u‖ ≤ ‖φ w - u‖ + ‖φ w - c‖ := by
      calc ‖(c : ℂ) - u‖ = ‖(φ w - u) - (φ w - c)‖ := by ring_nf
        _ ≤ ‖φ w - u‖ + ‖φ w - c‖ := norm_sub_le _ _
    rw [hcu] at h2
    linarith
  have hball : Metric.closedBall (y : ℂ) ρ ⊆ O := by
    intro w hw
    refine ⟨⟨(hS w hw).1, (hS w hw).2.1⟩, ?_⟩
    intro h
    have h1 := hfar w hw
    simp only [mem_singleton_iff] at h
    rw [h, sub_self, norm_zero] at h1
    linarith
  have hy : (y : ℂ) ∈ O := hball (Metric.mem_closedBall_self hρ.le)
  refine ⟨contDiffAt_ofReal_of_analytic (hQa _ hy), fun m => ?_⟩
  rw [iteratedDeriv_ofReal_eq_of_analytic hO hQa m y hy]
  have hsphere : ∀ w ∈ Metric.sphere (y : ℂ) ρ, ‖kernelQ d L e u w‖ ≤ 2 / |u - c| := by
    intro w hw
    have hw' : w ∈ Metric.closedBall (y : ℂ) ρ := Metric.sphere_subset_closedBall hw
    have h1 := hfar w hw'
    have h2 : 0 < ‖φ w - u‖ := lt_of_lt_of_le (by positivity) h1
    unfold kernelQ
    rw [norm_inv, norm_mul, Complex.norm_I, one_mul]
    rw [inv_le_comm₀ h2 (by positivity), inv_div]
    exact h1
  have hC := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m hρ
    (hQd.diffContOnCl_ball hball) hsphere
  calc ‖iteratedDeriv m (kernelQ d L e u) (y : ℂ)‖ ≤ m.factorial * (2 / |u - c|) / ρ ^ m := hC
    _ = m.factorial * (2 / |u - c|) * (1 / ρ) ^ m := by rw [one_div_pow, ← div_eq_mul_one_div]

theorem dyadT_one_le {k : ℕ} (hk : 1 ≤ k) : 1 ≤ dyadT k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  simp only [dyadT]
  exact one_le_pow₀ (by norm_num)

def kernelDen (d L k : ℕ) : ℝ :=
  ((L : ℝ) + dyadT k) ^ (2 * ((d / 2 : ℕ) : ℝ) * (1 / 2 - constructionVarpi)) *
    (1 + dyadT k) ^ (((d % 2 : ℕ) : ℝ) * (1 / 2 - constructionVarpi))

theorem kernelB_eq (d L k : ℕ) : kernelB d L k =
    min (1 + dyadT k) (((L : ℝ) + dyadT k) * (1 + dyadT k) ^ (-(1 / 2 : ℝ))) / kernelDen d L k :=
  rfl

theorem kernelDen_pos (d : ℕ) {L : ℕ} (hL : 1 ≤ L) (k : ℕ) : 0 < kernelDen d L k := by
  have hT := dyadT_nonneg k
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  unfold kernelDen
  exact mul_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_pos_of_pos (by linarith) _)

theorem rpow_neg_le_of_div {X Z a : ℝ} (hX : 0 < X) (hZ : X / 8 ≤ Z) (ha : 0 ≤ a) :
    Z ^ (-a) ≤ 8 ^ a * (X ^ a)⁻¹ := by
  have h8 : 0 < X / 8 := by positivity
  calc Z ^ (-a) ≤ (X / 8) ^ (-a) := Real.rpow_le_rpow_of_nonpos h8 hZ (by linarith)
    _ = 8 ^ a * (X ^ a)⁻¹ := by
      rw [Real.rpow_neg h8.le, Real.div_rpow hX.le (by norm_num), inv_div, div_eq_mul_inv]

theorem gammaQuot_den_bound (d : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ L e : ℕ, 1 ≤ L → ∀ k : ℕ, ∀ y : ℝ,
    (1 + dyadT k ≤ 8 * |y| ∨ dyadT k = 0) →
      ‖gammaQuot d L e (line constructionVarpi y)‖ ≤ C / kernelDen d L k := by
  obtain ⟨C, hC, h⟩ := gammaQuot_bound d
  have hϖ : (0 : ℝ) ≤ 1 / 2 - constructionVarpi := by norm_num [constructionVarpi]
  have ha1 : 0 ≤ ((d % 2 : ℕ) : ℝ) * (1 / 2 - constructionVarpi) := mul_nonneg (Nat.cast_nonneg _) hϖ
  have ha2 : 0 ≤ 2 * ((d / 2 : ℕ) : ℝ) * (1 / 2 - constructionVarpi) := mul_nonneg (by positivity) hϖ
  refine ⟨C * 8 ^ (((d % 2 : ℕ) : ℝ) * (1 / 2 - constructionVarpi)) *
    8 ^ (2 * ((d / 2 : ℕ) : ℝ) * (1 / 2 - constructionVarpi)), by positivity, fun L e hL k y hy => ?_⟩
  have hT := dyadT_nonneg k
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hy1 : (1 + dyadT k) / 8 ≤ 1 + |y| := by
    rcases hy with hy | hy
    · linarith [abs_nonneg y]
    · rw [hy]; linarith [abs_nonneg y]
  have hy2 : ((L : ℝ) + dyadT k) / 8 ≤ L + |y| := by
    rcases hy with hy | hy
    · linarith [abs_nonneg y]
    · rw [hy]; linarith [abs_nonneg y]
  have e1 : -((d % 2 : ℕ) : ℝ) * (1 / 2 - constructionVarpi) = -(((d % 2 : ℕ) : ℝ) * (1 / 2 - constructionVarpi)) := by
    ring
  have e2 : -2 * ((d / 2 : ℕ) : ℝ) * (1 / 2 - constructionVarpi) =
      -(2 * ((d / 2 : ℕ) : ℝ) * (1 / 2 - constructionVarpi)) := by ring
  have hb := h L e hL y
  rw [e1, e2] at hb
  have h1 := rpow_neg_le_of_div (by linarith) hy1 ha1
  have h2 := rpow_neg_le_of_div (by linarith) hy2 ha2
  refine hb.trans ?_
  calc C * (1 + |y|) ^ (-(((d % 2 : ℕ) : ℝ) * (1 / 2 - constructionVarpi))) *
        ((L : ℝ) + |y|) ^ (-(2 * ((d / 2 : ℕ) : ℝ) * (1 / 2 - constructionVarpi)))
      ≤ C * (8 ^ (((d % 2 : ℕ) : ℝ) * (1 / 2 - constructionVarpi)) *
          ((1 + dyadT k) ^ (((d % 2 : ℕ) : ℝ) * (1 / 2 - constructionVarpi)))⁻¹) *
        (8 ^ (2 * ((d / 2 : ℕ) : ℝ) * (1 / 2 - constructionVarpi)) *
          (((L : ℝ) + dyadT k) ^ (2 * ((d / 2 : ℕ) : ℝ) * (1 / 2 - constructionVarpi)))⁻¹) := by
        gcongr
    _ = _ := by unfold kernelDen; simp only [div_eq_mul_inv, mul_inv]; ring

theorem kernel_disk_bound (d : ℕ) : ∃ C0 : ℝ, 0 ≤ C0 ∧ ∀ L e : ℕ, 1 ≤ L → e ≤ 1 → ∀ k : ℕ,
    ∀ y ρ : ℝ, |y| ≤ 4 * (1 + dyadT k) → (1 + dyadT k ≤ 8 * |y| ∨ dyadT k = 0) →
      (ρ = constructionVarpi / 2 ∨ (1 / 8 ≤ ρ ∧ 2 * ρ ≤ y)) →
      ∀ w ∈ Metric.closedBall (y : ℂ) ρ,
        (constructionVarpi : ℂ) + w * Complex.I ∈ Complex.slitPlane ∧
        1 - ((constructionVarpi : ℂ) + w * Complex.I) ∈ Complex.slitPlane ∧
        ‖gammaPhase d L e ((constructionVarpi : ℂ) + w * Complex.I) - (kernelC d L k : ℂ)‖ ≤ C0 := by
  obtain ⟨CI, hCI, hIm⟩ := gammaPhase_line_im_bound d
  have htb := trigammaBound_nonneg (constructionVarpi / 2 / 2)
  have htb' := trigammaBound_nonneg (constructionVarpi / 2)
  have hl1 : 0 ≤ Real.log 10000 := Real.log_nonneg (by norm_num)
  have hBA : 0 ≤ 2 * (((d : ℝ) + 1) * trigammaBound (constructionVarpi / 2 / 2)) * (constructionVarpi / 2) := by
    have : (0 : ℝ) ≤ constructionVarpi / 2 := by norm_num [constructionVarpi]
    positivity
  have hd1 : (0 : ℝ) ≤ 1200 * ((d : ℝ) + 1) := by positivity
  refine ⟨2 * (((d : ℝ) + 1) * trigammaBound (constructionVarpi / 2 / 2)) * (constructionVarpi / 2) +
      1200 * ((d : ℝ) + 1) +
      (2 * (((d : ℝ) + 1) * trigammaBound (constructionVarpi / 2)) +
        (d * (2 * Real.log 10000 + 2 * |Real.log (2 * Real.pi)|) +
          (Real.log 10000 + |Real.log Real.pi|))) + CI, by positivity, ?_⟩
  intro L e hL he k y ρ hy hy' hcase w hw
  have hs' : (constructionVarpi : ℂ) + w * Complex.I ∈ Metric.closedBall (line constructionVarpi y) ρ := by
    rw [Metric.mem_closedBall, dist_eq_norm] at hw ⊢
    have : (constructionVarpi : ℂ) + w * Complex.I - line constructionVarpi y = (w - y) * Complex.I := by
      unfold line; ring
    rw [this, norm_mul, Complex.norm_I, mul_one]
    exact hw
  have hball : ∀ z ∈ Metric.closedBall (line constructionVarpi y) ρ,
      |z.re - constructionVarpi| ≤ ρ ∧ |z.im - y| ≤ ρ := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have h1 := Complex.abs_re_le_norm (z - line constructionVarpi y)
    have h2 := Complex.abs_im_le_norm (z - line constructionVarpi y)
    simp only [Complex.sub_re, Complex.sub_im, line_re, line_im] at h1 h2
    exact ⟨h1.trans hz, h2.trans hz⟩
  have hdiff : (constructionVarpi : ℂ) + w * Complex.I ∈ Complex.slitPlane ∧
      1 - ((constructionVarpi : ℂ) + w * Complex.I) ∈ Complex.slitPlane ∧
      ‖gammaPhase d L e ((constructionVarpi : ℂ) + w * Complex.I) - gammaPhase d L e (line constructionVarpi y)‖ ≤
        2 * (((d : ℝ) + 1) * trigammaBound (constructionVarpi / 2 / 2)) * (constructionVarpi / 2) +
          1200 * ((d : ℝ) + 1) := by
    rcases hcase with hρ | ⟨hρ1, hρ2⟩
    · have hϖ0 : (0 : ℝ) < constructionVarpi / 2 := by norm_num [constructionVarpi]
      have hgood : ∀ z ∈ Metric.closedBall (line constructionVarpi y) ρ, z ∈ Complex.slitPlane ∧
          1 - z ∈ Complex.slitPlane ∧
          ‖gammaPhase2 d L e z‖ ≤ 2 * (((d : ℝ) + 1) * trigammaBound (constructionVarpi / 2 / 2)) := by
        intro z hz
        obtain ⟨h1, -⟩ := hball z hz
        rw [hρ] at h1
        have hr := abs_le.mp h1
        have hz1 : constructionVarpi / 2 ≤ z.re := by linarith [hr.1]
        have hz2 : constructionVarpi / 2 ≤ (1 - z).re := by
          rw [Complex.sub_re, Complex.one_re]
          have : constructionVarpi = 1 / 1000 := rfl
          rw [this] at hr ⊢
          linarith [hr.2]
        refine ⟨mem_slitPlane_of_re_pos (by linarith), mem_slitPlane_of_re_pos (by linarith), ?_⟩
        unfold gammaPhase2
        refine (norm_sub_le _ _).trans ?_
        have h3 := twistLogDeriv2_norm_le_re d L e hϖ0 hz1
        have h4 := twistLogDeriv2_norm_le_re d L e hϖ0 hz2
        linarith
      have hρ0 : 0 ≤ ρ := by rw [hρ]; exact hϖ0.le
      have hb := gammaPhase_ball_bound d L e hρ0 hgood _ hs'
      refine ⟨(hgood _ hs').1, (hgood _ hs').2.1, hb.trans ?_⟩
      rw [hρ]
      linarith
    · have hρ0 : 0 < ρ := by linarith
      have hgood : ∀ z ∈ Metric.closedBall (line constructionVarpi y) ρ, z ∈ Complex.slitPlane ∧
          1 - z ∈ Complex.slitPlane ∧ ‖gammaPhase2 d L e z‖ ≤ 1200 * ((d : ℝ) + 1) / ρ := by
        intro z hz
        obtain ⟨-, h2⟩ := hball z hz
        have hr := abs_le.mp h2
        have hzi : ρ ≤ z.im := by linarith [hr.1]
        have hzi' : 0 < z.im := by linarith
        have habs : |z.im| = z.im := abs_of_pos hzi'
        have habs' : |(1 - z).im| = z.im := by
          rw [Complex.sub_im, Complex.one_im, zero_sub, abs_neg, habs]
        refine ⟨Complex.mem_slitPlane_iff.mpr (Or.inr hzi'.ne'),
          Complex.mem_slitPlane_iff.mpr (Or.inr ?_), ?_⟩
        · rw [Complex.sub_im, Complex.one_im, zero_sub]
          exact neg_ne_zero.mpr hzi'.ne'
        unfold gammaPhase2
        refine (norm_sub_le _ _).trans ?_
        have h1 := twistLogDeriv2_norm_le_im d L e (s := z) (by rw [habs]; linarith)
        have h2 := twistLogDeriv2_norm_le_im d L e (s := 1 - z) (by rw [habs']; linarith)
        rw [habs] at h1
        rw [habs'] at h2
        have h3 : 600 * ((d : ℝ) + 1) / z.im ≤ 600 * ((d : ℝ) + 1) / ρ :=
          div_le_div_of_nonneg_left (by positivity) hρ0 hzi
        have h4 : 1200 * ((d : ℝ) + 1) / ρ = 600 * ((d : ℝ) + 1) / ρ + 600 * ((d : ℝ) + 1) / ρ := by
          ring
        linarith
      have hb := gammaPhase_ball_bound d L e hρ0.le hgood _ hs'
      refine ⟨(hgood _ hs').1, (hgood _ hs').2.1, hb.trans ?_⟩
      rw [div_mul_cancel₀ _ hρ0.ne']
      linarith
  have hline : ‖gammaPhase d L e (line constructionVarpi y) - (kernelC d L k : ℂ)‖ ≤
      2 * (((d : ℝ) + 1) * trigammaBound (constructionVarpi / 2)) +
        (d * (2 * Real.log 10000 + 2 * |Real.log (2 * Real.pi)|) +
          (Real.log 10000 + |Real.log Real.pi|)) + CI := by
    have h1 := gammaPhase_re_near d L e hL he (dyadT_nonneg k) hy hy'
    have h2 := hIm L e y
    have h3 : CI / (1 + |y|) ≤ CI := div_le_self hCI (by linarith [abs_nonneg y])
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
    unfold kernelC
    linarith
  refine ⟨hdiff.1, hdiff.2.1, ?_⟩
  refine (norm_sub_le_norm_sub_add_norm_sub _ (gammaPhase d L e (line constructionVarpi y)) _).trans ?_
  linarith [hdiff.2.2]

theorem kernelMoment_le (d L e k j : ℕ) {v a b : ℝ}
    (hsplit : ‖∫ y, kernelIntegrand d L e k j v y‖ ≤
      2 * ‖∫ y in a..b, kernelIntegrand d L e k j v y‖) :
    ‖kernelMoment d L e k j v‖ ≤ ‖∫ y in a..b, kernelIntegrand d L e k j v y‖ := by
  have hπ : 0 < 1 / (2 * Real.pi) := by positivity
  have hπ2 : 1 / (2 * Real.pi) * 2 ≤ 1 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
    linarith [Real.pi_gt_three]
  have hI := norm_nonneg (∫ y in a..b, kernelIntegrand d L e k j v y)
  rw [kernelMoment_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hπ]
  calc 1 / (2 * Real.pi) * ‖∫ y, kernelIntegrand d L e k j v y‖
      ≤ 1 / (2 * Real.pi) * (2 * ‖∫ y in a..b, kernelIntegrand d L e k j v y‖) :=
        mul_le_mul_of_nonneg_left hsplit hπ.le
    _ = (1 / (2 * Real.pi) * 2) * ‖∫ y in a..b, kernelIntegrand d L e k j v y‖ := by ring
    _ ≤ 1 * ‖∫ y in a..b, kernelIntegrand d L e k j v y‖ := mul_le_mul_of_nonneg_right hπ2 hI
    _ = ‖∫ y in a..b, kernelIntegrand d L e k j v y‖ := one_mul _

theorem kernel_decay_core (d L e k j : ℕ) {v : ℝ} (hv : 0 < v) {α β ρ C0 MW : ℝ} (hαβ : α ≤ β)
    {V : Set ℝ} (hV : IsOpen V) (hαV : α ∈ V) (hβV : β ∈ V) (hgV : ∀ y ∈ V, omegaCut k y = 0)
    (hρ : 0 < ρ) (hρ' : 1 / ρ ≤ 2000 / (1 + dyadT k)) (hβα : β - α ≤ 4 * (1 + dyadT k))
    (hX0 : 0 < |Real.log v - kernelC d L k|) (hX : 2 * C0 ≤ |Real.log v - kernelC d L k|)
    (hS : ∀ y ∈ Icc α β, ∀ w ∈ Metric.closedBall (y : ℂ) ρ,
      (constructionVarpi : ℂ) + w * Complex.I ∈ Complex.slitPlane ∧
      1 - ((constructionVarpi : ℂ) + w * Complex.I) ∈ Complex.slitPlane ∧
      ‖gammaPhase d L e ((constructionVarpi : ℂ) + w * Complex.I) - (kernelC d L k : ℂ)‖ ≤ C0)
    (hMW : 0 ≤ MW) (hWb : ∀ y ∈ Icc α β, ‖kernelWave d L e v y‖ ≤ MW)
    {cg : ℕ → ℝ} (hcg0 : ∀ m, 0 ≤ cg m)
    (hcg : ∀ y ∈ Icc α β, ∀ m : ℕ,
      ‖iteratedDeriv m (kernelAmp j k) y‖ ≤ cg m * (1 + dyadT k) ^ j * (1 / ρ) ^ m)
    (hsplit : ‖∫ y, kernelIntegrand d L e k j v y‖ ≤
      2 * ‖∫ y in α..β, kernelIntegrand d L e k j v y‖) (N : ℕ) :
    ‖kernelMoment d L e k j v‖ ≤ 4 * (1 + dyadT k) *
      (MW * (nspConst cg (fun m => (m.factorial : ℝ)) N 0 * (1 + dyadT k) ^ j *
        (4000 / ((1 + dyadT k) * |Real.log v - kernelC d L k|)) ^ N)) := by
  have hT := dyadT_nonneg k
  have hnc := nspConst_nonneg hcg0 (fun m => Nat.cast_nonneg (m.factorial)) N 0
  have hq := fun y (hy : y ∈ Icc α β) => kernelQ_bounds d L e hρ hX0 hX (hS y hy)
  have hqw : ∀ y ∈ Icc α β, kernelQ d L e (Real.log v) (y : ℂ) *
      (Complex.I * (gammaPhase d L e (line constructionVarpi y) - ((Real.log v : ℝ) : ℂ)) *
        kernelWave d L e v y) = kernelWave d L e v y := by
    intro y hy
    have h0 : ‖gammaPhase d L e (line constructionVarpi y) - (kernelC d L k : ℂ)‖ ≤ C0 :=
      (hS y hy (y : ℂ) (Metric.mem_closedBall_self hρ.le)).2.2
    have hne : Complex.I * (gammaPhase d L e (line constructionVarpi y) - ((Real.log v : ℝ) : ℂ)) ≠ 0 := by
      refine mul_ne_zero Complex.I_ne_zero (sub_ne_zero.mpr ?_)
      intro heq
      rw [heq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h0
      linarith
    have hk : kernelQ d L e (Real.log v) (y : ℂ) =
        (Complex.I * (gammaPhase d L e (line constructionVarpi y) - ((Real.log v : ℝ) : ℂ)))⁻¹ := rfl
    rw [hk, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  have hcont : ContinuousOn (fun y => Complex.I * (gammaPhase d L e (line constructionVarpi y) -
      ((Real.log v : ℝ) : ℂ)) * kernelWave d L e v y) (Icc α β) :=
    ((continuous_const.mul ((gammaPhase_line_continuous d L e).sub continuous_const)).mul
      (kernelWave_continuous d L e hv)).continuousOn
  have hnsp := nsp_bound hαβ hV hαV hβV (g := kernelAmp j k)
    (q := fun t : ℝ => kernelQ d L e (Real.log v) t) (W := kernelWave d L e v)
    (cq := fun m => (m.factorial : ℝ)) (A := (1 + dyadT k) ^ j)
    (Q := 2 / |Real.log v - kernelC d L k|) (r := 1 / ρ)
    (fun y _ => (kernelAmp_contDiff j k).contDiffAt) (fun y hy => (hq y hy).1)
    (fun y hy => by simp [kernelAmp, hgV y hy]) (fun m y hy => hcg y hy m)
    (fun m y hy => (hq y hy).2 m) (fun y _ => kernelWave_hasDerivAt d L e hv y) hcont hqw hWb N
  have hint : ∫ y in α..β, kernelIntegrand d L e k j v y =
      ∫ y in α..β, kernelAmp j k y * kernelWave d L e v y := by
    simp_rw [kernelIntegrand_eq]
  have hQr : 2 / |Real.log v - kernelC d L k| * (1 / ρ) ≤
      4000 / ((1 + dyadT k) * |Real.log v - kernelC d L k|) := by
    calc 2 / |Real.log v - kernelC d L k| * (1 / ρ)
        ≤ 2 / |Real.log v - kernelC d L k| * (2000 / (1 + dyadT k)) :=
          mul_le_mul_of_nonneg_left hρ' (by positivity)
      _ = 4000 / ((1 + dyadT k) * |Real.log v - kernelC d L k|) := by
          field_simp
          ring
  have hpow := pow_le_pow_left₀ (by positivity) hQr N
  refine (kernelMoment_le d L e k j hsplit).trans ?_
  rw [hint]
  calc ‖∫ y in α..β, kernelAmp j k y * kernelWave d L e v y‖
      ≤ (β - α) * (MW * (nspConst cg (fun m => (m.factorial : ℝ)) N 0 * (1 + dyadT k) ^ j *
          (2 / |Real.log v - kernelC d L k| * (1 / ρ)) ^ N)) := hnsp
    _ ≤ 4 * (1 + dyadT k) * (MW * (nspConst cg (fun m => (m.factorial : ℝ)) N 0 *
          (1 + dyadT k) ^ j * (4000 / ((1 + dyadT k) * |Real.log v - kernelC d L k|)) ^ N)) := by
        apply mul_le_mul hβα _ (mul_nonneg hMW (mul_nonneg (mul_nonneg hnc (by positivity))
          (by positivity))) (by positivity)
        apply mul_le_mul_of_nonneg_left _ hMW
        exact mul_le_mul_of_nonneg_left hpow (mul_nonneg hnc (by positivity))

theorem sqrt_le_kernelMin {P L : ℝ} (hP : 1 ≤ P) (hLP : P ≤ L) :
    P ^ (1 / 2 : ℝ) ≤ min P (L * P ^ (-(1 / 2 : ℝ))) := by
  have hP0 : 0 < P := by linarith
  have hp : 0 < P ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hP0 _
  have hsq : P ^ (1 / 2 : ℝ) * P ^ (1 / 2 : ℝ) = P := by
    rw [← Real.rpow_add hP0]; norm_num
  apply le_min
  · calc P ^ (1 / 2 : ℝ) ≤ P ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hP (by norm_num)
      _ = P := Real.rpow_one _
  · rw [Real.rpow_neg hP0.le, ← div_eq_mul_inv, le_div_iff₀ hp, hsq]
    exact hLP

theorem decay_arith {P L D V CG nc X : ℝ} (j N : ℕ) (hP : 1 ≤ P) (hLP : P ≤ L) (hD : 0 < D)
    (hV : 0 ≤ V) (hCG : 0 ≤ CG) (hnc : 0 ≤ nc) (hX : 0 < X) :
    4 * P * (V * (CG / D) * (nc * P ^ j * (4000 / (P * X)) ^ N)) ≤
      4 * CG * nc * 4000 ^ N * V * P ^ ((j : ℝ) + 3 / 2) * (min P (L * P ^ (-(1 / 2 : ℝ))) / D) *
        (P * X) ^ (-(N : ℝ)) := by
  have hP0 : 0 < P := by linarith
  have hm := sqrt_le_kernelMin hP hLP
  have e1 : (4000 / (P * X)) ^ N = 4000 ^ N * (P * X) ^ (-(N : ℝ)) := by
    rw [div_pow, Real.rpow_neg (by positivity), Real.rpow_natCast, div_eq_mul_inv]
  have e2 : P ^ ((j : ℝ) + 3 / 2) = P ^ j * P ^ (3 / 2 : ℝ) := by
    rw [Real.rpow_add hP0, Real.rpow_natCast]
  have e3 : P ^ (3 / 2 : ℝ) * P ^ (1 / 2 : ℝ) = P ^ 2 := by
    rw [← Real.rpow_add hP0, show (3 / 2 : ℝ) + 1 / 2 = 2 by norm_num, Real.rpow_two]
  have hp32 : 0 ≤ P ^ (3 / 2 : ℝ) := (Real.rpow_pos_of_pos hP0 _).le
  have key : P / D ≤ P ^ (3 / 2 : ℝ) * (min P (L * P ^ (-(1 / 2 : ℝ))) / D) := by
    rw [mul_div_assoc']
    apply div_le_div_of_nonneg_right _ hD.le
    calc P ≤ P ^ 2 := by nlinarith
      _ = P ^ (3 / 2 : ℝ) * P ^ (1 / 2 : ℝ) := e3.symm
      _ ≤ P ^ (3 / 2 : ℝ) * min P (L * P ^ (-(1 / 2 : ℝ))) := mul_le_mul_of_nonneg_left hm hp32
  have hR : 0 ≤ 4 * CG * nc * 4000 ^ N * V * (P * X) ^ (-(N : ℝ)) * P ^ j := by positivity
  rw [e1, e2]
  calc 4 * P * (V * (CG / D) * (nc * P ^ j * (4000 ^ N * (P * X) ^ (-(N : ℝ)))))
      = (4 * CG * nc * 4000 ^ N * V * (P * X) ^ (-(N : ℝ)) * P ^ j) * (P / D) := by ring
    _ ≤ (4 * CG * nc * 4000 ^ N * V * (P * X) ^ (-(N : ℝ)) * P ^ j) *
        (P ^ (3 / 2 : ℝ) * (min P (L * P ^ (-(1 / 2 : ℝ))) / D)) := mul_le_mul_of_nonneg_left key hR
    _ = _ := by ring

theorem hasDerivAt_re_comp {f : ℝ → ℂ} {f' : ℂ} {y : ℝ} (h : HasDerivAt f f' y) :
    HasDerivAt (fun t => (f t).re) f'.re y := by
  have C : HasFDerivAt Complex.re Complex.reCLM (f y) := Complex.reCLM.hasFDerivAt
  simpa using! (C.comp y h.hasFDerivAt).hasDerivAt

theorem hasDerivAt_im_comp {f : ℝ → ℂ} {f' : ℂ} {y : ℝ} (h : HasDerivAt f f' y) :
    HasDerivAt (fun t => (f t).im) f'.im y := by
  have C : HasFDerivAt Complex.im Complex.imCLM (f y) := Complex.imCLM.hasFDerivAt
  simpa using! (C.comp y h.hasFDerivAt).hasDerivAt

theorem phaseUnit_norm_eq_one (p : ℝ) : ‖phaseUnit p‖ = 1 := by
  simp [phaseUnit, Complex.norm_exp, Complex.mul_re]

theorem vdc_core {a b u M M1 Λ : ℝ} (hab : a ≤ b) (hM : 0 ≤ M) (hΛ : 0 < Λ)
    {g g' χ χ' W : ℝ → ℂ}
    (hg : ∀ y, HasDerivAt g (g' y) y) (hg' : Continuous g')
    (hχ : ∀ y, HasDerivAt χ (χ' y) y) (hχ' : Continuous χ')
    (hW : ∀ y, HasDerivAt W (Complex.I * (χ y - u) * W y) y)
    (hMb : ∀ y ∈ Icc a b, ‖g y‖ * ‖W y‖ ≤ M)
    (hM1 : ∀ y ∈ Icc a b, (‖g' y‖ + ‖g y‖ * |(χ y).im|) * ‖W y‖ ≤ M1)
    (hcurv : ∀ y ∈ Icc a b, Λ ≤ (χ' y).re) :
    ‖∫ y in a..b, g y * W y‖ ≤ 2 * ((10 * M + 2 * ((b - a) * M1)) / Real.sqrt Λ) := by
  have hχc : Continuous χ := continuous_iff_continuousAt.mpr fun y => (hχ y).continuousAt
  have hgc : Continuous g := continuous_iff_continuousAt.mpr fun y => (hg y).continuousAt
  have hψc : Continuous (fun y => Complex.I * (χ y - u)) :=
    continuous_const.mul (hχc.sub continuous_const)
  have hΦd : ∀ y, HasDerivAt (fun x => ∫ t in a..x, Complex.I * (χ t - u))
      (Complex.I * (χ y - u)) y :=
    fun y => (hψc.integral_hasStrictDerivAt a y).hasDerivAt
  set Φ : ℝ → ℂ := fun x => ∫ t in a..x, Complex.I * (χ t - u) with hΦ
  have hΦa : Φ a = 0 := by simp [hΦ]
  have hΦc : Continuous Φ := continuous_iff_continuousAt.mpr fun y => (hΦd y).continuousAt
  have hWeq : ∀ y, W y = W a * ((Real.exp (Φ y).re : ℂ) * phaseUnit (Φ y).im) := by
    have hH : ∀ y, HasDerivAt (fun t => W t * Complex.exp (-Φ t)) 0 y := by
      intro y
      have h1 := (hW y).mul ((hΦd y).neg.cexp)
      convert h1 using 1
      ring
    have hconst := is_const_of_deriv_eq_zero (fun y => (hH y).differentiableAt)
      (fun y => (hH y).deriv)
    intro y
    have h2 := hconst y a
    simp only [hΦa, neg_zero, Complex.exp_zero, mul_one] at h2
    have h3 : (Real.exp (Φ y).re : ℂ) * phaseUnit (Φ y).im = Complex.exp (Φ y) := by
      unfold phaseUnit
      rw [Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
    rw [h3, ← h2, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  have hρd : ∀ y, HasDerivAt (fun t => (Φ t).re) (Complex.I * (χ y - u)).re y :=
    fun y => hasDerivAt_re_comp (hΦd y)
  have hθd : ∀ y, HasDerivAt (fun t => (Φ t).im) (Complex.I * (χ y - u)).im y :=
    fun y => hasDerivAt_im_comp (hΦd y)
  have hθ'd : ∀ y, HasDerivAt (fun t => (Complex.I * (χ t - u)).im) (Complex.I * χ' y).im y :=
    fun y => hasDerivAt_im_comp (((hχ y).sub_const (u : ℂ)).const_mul Complex.I)
  set Ac : ℝ → ℂ := fun y => g y * W a * (Real.exp (Φ y).re : ℂ) with hAc
  set Ac' : ℝ → ℂ := fun y => g' y * W a * (Real.exp (Φ y).re : ℂ) +
    g y * W a * ((Real.exp (Φ y).re * (Complex.I * (χ y - u)).re : ℝ) : ℂ) with hAc'
  have hAcd : ∀ y, HasDerivAt Ac (Ac' y) y := fun y =>
    ((hg y).mul_const (W a)).mul ((hρd y).exp.ofReal_comp)
  have hAc'c : Continuous Ac' := by
    simp only [hAc']
    fun_prop
  have hAcc : Continuous Ac := continuous_iff_continuousAt.mpr fun y => (hAcd y).continuousAt
  have hWn : ∀ y, ‖W y‖ = ‖W a‖ * Real.exp (Φ y).re := by
    intro y
    rw [hWeq y, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp,
      phaseUnit_norm_eq_one, mul_one]
  have hAcn : ∀ y, ‖Ac y‖ = ‖g y‖ * ‖W y‖ := by
    intro y
    rw [hWn y]
    simp only [hAc, norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp]
    ring
  have hψre : ∀ y, |(Complex.I * (χ y - u)).re| = |(χ y).im| := by
    intro y
    simp [Complex.mul_re]
  have hAc'n : ∀ y, ‖Ac' y‖ ≤ (‖g' y‖ + ‖g y‖ * |(χ y).im|) * ‖W y‖ := by
    intro y
    rw [hWn y]
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp, hψre]
    ring
  have hpu : Continuous (fun y => phaseUnit (Φ y).im) := by
    unfold phaseUnit
    fun_prop
  have hsplit : ∀ y, g y * W y = ((Ac y).re : ℂ) * phaseUnit (Φ y).im +
      Complex.I * (((Ac y).im : ℂ) * phaseUnit (Φ y).im) := by
    intro y
    have h1 := Complex.re_add_im (Ac y)
    calc g y * W y = Ac y * phaseUnit (Φ y).im := by rw [hWeq y]; simp only [hAc]; ring
      _ = (((Ac y).re : ℂ) + ((Ac y).im : ℂ) * Complex.I) * phaseUnit (Φ y).im := by rw [h1]
      _ = _ := by ring
  have hI1 : Continuous (fun y => ((Ac y).re : ℂ) * phaseUnit (Φ y).im) :=
    (Complex.continuous_ofReal.comp (Complex.continuous_re.comp hAcc)).mul hpu
  have hI2 : Continuous (fun y => ((Ac y).im : ℂ) * phaseUnit (Φ y).im) :=
    (Complex.continuous_ofReal.comp (Complex.continuous_im.comp hAcc)).mul hpu
  have hint : ∫ y in a..b, g y * W y = (∫ y in a..b, ((Ac y).re : ℂ) * phaseUnit (Φ y).im) +
      Complex.I * ∫ y in a..b, ((Ac y).im : ℂ) * phaseUnit (Φ y).im := by
    have hI2' : Continuous (fun y => Complex.I * (((Ac y).im : ℂ) * phaseUnit (Φ y).im)) :=
      continuous_const.mul hI2
    simp_rw [hsplit]
    rw [intervalIntegral.integral_add (hI1.intervalIntegrable _ _) (hI2'.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul]
  have hosc : ∀ A A' : ℝ → ℝ, (∀ y, HasDerivAt A (A' y) y) → Continuous A' →
      (∀ y ∈ Icc a b, |A y| ≤ M) → (∀ y ∈ Icc a b, |A' y| ≤ M1) →
      ‖∫ y in a..b, (A y : ℂ) * phaseUnit (Φ y).im‖ ≤
        (10 * M + 2 * ((b - a) * M1)) / Real.sqrt Λ := by
    intro A A' hA hA' hAb hA'b
    have h := oscillatory_second_derivative hab hM hΛ (A := A) (A' := A')
      (p := fun y => (Φ y).im) (p' := fun y => (Complex.I * (χ y - u)).im)
      (p'' := fun y => (Complex.I * χ' y).im)
      (fun y _ => hA y) hA'.continuousOn hAb (fun y _ => hθd y) (fun y _ => hθ'd y)
      ((Complex.continuous_im.comp (continuous_const.mul hχ')).continuousOn)
      (fun y hy => by simpa [Complex.mul_im] using hcurv y hy)
    refine h.trans (div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    have hm : ∫ y in a..b, |A' y| ≤ ∫ y in a..b, M1 :=
      intervalIntegral.integral_mono_on hab (hA'.abs.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _) (fun y hy => hA'b y hy)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hm
    linarith
  have h1 := hosc (fun y => (Ac y).re) (fun y => (Ac' y).re) (fun y => hasDerivAt_re_comp (hAcd y))
    (Complex.continuous_re.comp hAc'c)
    (fun y hy => (Complex.abs_re_le_norm _).trans ((hAcn y).le.trans (hMb y hy)))
    (fun y hy => (Complex.abs_re_le_norm _).trans ((hAc'n y).trans (hM1 y hy)))
  have h2 := hosc (fun y => (Ac y).im) (fun y => (Ac' y).im) (fun y => hasDerivAt_im_comp (hAcd y))
    (Complex.continuous_im.comp hAc'c)
    (fun y hy => (Complex.abs_im_le_norm _).trans ((hAcn y).le.trans (hMb y hy)))
    (fun y hy => (Complex.abs_im_le_norm _).trans ((hAc'n y).trans (hM1 y hy)))
  rw [hint]
  calc ‖(∫ y in a..b, ((Ac y).re : ℂ) * phaseUnit (Φ y).im) +
        Complex.I * ∫ y in a..b, ((Ac y).im : ℂ) * phaseUnit (Φ y).im‖
      ≤ ‖∫ y in a..b, ((Ac y).re : ℂ) * phaseUnit (Φ y).im‖ +
        ‖Complex.I * ∫ y in a..b, ((Ac y).im : ℂ) * phaseUnit (Φ y).im‖ := norm_add_le _ _
    _ = ‖∫ y in a..b, ((Ac y).re : ℂ) * phaseUnit (Φ y).im‖ +
        ‖∫ y in a..b, ((Ac y).im : ℂ) * phaseUnit (Φ y).im‖ := by
        rw [norm_mul, Complex.norm_I, one_mul]
    _ ≤ _ := by linarith

theorem gammaPhase2_continuousOn (d L e : ℕ) :
    ContinuousOn (gammaPhase2 d L e) {s | s ∈ Complex.slitPlane ∧ 1 - s ∈ Complex.slitPlane} := by
  have hO : IsOpen {s : ℂ | s ∈ Complex.slitPlane ∧ 1 - s ∈ Complex.slitPlane} :=
    Complex.isOpen_slitPlane.inter
      (Complex.isOpen_slitPlane.preimage (continuous_const.sub continuous_id))
  have hd : DifferentiableOn ℂ (gammaPhase d L e)
      {s : ℂ | s ∈ Complex.slitPlane ∧ 1 - s ∈ Complex.slitPlane} := fun s hs =>
    (gammaPhase_hasDerivAt d L e hs.1 hs.2).differentiableAt.differentiableWithinAt
  exact ((hd.analyticOnNhd hO).deriv).continuousOn.congr
    (fun s hs => (gammaPhase_hasDerivAt d L e hs.1 hs.2).deriv.symm)

theorem gammaPhase2_line_continuous (d L e : ℕ) :
    Continuous (fun y : ℝ => gammaPhase2 d L e (line constructionVarpi y) * Complex.I) :=
  ((gammaPhase2_continuousOn d L e).comp_continuous (line_continuous constructionVarpi)
    (fun y => ⟨line_mem_slitPlane y, one_sub_line_mem_slitPlane y⟩)).mul continuous_const

theorem kernel_trivial (d L e k j : ℕ) {v a b M : ℝ} (hab : a ≤ b)
    (hb : ∀ y ∈ Icc a b, ‖kernelIntegrand d L e k j v y‖ ≤ M) :
    ‖∫ y in a..b, kernelIntegrand d L e k j v y‖ ≤ (b - a) * M := by
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (fun x hx => hb x ?_)).trans_eq ?_
  · rw [uIoc_of_le hab] at hx
    exact Ioc_subset_Icc_self hx
  · rw [abs_of_nonneg (sub_nonneg.mpr hab)]
    ring

theorem le_mul_min {x a b p q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h1 : x ≤ a * p) (h2 : x ≤ b * q) : x ≤ (a + b) * min p q := by
  rcases min_cases p q with ⟨h, -⟩ | ⟨h, -⟩
  · rw [h]; nlinarith
  · rw [h]; nlinarith

end Selberg
