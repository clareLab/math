module

public import SelbergOrthogonality.ComplexStirlingVertical
public import SelbergOrthogonality.Line
public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section

noncomputable section

open Complex Filter Topology Set MeasureTheory
open scoped ComplexConjugate

namespace Selberg.DegreeOne

theorem stirling_two_sided {a b : ℝ} (ha : -1 < a) :
    ∃ C₀ K B : ℝ, 0 < C₀ ∧ 0 ≤ K ∧ 1 ≤ B ∧ (∀ σ : ℝ, a ≤ σ → σ ≤ b → |σ| + 1 ≤ B) ∧
      ∀ σ t : ℝ, a ≤ σ → σ ≤ b → 2 * B ≤ t →
      C₀ * Real.exp (-K) * (t ^ (σ - 1 / 2) * Real.exp (-(Real.pi * t / 2))) ≤
          ‖Complex.Gamma (line σ t)‖ ∧
        ‖Complex.Gamma (line σ t)‖ ≤
          C₀ * Real.exp K * (t ^ (σ - 1 / 2) * Real.exp (-(Real.pi * t / 2))) := by
  obtain ⟨C₀, hC₀, hG⟩ := complexStirling_vertical
  set B := max |a| |b| + 1 with hBdef
  have hB1 : 1 ≤ B := by linarith [le_max_left |a| |b|, abs_nonneg a]
  have hσB : ∀ σ : ℝ, a ≤ σ → σ ≤ b → |σ| + 1 ≤ B := fun σ h1 h2 => by
    have : |σ| ≤ max |a| |b| := abs_le_max_abs_abs h1 h2
    linarith
  set K := (4 * B ^ 2 + 2 * B + 8) / (2 * B) with hKdef
  refine ⟨C₀, K, B, hC₀, by positivity, hB1, hσB, fun σ t h1 h2 ht => ?_⟩
  have ht0 : 0 < t := by linarith
  obtain ⟨E, hE, hΓ⟩ := hG σ t B (by linarith) (hσB σ h1 h2) ht
  have hEK : ‖E‖ ≤ K := hE.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) ht)
  have hre := abs_le.mp ((Complex.abs_re_le_norm E).trans hEK)
  have hRe : (stirlingVerticalLog σ t + E).re =
      Real.log t * (σ - 1 / 2) + -(Real.pi * t / 2) + E.re := by
    simp [stirlingVerticalLog, Complex.mul_re]
    ring
  set P := t ^ (σ - 1 / 2) * Real.exp (-(Real.pi * t / 2)) with hPdef
  have hP : 0 < P := by positivity
  have hnorm : ‖Complex.Gamma (line σ t)‖ = C₀ * P * Real.exp E.re := by
    rw [show line σ t = (σ : ℂ) + (t : ℂ) * Complex.I from rfl, hΓ, norm_mul, Complex.norm_exp,
      hRe, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hC₀, hPdef,
      Real.rpow_def_of_pos ht0, Real.exp_add, Real.exp_add]
    ring
  have he1 : Real.exp (-K) ≤ Real.exp E.re := Real.exp_le_exp.mpr (by linarith)
  have he2 : Real.exp E.re ≤ Real.exp K := Real.exp_le_exp.mpr (by linarith)
  have hCP : 0 ≤ C₀ * P := (mul_pos hC₀ hP).le
  refine ⟨?_, ?_⟩
  · rw [hnorm]
    have := mul_le_mul_of_nonneg_left he1 hCP
    linarith
  · rw [hnorm]
    have := mul_le_mul_of_nonneg_left he2 hCP
    linarith

theorem line_neg (σ t : ℝ) : line σ (-t) = conj (line σ t) := by
  apply Complex.ext <;> simp [line]

theorem norm_gamma_line_abs (σ t : ℝ) :
    ‖Complex.Gamma (line σ t)‖ = ‖Complex.Gamma (line σ |t|)‖ := by
  rcases abs_cases t with ⟨h, -⟩ | ⟨h, -⟩
  · rw [h]
  · rw [h, line_neg, Complex.Gamma_conj, Complex.norm_conj]

theorem gamma_vertical_bound {a b : ℝ} (ha : -1 < a) (_hab : a ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ t : ℝ, a ≤ σ → σ ≤ b → 1 ≤ |t| →
      ‖Complex.Gamma (line σ t)‖ ≤
        C * |t| ^ (σ - 1 / 2) * Real.exp (-(Real.pi * |t| / 2)) := by
  obtain ⟨C₀, K, B, hC₀, hK, hB, hσB, hS⟩ := stirling_two_sided (b := b) ha
  have hcont : ContinuousOn (fun p : ℝ × ℝ => Complex.Gamma (line p.1 p.2))
      (Icc a b ×ˢ Icc 1 (2 * B)) := by
    intro p hp
    apply ContinuousAt.continuousWithinAt
    have hne : ∀ m : ℕ, line p.1 p.2 ≠ -m := by
      intro m h
      have h' := congrArg Complex.im h
      simp [line] at h'
      linarith [hp.2.1]
    exact ContinuousAt.comp (g := Complex.Gamma) (f := fun p : ℝ × ℝ => line p.1 p.2)
      (Complex.differentiableAt_Gamma _ hne).continuousAt
      (show Continuous fun p : ℝ × ℝ => line p.1 p.2 by unfold line; fun_prop).continuousAt
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hcont
  set m₀ := Real.exp (-(B * Real.log (2 * B))) * Real.exp (-(Real.pi * B)) with hm₀
  have hm₀p : 0 < m₀ := by positivity
  set C := C₀ * Real.exp K + |M| / m₀ + 1 with hCdef
  have hMm : 0 ≤ |M| / m₀ := by positivity
  refine ⟨C, by positivity, fun σ t h1 h2 ht => ?_⟩
  rw [norm_gamma_line_abs, mul_assoc]
  set u := |t| with hu
  have hu0 : 0 < u := by linarith
  set P := u ^ (σ - 1 / 2) * Real.exp (-(Real.pi * u / 2)) with hPdef
  have hP : 0 < P := by positivity
  by_cases hbig : 2 * B ≤ u
  · have := (hS σ u h1 h2 hbig).2
    have hC1 : C₀ * Real.exp K ≤ C := by linarith
    exact this.trans (mul_le_mul_of_nonneg_right hC1 hP.le)
  · push Not at hbig
    have hmem : (σ, u) ∈ Icc a b ×ˢ Icc 1 (2 * B) := ⟨⟨h1, h2⟩, ⟨ht, hbig.le⟩⟩
    have hb1 : ‖Complex.Gamma (line σ u)‖ ≤ M := hM _ hmem
    have hlog0 : 0 ≤ Real.log u := Real.log_nonneg ht
    have hlog1 : Real.log u ≤ Real.log (2 * B) := Real.log_le_log hu0 hbig.le
    have hlog2 : 0 ≤ Real.log (2 * B) := hlog0.trans hlog1
    have habs : |σ - 1 / 2| ≤ B := by
      have h := hσB σ h1 h2
      have h' : |σ - 1 / 2| ≤ |σ| + |(1 / 2 : ℝ)| := abs_sub _ _
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h'
      linarith
    have h3 : Real.log u * (-|σ - 1 / 2|) ≤ Real.log u * (σ - 1 / 2) :=
      mul_le_mul_of_nonneg_left (neg_abs_le _) hlog0
    have h4 : Real.log u * |σ - 1 / 2| ≤ Real.log (2 * B) * B :=
      mul_le_mul hlog1 habs (abs_nonneg _) hlog2
    have hP1 : Real.exp (-(B * Real.log (2 * B))) ≤ u ^ (σ - 1 / 2) := by
      rw [Real.rpow_def_of_pos hu0]
      exact Real.exp_le_exp.mpr (by linarith)
    have hP2 : Real.exp (-(Real.pi * B)) ≤ Real.exp (-(Real.pi * u / 2)) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
    have hmP : m₀ ≤ P := mul_le_mul hP1 hP2 (by positivity) (by positivity)
    have hMle : M ≤ |M| / m₀ * P := by
      calc M ≤ |M| := le_abs_self M
        _ = |M| / m₀ * m₀ := by field_simp
        _ ≤ |M| / m₀ * P := mul_le_mul_of_nonneg_left hmP hMm
    have hC2 : |M| / m₀ ≤ C := by have := mul_pos hC₀ (Real.exp_pos K); linarith
    calc ‖Complex.Gamma (line σ u)‖ ≤ M := hb1
      _ ≤ |M| / m₀ * P := hMle
      _ ≤ C * P := mul_le_mul_of_nonneg_right hC2 hP.le

theorem norm_cexp_neg_mul (z : ℂ) (x : ℝ) :
    ‖Complex.exp (-(z * x))‖ = Real.exp (-(z.re * x)) := by
  rw [Complex.norm_exp]
  simp

theorem integrand_norm {z s : ℂ} {x : ℝ} (hx : 0 < x) :
    ‖(x : ℂ) ^ (s - 1) • Complex.exp (-(z * x))‖ = x ^ (s.re - 1) * Real.exp (-(z.re * x)) := by
  rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hx, norm_cexp_neg_mul]
  simp

theorem integrand_continuousOn (z s : ℂ) :
    ContinuousOn (fun x : ℝ => (x : ℂ) ^ (s - 1) • Complex.exp (-(z * x))) (Ioi 0) := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  simp only [smul_eq_mul]
  exact (Complex.continuous_ofReal.continuousAt.cpow continuousAt_const
    (Complex.ofReal_mem_slitPlane.mpr hx)).mul (by fun_prop)

theorem mellinConvergent_cexp_neg' {z s : ℂ} (hz : 0 < z.re) (hs : 0 < s.re) :
    MellinConvergent (fun x : ℝ => Complex.exp (-(z * x))) s := by
  have hb := integrableOn_rpow_mul_exp_neg_mul_rpow (s := s.re - 1) (p := 1) (b := z.re)
    (by linarith) one_pos hz
  refine Integrable.mono' hb
    ((integrand_continuousOn z s).aestronglyMeasurable measurableSet_Ioi) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun x hx => ?_)
  rw [integrand_norm hx, Real.rpow_one, neg_mul]

theorem mellinConvergent_cexp_neg {w : ℂ} (hw : 0 < w.re) {σ : ℝ} (hσ : 0 < σ) :
    MellinConvergent (fun x : ℝ => Complex.exp (-(w * x))) σ :=
  mellinConvergent_cexp_neg' hw (by simpa using hσ)

theorem mellin_cexp_neg_real {s : ℂ} (hs : 0 < s.re) {r : ℝ} (hr : 0 < r) :
    mellin (fun x : ℝ => Complex.exp (-((r : ℂ) * x))) s = Complex.Gamma s * (r : ℂ) ^ (-s) := by
  unfold mellin
  simp only [smul_eq_mul]
  rw [Complex.integral_cpow_mul_exp_neg_mul_Ioi hs hr, one_div,
    Complex.inv_cpow _ _ (by rw [Complex.arg_ofReal_of_nonneg hr.le]; exact Real.pi_ne_zero.symm),
    Complex.cpow_neg, mul_comm]

theorem mellin_cexp_hasDerivAt {s : ℂ} (hs : 0 < s.re) {z₀ : ℂ} (hz₀ : 0 < z₀.re) :
    HasDerivAt (fun z : ℂ => mellin (fun x : ℝ => Complex.exp (-(z * x))) s)
      (∫ x : ℝ in Ioi 0, (x : ℂ) ^ (s - 1) • (-(x : ℂ) * Complex.exp (-(z₀ * x)))) z₀ := by
  set S : Set ℂ := {z | z₀.re / 2 < z.re} with hSdef
  have hS : S ∈ 𝓝 z₀ :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (show z₀.re / 2 < z₀.re by linarith)
  have hF'c : ContinuousOn (fun x : ℝ => (x : ℂ) ^ (s - 1) • (-(x : ℂ) * Complex.exp (-(z₀ * x))))
      (Ioi 0) := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    simp only [smul_eq_mul]
    exact (Complex.continuous_ofReal.continuousAt.cpow continuousAt_const
      (Complex.ofReal_mem_slitPlane.mpr hx)).mul (by fun_prop)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
    (F := fun z (x : ℝ) => (x : ℂ) ^ (s - 1) • Complex.exp (-(z * x)))
    (F' := fun z (x : ℝ) => (x : ℂ) ^ (s - 1) • (-(x : ℂ) * Complex.exp (-(z * x))))
    (bound := fun x => x ^ s.re * Real.exp (-(z₀.re / 2) * x ^ (1 : ℝ)))
    hS (Filter.Eventually.of_forall fun z =>
      (integrand_continuousOn z s).aestronglyMeasurable measurableSet_Ioi)
    (mellinConvergent_cexp_neg' hz₀ hs) (hF'c.aestronglyMeasurable measurableSet_Ioi)
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun x hx z hz => ?_))
    (integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith) one_pos (by linarith))
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun x _ z _ => ?_))
  · exact key.2
  · have hx' : (0 : ℝ) < x := hx
    have hzre : z₀.re / 2 < z.re := hz
    rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hx', norm_mul, norm_neg,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx', norm_cexp_neg_mul, Real.rpow_one]
    have e : x ^ (s - 1).re * x = x ^ s.re := by
      rw [show (s - 1).re = s.re - 1 by simp, Real.rpow_sub_one hx'.ne']
      field_simp
    have hexp : Real.exp (-(z.re * x)) ≤ Real.exp (-(z₀.re / 2) * x) :=
      Real.exp_le_exp.mpr (by nlinarith)
    calc x ^ (s - 1).re * (x * Real.exp (-(z.re * x)))
        = x ^ s.re * Real.exp (-(z.re * x)) := by rw [← e]; ring
      _ ≤ x ^ s.re * Real.exp (-(z₀.re / 2) * x) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
  · have h1 : HasDerivAt (fun w : ℂ => -(w * x)) (-(x : ℂ)) z := by
      simpa [mul_neg] using hasDerivAt_mul_const (x := z) (-(x : ℂ))
    have h3 := h1.cexp.const_mul ((x : ℂ) ^ (s - 1))
    show HasDerivAt (fun w : ℂ => (x : ℂ) ^ (s - 1) • Complex.exp (-(w * x)))
      ((x : ℂ) ^ (s - 1) • (-(x : ℂ) * Complex.exp (-(z * x)))) z
    simp only [smul_eq_mul]
    convert h3 using 1
    ring

theorem mellin_cexp_neg {w : ℂ} (hw : 0 < w.re) {s : ℂ} (hs : 0 < s.re) :
    mellin (fun x : ℝ => Complex.exp (-(w * x))) s = Complex.Gamma s * w ^ (-s) := by
  set U : Set ℂ := {w | 0 < w.re} with hUdef
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hF : AnalyticOnNhd ℂ (fun w : ℂ => mellin (fun x : ℝ => Complex.exp (-(w * x))) s) U :=
    DifferentiableOn.analyticOnNhd (fun w hw =>
      (mellin_cexp_hasDerivAt hs hw).differentiableAt.differentiableWithinAt) hU
  have hG : AnalyticOnNhd ℂ (fun w : ℂ => Complex.Gamma s * w ^ (-s)) U :=
    DifferentiableOn.analyticOnNhd (fun w hw => ((differentiableAt_id.cpow
      (differentiableAt_const (-s)) (Complex.mem_slitPlane_iff.mpr (Or.inl hw))).const_mul
        _).differentiableWithinAt) hU
  have ht : Tendsto (fun n : ℕ => (((1 : ℝ) + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop
      (𝓝[≠] (1 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Filter.Eventually.of_forall fun n => ?_⟩
    · have h0 := (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
      have h1 := (Complex.continuous_ofReal.tendsto _).comp h0
      rw [add_zero, Complex.ofReal_one] at h1
      exact h1
    · rw [Set.mem_compl_singleton_iff]
      intro h
      have h' := congrArg Complex.re h
      simp only [Complex.ofReal_re, Complex.one_re] at h'
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  have hfreq : ∃ᶠ w in 𝓝[≠] (1 : ℂ),
      mellin (fun x : ℝ => Complex.exp (-(w * x))) s = Complex.Gamma s * w ^ (-s) :=
    ht.frequently (Filter.Frequently.of_forall fun n => mellin_cexp_neg_real hs (by positivity))
  exact hF.eqOn_of_preconnected_of_frequently_eq hG (convex_halfSpace_re_gt 0).isPreconnected
    (show (1 : ℂ) ∈ U by simp [U]) hfreq hw

theorem rpow_mul_exp_le (m : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, ∀ x : ℝ, 1 ≤ x → x ^ m * Real.exp (-(δ * x)) ≤ K := by
  set m' := max m 1 with hm'
  have hm'1 : 1 ≤ m' := le_max_right _ _
  set x₀ := m' / δ with hx₀
  have hx₀p : 0 < x₀ := by positivity
  refine ⟨Real.exp (m' * Real.log x₀ - m'), fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  have h1 : x ^ m ≤ x ^ m' := Real.rpow_le_rpow_of_exponent_le hx (le_max_left _ _)
  have h2 : Real.log (x / x₀) ≤ x / x₀ - 1 := Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div hx0.ne' hx₀p.ne'] at h2
  have h3 : m' * Real.log x ≤ m' * Real.log x₀ - m' + δ * x := by
    have e : m' * (x / x₀) = δ * x := by rw [hx₀]; field_simp
    nlinarith
  calc x ^ m * Real.exp (-(δ * x)) ≤ x ^ m' * Real.exp (-(δ * x)) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = Real.exp (m' * Real.log x - δ * x) := by
        rw [Real.rpow_def_of_pos hx0, ← Real.exp_add]
        ring_nf
    _ ≤ Real.exp (m' * Real.log x₀ - m') := Real.exp_le_exp.mpr (by linarith)

theorem verticalIntegrable_gamma_cpow {w : ℂ} (hw : 0 < w.re) {σ : ℝ} (hσ : 0 < σ) :
    Complex.VerticalIntegrable (fun s => Complex.Gamma s * w ^ (-s)) σ := by
  unfold Complex.VerticalIntegrable
  have hw0 : w ≠ 0 := fun h => by rw [h] at hw; simp at hw
  set f : ℝ → ℂ := fun y => Complex.Gamma (σ + y * I) * w ^ (-(σ + y * I)) with hfdef
  have hcont : Continuous f := by
    refine continuous_iff_continuousAt.mpr fun y => ?_
    have hne : ∀ m : ℕ, (σ : ℂ) + y * I ≠ -m := by
      intro m h
      have h' := congrArg Complex.re h
      simp at h'
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    have hl : Continuous fun y : ℝ => (σ : ℂ) + y * I := by fun_prop
    have hG : ContinuousAt (fun y : ℝ => Complex.Gamma ((σ : ℂ) + y * I)) y :=
      ContinuousAt.comp (g := Complex.Gamma) (f := fun y : ℝ => (σ : ℂ) + y * I)
        (Complex.differentiableAt_Gamma _ hne).continuousAt hl.continuousAt
    have hP : ContinuousAt (fun y : ℝ => w ^ (-((σ : ℂ) + y * I))) y :=
      ContinuousAt.comp (g := fun u : ℂ => w ^ u) (f := fun y : ℝ => -((σ : ℂ) + y * I))
        (continuousAt_const_cpow hw0) hl.neg.continuousAt
    exact hG.mul hP
  set θ := |Complex.arg w| with hθ
  have hθlt : θ < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw)
  set δ := Real.pi / 2 - θ with hδdef
  have hδ : 0 < δ := by linarith
  obtain ⟨C, hC, hΓ⟩ := gamma_vertical_bound (a := σ) (b := σ) (by linarith) le_rfl
  obtain ⟨K₁, hK₁⟩ := rpow_mul_exp_le (σ - 1 / 2 + 2) hδ
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hcont.continuousOn
  set Z := ‖w‖ ^ (-σ) with hZ
  have hZ0 : 0 < Z := by positivity
  set K := 2 * |M| + 2 * C * Z * |K₁| with hKdef
  have hcpow : ∀ y : ℝ, ‖w ^ (-((σ : ℂ) + y * I))‖ ≤ Z * Real.exp (θ * |y|) := by
    intro y
    rw [Complex.norm_cpow_of_ne_zero hw0]
    have hre : (-((σ : ℂ) + y * I)).re = -σ := by simp
    have him : (-((σ : ℂ) + y * I)).im = -y := by simp
    rw [hre, him, div_eq_mul_inv, ← Real.exp_neg]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hZ0.le
    have h1 := abs_mul (Complex.arg w) y
    have h2 := le_abs_self (Complex.arg w * y)
    linarith
  have key : ∀ y : ℝ, ‖f y‖ ≤ K * (1 + y ^ 2)⁻¹ := by
    intro y
    have hpos : 0 < 1 + y ^ 2 := by positivity
    rw [← div_eq_mul_inv, le_div_iff₀ hpos]
    by_cases hy : |y| ≤ 1
    · have hb := hM y (abs_le.mp hy)
      have hy2 : y ^ 2 ≤ 1 := by
        have := sq_abs y
        nlinarith [abs_nonneg y]
      have hK2 : 2 * |M| ≤ K := by have := mul_nonneg (mul_nonneg hC.le hZ0.le) (abs_nonneg K₁); linarith
      calc ‖f y‖ * (1 + y ^ 2) ≤ |M| * 2 := by
            refine mul_le_mul (hb.trans (le_abs_self M)) (by linarith) hpos.le (abs_nonneg M)
        _ ≤ K := by linarith
    · push Not at hy
      have hu0 : 0 < |y| := by linarith
      have hg := hΓ σ y le_rfl le_rfl hy.le
      have hgl : line σ y = (σ : ℂ) + y * I := rfl
      rw [hgl] at hg
      have hfy : ‖f y‖ ≤ C * |y| ^ (σ - 1 / 2) * Real.exp (-(Real.pi * |y| / 2)) *
          (Z * Real.exp (θ * |y|)) := by
        rw [hfdef, norm_mul]
        exact mul_le_mul hg (hcpow y) (norm_nonneg _) (by positivity)
      have hexp : Real.exp (-(Real.pi * |y| / 2)) * Real.exp (θ * |y|) =
          Real.exp (-(δ * |y|)) := by
        rw [← Real.exp_add, hδdef]
        ring_nf
      have hy1 : 1 < y ^ 2 := by
        rw [← sq_abs]
        nlinarith [abs_nonneg y]
      have hy2 : 1 + y ^ 2 ≤ 2 * |y| ^ (2 : ℝ) := by
        rw [Real.rpow_two, sq_abs]
        linarith
      have hrp : |y| ^ (σ - 1 / 2) * |y| ^ (2 : ℝ) = |y| ^ (σ - 1 / 2 + 2) :=
        (Real.rpow_add hu0 _ _).symm
      have hk := hK₁ |y| hy.le
      have hA : 0 ≤ C * Z := by positivity
      calc ‖f y‖ * (1 + y ^ 2)
          ≤ C * |y| ^ (σ - 1 / 2) * Real.exp (-(Real.pi * |y| / 2)) * (Z * Real.exp (θ * |y|)) *
              (2 * |y| ^ (2 : ℝ)) := mul_le_mul hfy hy2 hpos.le (by positivity)
        _ = 2 * (C * Z) * (|y| ^ (σ - 1 / 2 + 2) * Real.exp (-(δ * |y|))) := by
            rw [← hrp, ← hexp]
            ring
        _ ≤ 2 * (C * Z) * |K₁| :=
            mul_le_mul_of_nonneg_left (hk.trans (le_abs_self _)) (by positivity)
        _ ≤ K := by
            have := abs_nonneg M
            nlinarith
  exact (integrable_inv_one_add_sq.const_mul K).mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall key)

end Selberg.DegreeOne
