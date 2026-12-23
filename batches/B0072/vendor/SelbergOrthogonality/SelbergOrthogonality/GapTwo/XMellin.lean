module

public import SelbergOrthogonality.GapTwo.StdAnalysis
public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Complex

namespace Selberg.GapTwo.XM

theorem differentiableOn_gammaInt {u : ℂ} (hu : 0 < u.re) :
    DifferentiableOn ℂ (fun A : ℂ => ∫ Y in Ioi (0:ℝ), (Y : ℂ) ^ (u - 1) * cexp (-(A * Y)))
      {A | 0 < A.re} := by
  intro A₀ hA₀
  change 0 < A₀.re at hA₀
  have hδ : 0 < A₀.re / 2 := by linarith
  have hV : IsOpen {A : ℂ | A₀.re / 2 < A.re} := isOpen_lt continuous_const Complex.continuous_re
  have hd := Std.differentiableOn_integral_of_dominated_ae (μ := volume.restrict (Ioi (0:ℝ))) hV
    (F := fun A (Y : ℝ) => (Y : ℂ) ^ (u - 1) * cexp (-(A * Y)))
    (b := fun Y : ℝ => Y ^ (u.re - 1) * Real.exp (-(A₀.re / 2) * Y ^ (1:ℝ)))
    (integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith) one_pos hδ)
    (fun A _ => by fun_prop)
    (fun Y => (by fun_prop : Differentiable ℂ _).differentiableOn)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with Y hY A hA
      change A₀.re / 2 < A.re at hA
      have hY0 : (0:ℝ) < Y := hY
      have h1 : ‖(Y : ℂ) ^ (u - 1)‖ = Y ^ (u.re - 1) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hY0]; simp
      have h2 : ‖cexp (-(A * Y))‖ = Real.exp (-(A.re * Y)) := by
        rw [Complex.norm_exp]; simp
      rw [norm_mul, h1, h2, Real.rpow_one]
      gcongr
      nlinarith)
  have hA₀V : A₀ ∈ {A : ℂ | A₀.re / 2 < A.re} := by change A₀.re / 2 < A₀.re; linarith
  exact ((hd A₀ hA₀V).differentiableAt (hV.mem_nhds hA₀V)).differentiableWithinAt

theorem gammaInt_eq {A u : ℂ} (hA : 0 < A.re) (hu : 0 < u.re) :
    ∫ Y in Ioi (0:ℝ), (Y : ℂ) ^ (u - 1) * cexp (-(A * Y)) = Complex.Gamma u * A ^ (-u) := by
  have hU : IsOpen {A : ℂ | 0 < A.re} := isOpen_lt continuous_const Complex.continuous_re
  have hf := (differentiableOn_gammaInt hu).analyticOnNhd hU
  have hg : AnalyticOnNhd ℂ (fun A : ℂ => Complex.Gamma u * A ^ (-u)) {A | 0 < A.re} := by
    refine DifferentiableOn.analyticOnNhd (fun A hA => ?_) hU
    exact ((differentiableAt_id.cpow (differentiableAt_const _) (Or.inl hA)).const_mul
      _).differentiableWithinAt
  have hfreq : ∃ᶠ z in 𝓝[≠] (1:ℂ), (∫ Y in Ioi (0:ℝ), (Y : ℂ) ^ (u - 1) * cexp (-(z * Y))) =
      Complex.Gamma u * z ^ (-u) := by
    have ht : Tendsto (fun n : ℕ => ((1 + 1 / ((n:ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] 1) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have h0 := (Complex.continuous_ofReal.tendsto (1 + 0)).comp
          ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1)
        rw [add_zero, Complex.ofReal_one] at h0
        exact h0
      · change ((1 + 1 / ((n:ℝ) + 1) : ℝ) : ℂ) ≠ 1
        intro h
        have h' : (1 + 1 / ((n:ℝ) + 1) : ℝ) = 1 := by exact_mod_cast h
        have : (0:ℝ) < 1 / ((n:ℝ) + 1) := by positivity
        linarith
    refine ht.frequently (Frequently.of_forall fun n => ?_)
    have hr : (0:ℝ) < 1 + 1 / ((n:ℝ) + 1) := by positivity
    generalize 1 + 1 / ((n:ℝ) + 1) = r at hr ⊢
    rw [Complex.integral_cpow_mul_exp_neg_mul_Ioi hu hr, one_div,
      Complex.inv_cpow _ _ (by rw [Complex.arg_ofReal_of_nonneg hr.le]; exact Real.pi_pos.ne),
      ← Complex.cpow_neg, mul_comm]
  exact hf.eqOn_of_preconnected_of_frequently_eq hg (convex_halfSpace_re_gt 0).isPreconnected
    (show (1:ℂ) ∈ {A : ℂ | 0 < A.re} by change (0:ℝ) < (1:ℂ).re; simp) hfreq hA

theorem low_bound {c τ : ℝ} (hc : 0 < c) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ X : ℝ, 0 < X → X ≤ 1 → ∀ u : ℂ, u.re < τ →
      ‖cexp (Complex.log X * (-u - 1))‖ * Real.exp (-(c * X⁻¹)) ≤ M := by
  obtain ⟨M, hM0, hM⟩ := Std.poly_le_exp (c := c) (B := |τ| + 1) hc
  refine ⟨M, hM0, fun X hX0 hX1 u hu => ?_⟩
  have hy1 : 1 ≤ X⁻¹ := (one_le_inv₀ hX0).2 hX1
  have h1 : ‖cexp (Complex.log X * (-u - 1))‖ = X⁻¹ ^ (u.re + 1) := by
    rw [← Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 hX0.ne'),
      Complex.norm_cpow_eq_rpow_re_of_pos hX0, Real.inv_rpow hX0.le, ← Real.rpow_neg hX0.le]
    congr 1
    simp
    ring
  rw [h1]
  have h3 : X⁻¹ ^ (u.re + 1) ≤ (1 + X⁻¹) ^ (|τ| + 1) :=
    (Real.rpow_le_rpow_of_exponent_le hy1 (by linarith [le_abs_self τ])).trans
      (Real.rpow_le_rpow (by positivity) (by linarith) (by positivity))
  have h4 := hM X⁻¹ (by positivity)
  calc X⁻¹ ^ (u.re + 1) * Real.exp (-(c * X⁻¹))
      ≤ M * Real.exp (c * X⁻¹) * Real.exp (-(c * X⁻¹)) := by gcongr; exact h3.trans h4
    _ = M := by rw [mul_assoc, ← Real.exp_add]; simp

theorem integrableOn_gammaInt {A u : ℂ} (hA : 0 < A.re) (hu : 0 < u.re) :
    IntegrableOn (fun Y : ℝ => (Y : ℂ) ^ (u - 1) * cexp (-(A * Y))) (Ioi 0) := by
  refine Integrable.mono' (integrableOn_rpow_mul_exp_neg_mul_rpow (s := u.re - 1) (p := 1)
    (by linarith) one_pos hA) (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with Y hY
  have hY0 : (0:ℝ) < Y := hY
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hY0, Complex.norm_exp, Real.rpow_one]
  simp

theorem integrableOn_xm {A u : ℂ} (hA : 0 < A.re) (hu : 0 < u.re) :
    IntegrableOn (fun X : ℝ => (X : ℂ) ^ (-u - 1) * cexp (-A / X)) (Ioi 0) := by
  have h1 : MellinConvergent (fun Y : ℝ => cexp (-(A * Y))) u := by
    show IntegrableOn (fun t : ℝ => (t : ℂ) ^ (u - 1) • cexp (-(A * t))) (Ioi 0)
    simp only [smul_eq_mul]
    exact integrableOn_gammaInt hA hu
  have h2 := (MellinConvergent.comp_rpow (f := fun Y : ℝ => cexp (-(A * Y))) (s := -u) (a := -1)
    (by norm_num)).2 (by rwa [show -u / ((-1 : ℝ) : ℂ) = u by push_cast; ring])
  refine IntegrableOn.congr_fun h2 (fun X _ => ?_) measurableSet_Ioi
  simp only [smul_eq_mul]
  rw [Real.rpow_neg_one, Complex.ofReal_inv, div_eq_mul_inv, neg_mul]

end Selberg.GapTwo.XM

namespace Selberg.GapTwo

open Selberg.GapTwo.XM

theorem xmellin_gamma {A u : ℂ} (hA : 0 < A.re) (hu : 0 < u.re) :
    ∫ X in Ioi (0:ℝ), (X : ℂ) ^ (-u - 1) * cexp (-A / X) = Complex.Gamma u * A ^ (-u) := by
  have h := mellin_comp_inv (fun Y : ℝ => cexp (-(A * Y))) (-u)
  rw [neg_neg] at h
  simp only [mellin, smul_eq_mul] at h
  rw [← gammaInt_eq hA hu, ← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun X _ => ?_
  simp only [Complex.ofReal_inv, div_eq_mul_inv, neg_mul]

theorem xmellin_bound {h : ℝ → ℂ} {B : ℝ} (_hm : AEStronglyMeasurable h (volume.restrict (Ioi 1)))
    (hB : ∀ X, 1 ≤ X → ‖h X‖ ≤ B) {u : ℂ} (hu : 0 < u.re) :
    ‖∫ X in Ioi (1:ℝ), (X : ℂ) ^ (-u - 1) * h X‖ ≤ B / u.re := by
  have hint : IntegrableOn (fun X : ℝ => X ^ (-u.re - 1)) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) one_pos
  calc _ ≤ ∫ X in Ioi (1:ℝ), B * X ^ (-u.re - 1) := by
        refine norm_integral_le_of_norm_le (hint.const_mul B) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with X hX
        have hX0 : (0:ℝ) < X := lt_trans one_pos hX
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hX0, mul_comm]
        have : (-u - 1).re = -u.re - 1 := by simp
        rw [this]
        exact mul_le_mul_of_nonneg_right (hB X (le_of_lt hX)) (by positivity)
    _ = B / u.re := by
        rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) one_pos, Real.one_rpow,
          show -u.re - 1 + 1 = -u.re by ring, neg_div_neg_eq, div_eq_mul_one_div B]

theorem xmellin_holo {h : ℝ → ℂ} {B : ℝ} (hm : AEStronglyMeasurable h (volume.restrict (Ioi 1)))
    (hB : ∀ X, 1 ≤ X → ‖h X‖ ≤ B) :
    DifferentiableOn ℂ (fun u : ℂ => ∫ X in Ioi (1:ℝ), (X : ℂ) ^ (-u - 1) * h X)
      {u | 0 < u.re} := by
  intro u₀ hu₀
  change 0 < u₀.re at hu₀
  have hV : IsOpen {u : ℂ | u₀.re / 2 < u.re} := isOpen_lt continuous_const Complex.continuous_re
  have hd := Std.differentiableOn_integral_of_dominated_ae (μ := volume.restrict (Ioi (1:ℝ))) hV
    (F := fun u (X : ℝ) => (X : ℂ) ^ (-u - 1) * h X) (b := fun X => B * X ^ (-(u₀.re / 2) - 1))
    ((integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).const_mul B)
    (fun u _ => ((Complex.continuous_ofReal.measurable.pow_const _).aestronglyMeasurable).mul hm)
    (fun X u hu => by
      change u₀.re / 2 < u.re at hu
      have hne : -u - 1 ≠ 0 := by
        intro h0
        have := congrArg Complex.re h0
        simp at this
        linarith
      exact ((DifferentiableAt.const_cpow (f := fun s : ℂ => -s - 1) (c := (X : ℂ)) (x := u)
        (by fun_prop) (Or.inr hne)).mul_const (h X)).differentiableWithinAt)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with X hX u hu
      change u₀.re / 2 < u.re at hu
      have hX1 : (1:ℝ) < X := hX
      have hX0 : (0:ℝ) < X := lt_trans one_pos hX1
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hX0, mul_comm]
      have : (-u - 1).re = -u.re - 1 := by simp
      rw [this]
      exact mul_le_mul (hB X hX1.le)
        (Real.rpow_le_rpow_of_exponent_le hX1.le (by linarith)) (by positivity)
        ((norm_nonneg _).trans (hB X hX1.le)))
  have hu₀V : u₀ ∈ {u : ℂ | u₀.re / 2 < u.re} := by change u₀.re / 2 < u₀.re; linarith
  exact ((hd u₀ hu₀V).differentiableAt (hV.mem_nhds hu₀V)).differentiableWithinAt

end Selberg.GapTwo
