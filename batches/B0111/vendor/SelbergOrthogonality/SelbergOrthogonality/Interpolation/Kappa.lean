module

public import SelbergDefinitions.Interpolation.Kappa
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import SelbergOrthogonality.Interpolation.Calculus

@[expose] public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped ContDiff Topology

namespace Selberg.Interpolation

theorem kap_contDiff : ContDiff ℝ ∞ kap := by
  have hd : ContDiff ℝ ∞ kapDensity := kapBump.contDiff_normed
  unfold kap
  exact (contDiff_const.mul (hd.comp (contDiff_id.sub contDiff_const))).sub
    (contDiff_const.mul (hd.comp (contDiff_id.sub contDiff_const)))

private theorem kapDensity_zero {z : ℝ} (hz : 1 / 8 ≤ |z|) : kapDensity z = 0 := by
  apply Function.notMem_support.mp
  rw [kapDensity, kapBump.support_normed_eq, Real.ball_eq_Ioo]
  change z ∉ Ioo (0 - 1 / 8) (0 + 1 / 8)
  intro h
  exact (not_lt_of_ge hz) (abs_lt.mpr ⟨by linarith [h.1], by linarith [h.2]⟩)

private theorem kap_zero_of_notMem {z : ℝ} (hz : z ∉ Icc (1 / 8 : ℝ) (7 / 8)) :
    kap z = 0 := by
  have hz' : z < 1 / 8 ∨ 7 / 8 < z := by
    simpa only [mem_Icc, not_and_or, not_le] using hz
  have h₁ : 1 / 8 ≤ |z - 1 / 4| := by
    rcases hz' with h | h
    · rw [abs_of_nonpos (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith)]; linarith
  have h₂ : 1 / 8 ≤ |z - 3 / 4| := by
    rcases hz' with h | h
    · rw [abs_of_nonpos (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith)]; linarith
  rw [kap, kapDensity_zero h₁, kapDensity_zero h₂, mul_zero, mul_zero, sub_zero]

theorem kap_tsupport : tsupport kap ⊆ Ioo 0 1 := by
  have hs : Function.support kap ⊆ Icc (1 / 8 : ℝ) (7 / 8) :=
    fun z hz => by by_contra h; exact hz (kap_zero_of_notMem h)
  exact (closure_minimal hs isClosed_Icc).trans (fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩)

theorem kap_of_not_mem {z : ℝ} (hz : z ∉ Icc (0 : ℝ) 1) : kap z = 0 :=
  Function.notMem_support.mp fun h => hz (Ioo_subset_Icc_self (kap_tsupport (subset_closure h)))

private theorem kapDensity_bound (z : ℝ) : |kapDensity z| ≤ 9 / 2 := by
  have hb : ((2 : ℝ) / 9) ≤ ∫ x, kapBump x := by
    have hi : Integrable (indicator (Icc (-(1 / 9) : ℝ) (1 / 9)) (fun _ => (1 : ℝ))) :=
      (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
    have hle : ∀ x : ℝ, indicator (Icc (-(1 / 9) : ℝ) (1 / 9)) (fun _ => (1 : ℝ)) x ≤ kapBump x := by
      intro x
      by_cases hx : x ∈ Icc (-(1 / 9) : ℝ) (1 / 9)
      · rw [indicator_of_mem hx, kapBump.one_of_mem_closedBall]
        simpa [Real.closedBall_eq_Icc, kapBump] using hx
      · rw [indicator_of_notMem hx]; exact kapBump.nonneg
    have h := integral_mono hi kapBump.integrable hle
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one, volume_real_Icc] at h
    norm_num at h
    exact h
  rw [kapDensity, abs_of_nonneg (kapBump.nonneg_normed (μ := volume) z), ContDiffBump.normed_def]
  apply (div_le_iff₀ (by linarith)).mpr
  have h := kapBump.le_one (x := z)
  linarith

theorem abs_kap_le (z : ℝ) : |kap z| ≤ 9 := by
  unfold kap
  have h := abs_sub ((3 / 2) * kapDensity (z - 1 / 4)) ((1 / 2) * kapDensity (z - 3 / 4))
  rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (3 / 2 : ℝ)),
    abs_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))] at h
  linarith [kapDensity_bound (z - 1 / 4), kapDensity_bound (z - 3 / 4)]

theorem kapSlope_exists : ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ‖deriv kap z‖ ≤ C := by
  have hc : HasCompactSupport kap := by
    have hs : tsupport kap ⊆ Icc (0 : ℝ) 1 := kap_tsupport.trans Ioo_subset_Icc_self
    exact isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hs
  obtain ⟨C, hC⟩ := hc.deriv.exists_bound_of_continuous
    (kap_contDiff.continuous_deriv (by norm_num))
  exact ⟨max C 0, le_max_right _ _, fun z => (hC z).trans (le_max_left _ _)⟩

def kapSlope : ℝ := Classical.choose kapSlope_exists

theorem kapSlope_nonneg : 0 ≤ kapSlope := (Classical.choose_spec kapSlope_exists).1

theorem kap_lipschitz (a b : ℝ) : |kap a - kap b| ≤ kapSlope * |a - b| := by
  have hd : Differentiable ℝ kap := kap_contDiff.differentiable (by norm_num)
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun x _ => hd x) (fun x _ => (Classical.choose_spec kapSlope_exists).2 x)
    (convex_univ : Convex ℝ (univ : Set ℝ)) (mem_univ b) (mem_univ a)
  simpa only [kapSlope, Real.norm_eq_abs] using h

def kapWindowBound : ℝ := 9 + 2 * kapSlope

theorem kapWindowBound_nonneg : 0 ≤ kapWindowBound := by
  unfold kapWindowBound
  linarith [kapSlope_nonneg]

private theorem kapDensity_firstMoment : ∫ x, kapDensity x * x = 0 := by
  have he : (fun x : ℝ => kapDensity (-x) * -x) = fun x => -(kapDensity x * x) := by
    ext x
    rw [kapDensity, kapBump.normed_neg, mul_neg]
  have h := integral_neg_eq_self (fun x : ℝ => kapDensity x * x) volume
  rw [he, integral_neg] at h
  linarith

private theorem kapDensity_mul_integrable : Integrable (fun x : ℝ => kapDensity x * x) :=
  (kapBump.continuous_normed.mul continuous_id).integrable_of_hasCompactSupport
    (kapBump.hasCompactSupport_normed.mul_right)

private theorem shiftedKapDensity_firstMoment (c : ℝ) :
    ∫ z, kapDensity (z - c) * z = c := by
  have he : (fun z => kapDensity (z - c) * z) = fun z =>
      kapDensity (z - c) * (z - c) + c * kapDensity (z - c) := by
    ext z
    ring
  have hd : Integrable kapDensity := kapBump.integrable_normed
  rw [he, integral_add (kapDensity_mul_integrable.comp_sub_right c)
    ((hd.const_mul c).comp_sub_right c)]
  change (∫ z, (fun x : ℝ => kapDensity x * x) (z - c)) +
    (∫ z, (fun x : ℝ => c * kapDensity x) (z - c)) = c
  rw [integral_sub_right_eq_self (fun x : ℝ => kapDensity x * x) c,
    integral_sub_right_eq_self (fun x : ℝ => c * kapDensity x) c, kapDensity_firstMoment,
    integral_const_mul, show (∫ x, kapDensity x) = 1 from kapBump.integral_normed, zero_add, mul_one]

private theorem shiftedKapDensity_integrable (c : ℝ) :
    Integrable (fun z => kapDensity (z - c)) :=
  kapBump.integrable_normed.comp_sub_right c

private theorem shiftedKapDensity_mul_integrable (c : ℝ) :
    Integrable (fun z => kapDensity (z - c) * z) := by
  have he : (fun z => kapDensity (z - c) * z) =
      (fun z => kapDensity (z - c) * (z - c) + c * kapDensity (z - c)) := by
    ext z
    ring
  rw [he]
  exact (kapDensity_mul_integrable.comp_sub_right c).add
    ((shiftedKapDensity_integrable c).const_mul c)

theorem kap_integral_one : ∫ z in Icc (0 : ℝ) 1, kap z = 1 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hz => kap_of_not_mem hz]
  unfold kap
  rw [integral_sub ((shiftedKapDensity_integrable (1 / 4)).const_mul _)
    ((shiftedKapDensity_integrable (3 / 4)).const_mul _), integral_const_mul, integral_const_mul,
    integral_sub_right_eq_self, integral_sub_right_eq_self,
    show (∫ x, kapDensity x) = 1 from kapBump.integral_normed]
  norm_num

theorem kap_integral_mul : ∫ z in Icc (0 : ℝ) 1, kap z * z = 0 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hz => by rw [kap_of_not_mem hz, zero_mul]]
  have he (z : ℝ) : kap z * z = (3 / 2) * (kapDensity (z - 1 / 4) * z) -
      (1 / 2) * (kapDensity (z - 3 / 4) * z) := by unfold kap; ring
  simp_rw [he]
  rw [integral_sub ((shiftedKapDensity_mul_integrable (1 / 4)).const_mul _)
    ((shiftedKapDensity_mul_integrable (3 / 4)).const_mul _),
    integral_const_mul, integral_const_mul, shiftedKapDensity_firstMoment,
    shiftedKapDensity_firstMoment]
  norm_num

theorem kap_measurable : Measurable kap := kap_contDiff.continuous.measurable

theorem kap_integrableOn : IntegrableOn kap (Icc (0 : ℝ) 1) :=
  kap_contDiff.continuous.continuousOn.integrableOn_Icc

end Selberg.Interpolation
