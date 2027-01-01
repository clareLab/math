module

public import B0207.Kernel.Horizontal
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

@[expose] public section

namespace B0207

noncomputable section

open MeasureTheory Metric Set

def IsTestFunction (φ : ℝ × ℝ × ℝ → ℝ) : Prop :=
  (∀ n : ℕ, ContDiff ℝ n φ) ∧ tsupport φ ⊆ closedBall 0 (1 / 10000)

def ballVolume : ℝ :=
  volume.real (closedBall (0 : ℝ × ℝ × ℝ) 2)

namespace IsTestFunction

variable {φ : ℝ × ℝ × ℝ → ℝ} (hφ : IsTestFunction φ)

include hφ

theorem contDiff (n : ℕ) : ContDiff ℝ n φ := hφ.1 n

theorem continuous : Continuous φ := (hφ.1 0).continuous

theorem differentiable : Differentiable ℝ φ :=
  (hφ.1 1).differentiable (by norm_num)

theorem hasCompactSupport : HasCompactSupport φ :=
  (isCompact_closedBall 0 _).of_isClosed_subset (isClosed_tsupport φ) hφ.2

theorem eq_zero_of_lt_norm {w : ℝ × ℝ × ℝ} (hw : 1 / 10000 < ‖w‖) : φ w = 0 := by
  apply image_eq_zero_of_notMem_tsupport
  intro hmem
  have := hφ.2 hmem
  rw [mem_closedBall_zero_iff] at this
  linarith

theorem horizontalDerivative (i : Fin 2) :
    IsTestFunction (B0207.horizontalDerivative i φ) := by
  refine ⟨fun n => contDiff_horizontalDerivative i ?_, ?_⟩
  · exact_mod_cast hφ.1 (n + 1)
  · exact (tsupport_horizontalDerivative_subset i φ).trans hφ.2

theorem exists_abs_le : ∃ M, ∀ w, |φ w| ≤ M := by
  obtain ⟨M, hM⟩ := hφ.continuous.bounded_above_of_compact_support hφ.hasCompactSupport
  exact ⟨M, fun w => by simpa [Real.norm_eq_abs] using hM w⟩

theorem eq_zero_of_homogeneousNorm {w : ℝ × ℝ × ℝ} (hw : 1 / 100 < homogeneousNorm w) :
    φ w = 0 := by
  apply hφ.eq_zero_of_lt_norm
  by_contra hle
  push Not at hle
  have h1 : |w.1| ≤ 1 / 10000 := (norm_prod_le_iff.mp hle).1
  have h2 : ‖w.2‖ ≤ 1 / 10000 := (norm_prod_le_iff.mp hle).2
  have h21 : |w.2.1| ≤ 1 / 10000 := (norm_prod_le_iff.mp h2).1
  have h22 : |w.2.2| ≤ 1 / 10000 := (norm_prod_le_iff.mp h2).2
  have hs : Real.sqrt |w.2.2| ≤ 1 / 100 := by
    rw [Real.sqrt_le_left (by norm_num)]
    linarith
  have : homogeneousNorm w ≤ 1 / 100 := by
    simp only [homogeneousNorm]
    simp only [max_le_iff]
    refine ⟨?_, ?_⟩ <;> (try refine ⟨?_, ?_⟩) <;> linarith
  linarith

theorem norm_le_two {i : Fin 2} {h : ℝ} (hh : |h| ≤ 1) {w : ℝ × ℝ × ℝ}
    (hw : φ (heisenbergMul (horizontalStep i (-h)) w) ≠ 0) : ‖w‖ ≤ 2 := by
  have hb : ‖heisenbergMul (horizontalStep i (-h)) w‖ ≤ 1 / 10000 := by
    by_contra hlt
    exact hw (hφ.eq_zero_of_lt_norm (not_le.mp hlt))
  rw [horizontalStep_neg_mul] at hb
  have h1 := (norm_prod_le_iff.mp hb).1
  have h2 := (norm_prod_le_iff.mp (norm_prod_le_iff.mp hb).2).1
  have h3 := (norm_prod_le_iff.mp (norm_prod_le_iff.mp hb).2).2
  have hh' := abs_le.mp hh
  refine norm_prod_le_iff.mpr ⟨?_, norm_prod_le_iff.mpr ⟨?_, ?_⟩⟩ <;>
    fin_cases i <;>
    simp only [horizontalVector, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, Real.norm_eq_abs] at h1 h2 h3 ⊢ <;>
    simp only [Fin.zero_eta, Fin.mk_one, one_ne_zero, ↓reduceIte, mul_neg, mul_one,
      mul_zero, add_zero] at h1 h2 h3 ⊢ <;>
    rw [abs_le] at h1 h2 h3 ⊢ <;>
    constructor <;> nlinarith [h2.1, h2.2, hh'.1, hh'.2]

end IsTestFunction

theorem integral_sq_le_of_bound {f : ℝ × ℝ × ℝ → ℝ} (hf : Continuous f) {B : ℝ}
    (hB : ∀ w, |f w| ≤ B) (hzero : ∀ w, 2 < ‖w‖ → f w = 0) :
    ∫ w, f w ^ 2 ≤ B ^ 2 * ballVolume := by
  have hcs : HasCompactSupport f := HasCompactSupport.intro (isCompact_closedBall 0 2)
    fun w hw => hzero w (by simpa [mem_closedBall_zero_iff] using hw)
  have hint : Integrable (fun w => f w ^ 2) :=
    (show Continuous fun w => f w ^ 2 by fun_prop).integrable_of_hasCompactSupport
      (hcs.comp_left (g := fun x : ℝ => x ^ 2) (by norm_num))
  have hind : Integrable ((closedBall (0 : ℝ × ℝ × ℝ) 2).indicator fun _ => B ^ 2) :=
    (continuous_const.continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)).integrable_indicator
      measurableSet_closedBall
  have hle : (fun w => f w ^ 2) ≤ (closedBall (0 : ℝ × ℝ × ℝ) 2).indicator fun _ => B ^ 2 := by
    intro w
    by_cases hw : w ∈ closedBall (0 : ℝ × ℝ × ℝ) 2
    · rw [indicator_of_mem hw]
      have := hB w
      nlinarith [abs_nonneg (f w), sq_abs (f w)]
    · show f w ^ 2 ≤ _
      rw [indicator_of_notMem hw, hzero w (by simpa [mem_closedBall_zero_iff] using hw)]
      simp
  calc ∫ w, f w ^ 2 ≤ ∫ w, (closedBall (0 : ℝ × ℝ × ℝ) 2).indicator (fun _ => B ^ 2) w :=
        integral_mono hint hind hle
    _ = B ^ 2 * ballVolume := by
        rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul, mul_comm]
        rfl

theorem integral_horizontal_taylor_sq_le {φ : ℝ × ℝ × ℝ → ℝ} (hφ : IsTestFunction φ)
    (i : Fin 2) {M : ℝ}
    (hM : ∀ w, |horizontalDerivative i (horizontalDerivative i φ) w| ≤ M) {h : ℝ}
    (hh : |h| ≤ 1) :
    ∫ w, (φ (heisenbergMul (horizontalStep i (-h)) w) - φ w -
      h * horizontalDerivative i φ w) ^ 2 ≤ (M * h ^ 2) ^ 2 * ballVolume := by
  have hY := hφ.horizontalDerivative i
  refine integral_sq_le_of_bound ?_ (fun w => abs_horizontal_taylor_le i hφ.differentiable
    hY.differentiable hM w h) ?_
  · have hc : Continuous fun w : ℝ × ℝ × ℝ => heisenbergMul (horizontalStep i (-h)) w := by
      unfold heisenbergMul
      fun_prop
    exact ((hφ.continuous.comp hc).sub hφ.continuous).sub
      (continuous_const.mul hY.continuous)
  · intro w hw
    have h1 : φ (heisenbergMul (horizontalStep i (-h)) w) = 0 := by
      by_contra hne
      exact absurd (hφ.norm_le_two hh hne) (not_le.mpr hw)
    rw [h1, hφ.eq_zero_of_lt_norm (by linarith), hY.eq_zero_of_lt_norm (by linarith)]
    ring

def mollifierProfile : ContDiffBump (0 : ℝ × ℝ × ℝ) :=
  ⟨1 / 20000, 1 / 10000, by norm_num, by norm_num⟩

def mollifierNormalizer : ℝ :=
  ∫ w, mollifierProfile w ^ 2

theorem mollifierNormalizer_pos : 0 < mollifierNormalizer := by
  have hc : Continuous fun w => mollifierProfile w ^ 2 := mollifierProfile.continuous.pow 2
  refine hc.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (mollifierProfile.hasCompactSupport.comp_left (g := fun x : ℝ => x ^ 2) (by norm_num))
    (fun w => sq_nonneg _)
    (x := 0) ?_
  rw [mollifierProfile.one_of_mem_closedBall (by simp [mollifierProfile])]
  norm_num

def mollifier (w : ℝ × ℝ × ℝ) : ℝ :=
  (Real.sqrt mollifierNormalizer)⁻¹ * mollifierProfile w

theorem isTestFunction_mollifier : IsTestFunction mollifier := by
  refine ⟨fun n => contDiff_const.mul mollifierProfile.contDiff, ?_⟩
  refine (tsupport_mul_subset_right (f := fun _ => (Real.sqrt mollifierNormalizer)⁻¹)).trans ?_
  rw [mollifierProfile.tsupport_eq]
  rfl

theorem integral_mollifier_sq : ∫ w, mollifier w ^ 2 = 1 := by
  have h : (fun w => mollifier w ^ 2) =
      fun w => (mollifierNormalizer)⁻¹ * mollifierProfile w ^ 2 := by
    funext w
    simp only [mollifier, mul_pow, inv_pow, Real.sq_sqrt mollifierNormalizer_pos.le]
  rw [h, integral_const_mul]
  exact inv_mul_cancel₀ mollifierNormalizer_pos.ne'

end

end B0207
