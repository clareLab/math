module

public import B0182.ShiftSystem.Cylinder
public import Mathlib.Probability.Martingale.Convergence

@[expose] public section

namespace B0182

open MeasureTheory Filter Topology
open scoped ENNReal

variable {q : ℕ} [NeZero q] {β : Type*} [MeasurableSpace β]

omit [NeZero q] in
theorem exists_eq_comp_restrictionMap {N : ℕ} {f : ((ℕ →₀ ZMod q) → β) → ℝ}
    (hf : StronglyMeasurable[cylinderAlgebra q β N] f) :
    ∃ F : ((Fin N → ZMod q) → β) → ℝ, ∀ x, f x = F (restrictionMap q β N x) := by
  have key : ∀ x y, restrictionMap q β N x = restrictionMap q β N y → f y = f x := by
    intro x y hxy
    have hm : MeasurableSet[cylinderAlgebra q β N] (f ⁻¹' {f x}) :=
      hf.measurable (measurableSet_singleton (f x))
    obtain ⟨T, -, hT⟩ := hm
    have hx : restrictionMap q β N x ∈ T := by
      have : x ∈ restrictionMap q β N ⁻¹' T := by
        rw [hT]
        exact rfl
      exact this
    have hy : y ∈ restrictionMap q β N ⁻¹' T := by
      show restrictionMap q β N y ∈ T
      rw [← hxy]
      exact hx
    rw [hT] at hy
    exact hy
  classical
  refine ⟨fun w => if h : ∃ x, restrictionMap q β N x = w then f h.choose else 0, fun x => ?_⟩
  have h : ∃ x', restrictionMap q β N x' = restrictionMap q β N x := ⟨x, rfl⟩
  simp only [h, dite_true]
  exact key _ _ h.choose_spec

theorem exists_restrictionMap_approx {μ : Measure ((ℕ →₀ ZMod q) → β)} [IsProbabilityMeasure μ]
    {u : ((ℕ →₀ ZMod q) → β) → ℂ} (hu : Measurable u) (hub : ∀ x, ‖u x‖ ≤ 1) {η : ℝ}
    (hη : 0 < η) : ∃ (N : ℕ) (h : ((ℕ →₀ ZMod q) → β) → ℂ), Measurable h ∧ Integrable h μ ∧
      (∃ F : ((Fin N → ZMod q) → β) → ℂ, ∀ x, h x = F (restrictionMap q β N x)) ∧
      ∫ x, ‖u x - h x‖ ∂μ < η := by
  set ℱ := cylinderFiltration q β with hℱ
  have hsup : ∀ g : ((ℕ →₀ ZMod q) → β) → ℝ, Measurable g → StronglyMeasurable[⨆ n, ℱ n] g := by
    intro g hg
    have e : (⨆ n, ℱ n) = (MeasurableSpace.pi : MeasurableSpace ((ℕ →₀ ZMod q) → β)) :=
      iSup_cylinderAlgebra
    rw [e]
    exact hg.stronglyMeasurable
  have hre : Integrable (fun x => (u x).re) μ := Integrable.of_bound
    (Complex.measurable_re.comp hu).aestronglyMeasurable 1
    (ae_of_all _ fun x => (Complex.abs_re_le_norm _).trans (hub x))
  have him : Integrable (fun x => (u x).im) μ := Integrable.of_bound
    (Complex.measurable_im.comp hu).aestronglyMeasurable 1
    (ae_of_all _ fun x => (Complex.abs_im_le_norm _).trans (hub x))
  have t1 := hre.tendsto_eLpNorm_condExp (ℱ := ℱ) (hsup _ (Complex.measurable_re.comp hu))
  have t2 := him.tendsto_eLpNorm_condExp (ℱ := ℱ) (hsup _ (Complex.measurable_im.comp hu))
  have hη2 : (0 : ℝ≥0∞) < ENNReal.ofReal (η / 2) := ENNReal.ofReal_pos.2 (by positivity)
  obtain ⟨N, hN⟩ := ((t1.eventually (gt_mem_nhds hη2)).and
    (t2.eventually (gt_mem_nhds hη2))).exists
  set gr := μ[fun x => (u x).re | ℱ N] with hgr
  set gi := μ[fun x => (u x).im | ℱ N] with hgi
  have hgrm : StronglyMeasurable[cylinderAlgebra q β N] gr := stronglyMeasurable_condExp
  have hgim : StronglyMeasurable[cylinderAlgebra q β N] gi := stronglyMeasurable_condExp
  obtain ⟨Fr, hFr⟩ := exists_eq_comp_restrictionMap hgrm
  obtain ⟨Fi, hFi⟩ := exists_eq_comp_restrictionMap hgim
  have hgrm' : Measurable gr := (hgrm.mono (ℱ.le N)).measurable
  have hgim' : Measurable gi := (hgim.mono (ℱ.le N)).measurable
  refine ⟨N, fun x => (gr x : ℂ) + (gi x : ℂ) * Complex.I,
    (Complex.measurable_ofReal.comp hgrm').add
      ((Complex.measurable_ofReal.comp hgim').mul measurable_const),
    (integrable_condExp.ofReal.add (integrable_condExp.ofReal.mul_const _)),
    ⟨fun w => (Fr w : ℂ) + (Fi w : ℂ) * Complex.I, fun x => by simp only [hFr x, hFi x]⟩, ?_⟩
  have hir : Integrable (fun x => gr x - (u x).re) μ := integrable_condExp.sub hre
  have hii : Integrable (fun x => gi x - (u x).im) μ := integrable_condExp.sub him
  have hbound : ∀ x, ‖u x - ((gr x : ℂ) + (gi x : ℂ) * Complex.I)‖ ≤
      ‖gr x - (u x).re‖ + ‖gi x - (u x).im‖ := by
    intro x
    refine (Complex.norm_le_abs_re_add_abs_im _).trans (le_of_eq ?_)
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_im, Complex.add_im,
      Complex.mul_im, Real.norm_eq_abs]
    rw [abs_sub_comm (u x).re, abs_sub_comm (u x).im]
    ring_nf
  have e1 : ∫ x, ‖gr x - (u x).re‖ ∂μ < η / 2 := by
    rw [integral_norm_eq_lintegral_eNorm hir.aestronglyMeasurable,
      ← eLpNorm_one_eq_lintegral_eNorm]
    exact (ENNReal.toReal_lt_of_lt_ofReal hN.1)
    exact hir.aestronglyMeasurable
  have e2 : ∫ x, ‖gi x - (u x).im‖ ∂μ < η / 2 := by
    rw [integral_norm_eq_lintegral_eNorm hii.aestronglyMeasurable,
      ← eLpNorm_one_eq_lintegral_eNorm]
    exact (ENNReal.toReal_lt_of_lt_ofReal hN.2)
    exact hii.aestronglyMeasurable
  calc ∫ x, ‖u x - ((gr x : ℂ) + (gi x : ℂ) * Complex.I)‖ ∂μ
      ≤ ∫ x, (‖gr x - (u x).re‖ + ‖gi x - (u x).im‖) ∂μ :=
        integral_mono_of_nonneg (ae_of_all _ fun x => norm_nonneg _) (hir.norm.add hii.norm)
          (ae_of_all _ hbound)
    _ = ∫ x, ‖gr x - (u x).re‖ ∂μ + ∫ x, ‖gi x - (u x).im‖ ∂μ := integral_add hir.norm hii.norm
    _ < η := by linarith

end B0182
