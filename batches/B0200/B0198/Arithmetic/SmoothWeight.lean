module

public import B0198.Arithmetic.LogWeight
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

public section

namespace B0198.Arithmetic

open NumberField InfinitePlace mixedEmbedding Units.dirichletUnitTheorem Filter
open scoped Classical ContDiff Topology

variable {K : Type*} [Field K] [NumberField K]
variable {x : mixedSpace K}

theorem smooth_normAtPlace (hx : mixedEmbedding.norm x ≠ 0) (w : InfinitePlace K) :
    ContDiffAt ℝ ∞ (normAtPlace w) x := by
  have hn := mixedEmbedding.norm_ne_zero_iff.mp hx w
  rcases w.isReal_or_isComplex with h | h
  · rw [normAtPlace_apply_of_isReal h, norm_ne_zero_iff] at hn
    rw [funext (normAtPlace_apply_of_isReal h)]
    exact (contDiffAt_norm ℝ hn).comp x (by fun_prop)
  · rw [normAtPlace_apply_of_isComplex h, norm_ne_zero_iff] at hn
    rw [funext (normAtPlace_apply_of_isComplex h)]
    exact (contDiffAt_norm ℝ hn).comp x (by fun_prop)

theorem smooth_mixedNorm (hx : mixedEmbedding.norm x ≠ 0) :
    ContDiffAt ℝ ∞ mixedEmbedding.norm x := by
  rw [funext (mixedEmbedding.norm_apply (K := K))]
  exact contDiffAt_prod fun w _ => (smooth_normAtPlace hx w).pow w.mult

theorem smooth_logMap (hx : mixedEmbedding.norm x ≠ 0) : ContDiffAt ℝ ∞ logMap x := by
  apply contDiffAt_pi.mpr
  intro w
  simp only [logMap_apply]
  exact contDiffAt_const.mul (((smooth_normAtPlace hx w.val).log
    (mixedEmbedding.norm_ne_zero_iff.mp hx w.val)).sub
      (((smooth_mixedNorm hx).log hx).mul contDiffAt_const))

theorem eventually_signSet (hx : mixedEmbedding.norm x ≠ 0) :
    ∀ᶠ y in 𝓝 x, signSet y = signSet x := by
  have h (w : {w : InfinitePlace K // IsReal w}) :
      ∀ᶠ y in 𝓝 x, y.1 w ≤ 0 ↔ x.1 w ≤ 0 := by
    have hn := mixedEmbedding.norm_ne_zero_iff.mp hx w.val
    rw [normAtPlace_apply_of_isReal w.property, norm_ne_zero_iff] at hn
    have hc : Continuous fun y : mixedSpace K => y.1 w := by fun_prop
    rcases hn.lt_or_gt with hl | hl
    · exact (hc.continuousAt.eventually (gt_mem_nhds hl)).mono fun y hy =>
        iff_of_true hy.le hl.le
    · exact (hc.continuousAt.eventually (lt_mem_nhds hl)).mono fun y hy =>
        iff_of_false hy.not_ge hl.not_ge
  exact (eventually_all.mpr h).mono fun y hy => Set.ext hy

theorem smooth_signedWeight {B : logSpace K → ℝ} {W : ℝ → ℂ}
    (hb : ContDiff ℝ ∞ B) (hw : ContDiff ℝ ∞ W) (h0 : 0 ∉ tsupport W)
    (s : RealSigns K) : ContDiff ℝ ∞ (signedWeight B W s) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : mixedEmbedding.norm x = 0
  · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    have he := (mixedEmbedding.continuous_norm K).continuousAt (x := x)
    rw [ContinuousAt, hx] at he
    filter_upwards [he.eventually (notMem_tsupport_iff_eventuallyEq.mp h0)] with y hy
    change W (mixedEmbedding.norm y) = 0 at hy
    simp [signedWeight, hy]
  by_cases hs : signSet x = s
  · apply ((hb.contDiffAt.comp x (smooth_logMap hx)).smul
      (hw.contDiffAt.comp x (smooth_mixedNorm hx))).congr_of_eventuallyEq
    filter_upwards [eventually_signSet hx] with y hy
    exact ite_eq_left (hy.trans hs)
  · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [eventually_signSet hx] with y hy
    exact ite_eq_right fun e => hs (hy.symm.trans e)

end B0198.Arithmetic
