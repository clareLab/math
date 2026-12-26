module

public import B0070.Gaussian.Mehler
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

namespace B0070

open MeasureTheory ProbabilityTheory Real Set
open scoped RealInnerProductSpace ENNReal

variable {n : ℕ}

theorem mehlerKernel_eq_exp {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) (y z : EuclideanSpace ℝ (Fin n)) :
    mehlerKernel s y z = exp (-((n : ℝ) / 2) * log (1 - s ^ 2) +
      (‖z‖ ^ 2 / 2 - ‖z - s • y‖ ^ 2 / (2 * (1 - s ^ 2)))) := by
  have h1 := one_sub_sq_pos hs
  rw [mehlerKernel_eq hs, exp_add]
  congr 1
  rw [← Real.exp_log (pow_pos (Real.sqrt_pos.2 h1) n), ← exp_neg, Real.log_pow,
    Real.log_sqrt h1.le]
  congr 1
  ring

theorem hasDerivAt_mehlerKernel_line {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1)
    (y z e : EuclideanSpace ℝ (Fin n)) (θ : ℝ) :
    HasDerivAt (fun θ : ℝ ↦ mehlerKernel s (y + θ • e) z)
      (mehlerKernel s (y + θ • e) z * ⟪(s / (1 - s ^ 2)) • (z - s • (y + θ • e)), e⟫) θ := by
  have h1 := one_sub_sq_pos hs
  have hf : HasDerivAt (fun θ : ℝ ↦ z - s • (y + θ • e)) (-(s • e)) θ := by
    have := ((((hasDerivAt_id θ).smul_const e).const_add y).const_smul s).const_sub z
    simpa using this
  have hn := hf.norm_sq
  have hΛ := ((hn.div_const (2 * (1 - s ^ 2))).const_sub (‖z‖ ^ 2 / 2)).const_add
    (-((n : ℝ) / 2) * log (1 - s ^ 2))
  have h := hΛ.exp
  simp_rw [mehlerKernel_eq_exp hs]
  convert h using 1
  rw [inner_smul_left, inner_neg_right, inner_smul_right]
  simp only [conj_trivial]
  field_simp

theorem hasDerivAt_inner_line {s : ℝ} (y z e : EuclideanSpace ℝ (Fin n)) (he : ‖e‖ = 1)
    (θ : ℝ) :
    HasDerivAt (fun θ : ℝ ↦ ⟪(s / (1 - s ^ 2)) • (z - s • (y + θ • e)), e⟫)
      (-(s ^ 2 / (1 - s ^ 2))) θ := by
  have hf := (((((hasDerivAt_id' θ).smul_const e).const_add y).const_smul s).const_sub
    z).const_smul (s / (1 - s ^ 2))
  have h := hf.inner ℝ (hasDerivAt_const θ e)
  convert h using 1
  rw [inner_zero_right, zero_add, inner_smul_left, inner_neg_left, inner_smul_left,
    one_smul, real_inner_self_eq_norm_sq, he]
  simp only [conj_trivial]
  ring

theorem hasDerivAt_mehlerKernel_time {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1)
    (y z : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun s ↦ mehlerKernel s y z)
      (mehlerKernel s y z * ((n : ℝ) * s / (1 - s ^ 2) + ⟪z - s • y, y⟫ / (1 - s ^ 2) -
        s * ‖z - s • y‖ ^ 2 / (1 - s ^ 2) ^ 2)) s := by
  have h1 := one_sub_sq_pos hs
  have hev : (fun s ↦ mehlerKernel s y z) =ᶠ[nhds s] fun s ↦ exp (-((n : ℝ) / 2) *
      log (1 - s ^ 2) + (‖z‖ ^ 2 / 2 - ‖z - s • y‖ ^ 2 / (2 * (1 - s ^ 2)))) := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with s' hs'
    exact mehlerKernel_eq_exp hs' y z
  have hd := hasDerivAt_const_sub_sq 1 s
  have hlog := (hd.log h1.ne').const_mul (-((n : ℝ) / 2))
  have hf : HasDerivAt (fun s : ℝ ↦ z - s • y) (-y) s := by
    have := ((hasDerivAt_id s).smul_const y).const_sub z
    simpa using this
  have hq := hf.norm_sq.div (hd.const_mul 2) (by positivity)
  have h := (hlog.add ((hq.const_sub (‖z‖ ^ 2 / 2)))).exp
  refine (h.congr_of_eventuallyEq hev).congr_deriv ?_
  simp only [Pi.add_apply, Pi.div_apply]
  rw [← mehlerKernel_eq_exp hs]
  congr 1
  rw [inner_neg_right]
  field_simp
  ring

theorem mul_logDeriv_mehlerKernel_eq_sum (s : ℝ) (hs : s ∈ Ioo (-1 : ℝ) 1)
    (y z : EuclideanSpace ℝ (Fin n)) :
    s * ((n : ℝ) * s / (1 - s ^ 2) + ⟪z - s • y, y⟫ / (1 - s ^ 2) -
      s * ‖z - s • y‖ ^ 2 / (1 - s ^ 2) ^ 2) =
      ∑ i, ⟪EuclideanSpace.basisFun (Fin n) ℝ i, y⟫ *
          ⟪(s / (1 - s ^ 2)) • (z - s • y), EuclideanSpace.basisFun (Fin n) ℝ i⟫ -
        ∑ i, (⟪(s / (1 - s ^ 2)) • (z - s • y), EuclideanSpace.basisFun (Fin n) ℝ i⟫ ^ 2 -
          s ^ 2 / (1 - s ^ 2)) := by
  have h1 := one_sub_sq_pos hs
  set b := EuclideanSpace.basisFun (Fin n) ℝ
  set G := (s / (1 - s ^ 2)) • (z - s • y)
  have hy : ∑ i, ⟪b i, y⟫ * ⟪G, b i⟫ = ⟪G, y⟫ := by
    rw [← b.sum_inner_mul_inner G y]
    congr 1
    ext i
    ring
  have hG : ∑ i, (⟪G, b i⟫ ^ 2 - s ^ 2 / (1 - s ^ 2)) = ‖G‖ ^ 2 - n * (s ^ 2 / (1 - s ^ 2)) := by
    rw [Finset.sum_sub_distrib, OrthonormalBasis.sum_sq_inner_left, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hy, hG]
  simp only [G, inner_smul_left, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, conj_trivial]
  field_simp
  ring

end B0070
