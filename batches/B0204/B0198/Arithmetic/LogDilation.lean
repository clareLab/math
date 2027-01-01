module

public import B0198.Arithmetic.ScaledIdealLattice
public import B0198.Arithmetic.GeneratorAverage

@[expose] public section

namespace B0198.Arithmetic

open NumberField InfinitePlace mixedEmbedding Units.dirichletUnitTheorem Module
open scoped Classical

variable {K : Type*} [Field K] [NumberField K]

noncomputable def logCoordinates (t : logSpace K) (w : InfinitePlace K) : ℝ :=
  if h : w ≠ w₀ then t ⟨w, h⟩ else -∑ i, t i

theorem logCoordinates_sum (t : logSpace K) : ∑ w, logCoordinates t w = 0 := by
  rw [Fintype.sum_eq_add_sum_subtype_ne _ w₀]
  have he (w : {w : InfinitePlace K // w ≠ w₀}) : logCoordinates t w.val = t w :=
    dite_eq_left w.property
  simp_rw [he]
  simp [logCoordinates]

noncomputable def logScale (t : logSpace K) (w : InfinitePlace K) : ℝ :=
  Real.exp (logCoordinates t w / w.mult)

theorem logScale_pos (t : logSpace K) (w : InfinitePlace K) : 0 < logScale t w :=
  Real.exp_pos _

theorem logScale_product (t : logSpace K) : ∏ w, logScale t w ^ mult w = 1 := by
  have he (w : InfinitePlace K) :
      logScale t w ^ mult w = Real.exp (logCoordinates t w) := by
    rw [logScale, ← Real.exp_nat_mul, mul_div_cancel₀ _ (by exact_mod_cast mult_ne_zero)]
  simp_rw [he, ← Real.exp_sum, logCoordinates_sum, Real.exp_zero]

theorem logScale_dilation (t : logSpace K) {x : mixedSpace K}
    (hx : mixedEmbedding.norm x ≠ 0) :
    logMap (placeDilation (logScale t) (logScale_pos t) x) = t + logMap x := by
  funext w
  rw [logMap_apply, Pi.add_apply, logMap_apply, placeDilation_normAtPlace,
    placeDilation_norm, logScale_product, one_mul, Real.log_mul
      (logScale_pos _ _).ne' (mixedEmbedding.norm_ne_zero_iff.mp hx w)]
  have he : logCoordinates t w.val = t w := dite_eq_left w.property
  rw [logScale, Real.log_exp, he]
  have h : (w.val.mult : ℝ) ≠ 0 := by exact_mod_cast mult_ne_zero
  field_simp
  ring

noncomputable def inverseRadius (L : IntegralIdeal K) (Y : ℝ) :=
  (idealNorm L * Y) ^ (-(Module.finrank ℚ K : ℝ)⁻¹)

theorem inverseRadius_pos (L : IntegralIdeal K) {Y : ℝ} (hy : 0 < Y) :
    0 < inverseRadius L Y := Real.rpow_pos_of_pos (mul_pos (idealNorm_pos _) hy) _

variable (L : IntegralIdeal K) {Y : ℝ} (hy : 0 < Y) (t : logSpace K)

noncomputable def rayScale (L : IntegralIdeal K) (Y : ℝ) (t : logSpace K) (w : InfinitePlace K) :=
  inverseRadius L Y * logScale t w

theorem rayScale_pos (hy : 0 < Y) (w : InfinitePlace K) : 0 < rayScale L Y t w :=
  mul_pos (inverseRadius_pos L hy) (logScale_pos _ _)

include hy in
theorem rayScale_product : ∏ w, rayScale L Y t w ^ mult w = (idealNorm L * Y)⁻¹ := by
  simp only [rayScale, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, sum_mult_eq,
    logScale_product, mul_one]
  rw [inverseRadius, Real.rpow_neg (mul_pos (idealNorm_pos L) hy).le, inv_pow, ← Real.rpow_natCast,
    Real.rpow_inv_rpow (mul_pos (idealNorm_pos L) hy).le (Nat.cast_ne_zero.mpr finrank_pos.ne')]

noncomputable def rayDilation (L : IntegralIdeal K) (t : logSpace K) (hy : 0 < Y) :=
  placeDilation (rayScale L Y t) (rayScale_pos L t hy)

include hy in
theorem rayDilation_norm (x : mixedSpace K) :
    mixedEmbedding.norm (rayDilation L t hy x) = mixedEmbedding.norm x / idealNorm L / Y := by
  rw [rayDilation, placeDilation_norm, rayScale_product L hy t, ← div_eq_inv_mul, div_div]

theorem rayDilation_logMap {x : mixedSpace K} (hx : mixedEmbedding.norm x ≠ 0) :
    logMap (rayDilation L t hy x) = t + logMap x := by
  have he : rayDilation L t hy x = inverseRadius L Y •
      placeDilation (logScale t) (logScale_pos t) x :=
    Prod.ext (funext fun _ => mul_smul _ _ _) (funext fun _ => mul_smul _ _ _)
  rw [he, logMap_real_smul (by rw [placeDilation_norm, logScale_product, one_mul]; exact hx)
    (inverseRadius_pos _ hy).ne', logScale_dilation t hx]

theorem rayDilation_sign (x : mixedSpace K) : signSet (rayDilation L t hy x) = signSet x := by
  ext w
  change rayScale L Y t w.val * x.1 w ≤ 0 ↔ x.1 w ≤ 0
  nth_rw 1 [← mul_zero (rayScale L Y t w.val)]
  exact mul_le_mul_iff_right₀ (rayScale_pos L t hy w.val)

end B0198.Arithmetic
