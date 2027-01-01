module

public import B0207.Group.Measure
public import B0207.Metric.PathMetric
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.Homeomorph.Defs

@[expose] public section

namespace B0207

noncomputable section

open MeasureTheory Measure

def heisenbergMulEquiv (x : ℝ × ℝ × ℝ) : (ℝ × ℝ × ℝ) ≃ᵐ (ℝ × ℝ × ℝ) where
  toFun := heisenbergMul x
  invFun := heisenbergMul (heisenbergInv x)
  left_inv z := heisenbergInv_mul_cancel_left x z
  right_inv z := heisenbergMul_inv_cancel_left x z
  measurable_toFun := measurable_heisenbergMul_left x
  measurable_invFun := measurable_heisenbergMul_left _

def dilationEquiv {r : ℝ} (hr : r ≠ 0) : (ℝ × ℝ × ℝ) ≃ᵐ (ℝ × ℝ × ℝ) where
  toFun := dilation r
  invFun := dilation r⁻¹
  left_inv g := by simp only [dilation_dilation, inv_mul_cancel₀ hr, dilation_one]
  right_inv g := by simp only [dilation_dilation, mul_inv_cancel₀ hr, dilation_one]
  measurable_toFun := measurable_dilation r
  measurable_invFun := measurable_dilation r⁻¹

theorem integral_comp_heisenbergMul_left (x : ℝ × ℝ × ℝ) (G : ℝ × ℝ × ℝ → ℝ) :
    ∫ z, G (heisenbergMul x z) = ∫ z, G z := by
  have h := integral_map_equiv (μ := volume) (heisenbergMulEquiv x) G
  have hm : Measure.map (heisenbergMulEquiv x) volume = volume :=
    (measurePreserving_heisenbergMul_left x).map_eq
  rw [hm] at h
  exact h.symm

theorem integral_comp_dilation {r : ℝ} (hr : 0 < r) (G : ℝ × ℝ × ℝ → ℝ) :
    ∫ w, G (dilation r w) = (r ^ 4)⁻¹ * ∫ z, G z := by
  have h := integral_map_equiv (μ := volume) (dilationEquiv hr.ne') G
  have hm : Measure.map (dilationEquiv hr.ne') volume = ENNReal.ofReal (r ^ 4)⁻¹ • volume :=
    map_dilation_volume hr
  rw [hm, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul] at h
  exact h.symm

theorem integral_comp_scaledTranslateMap {r : ℝ} (hr : 0 < r) (x : ℝ × ℝ × ℝ)
    (G : ℝ × ℝ × ℝ → ℝ) :
    ∫ z, G (dilation r⁻¹ (heisenbergMul (heisenbergInv x) z)) = r ^ 4 * ∫ z, G z := by
  rw [integral_comp_heisenbergMul_left (heisenbergInv x) (fun v => G (dilation r⁻¹ v)),
    integral_comp_dilation (inv_pos.mpr hr), inv_pow, inv_inv]

def scaledTranslate (r : ℝ) (x : ℝ × ℝ × ℝ) (φ : ℝ × ℝ × ℝ → ℝ) : ℝ × ℝ × ℝ → ℝ :=
  fun z => (r ^ 2)⁻¹ * φ (dilation r⁻¹ (heisenbergMul (heisenbergInv x) z))

theorem integral_scaledTranslate_mul {r : ℝ} (hr : 0 < r) (x : ℝ × ℝ × ℝ)
    (φ χ : ℝ × ℝ × ℝ → ℝ) :
    ∫ z, scaledTranslate r x φ z * scaledTranslate r x χ z = ∫ w, φ w * χ w := by
  have h : (fun z => scaledTranslate r x φ z * scaledTranslate r x χ z) = fun z =>
      (r ^ 4)⁻¹ * ((fun w => φ w * χ w) (dilation r⁻¹ (heisenbergMul (heisenbergInv x) z))) := by
    funext z
    simp only [scaledTranslate]
    ring
  rw [h, integral_const_mul, integral_comp_scaledTranslateMap hr x (fun w => φ w * χ w)]
  have : r ^ 4 ≠ 0 := by positivity
  field_simp

theorem scaledTranslate_heisenbergMul_horizontalStep {r : ℝ} (x : ℝ × ℝ × ℝ) (i : Fin 2)
    (t : ℝ) (φ : ℝ × ℝ × ℝ → ℝ) :
    scaledTranslate r (heisenbergMul x (horizontalStep i t)) φ =
      scaledTranslate r x (fun w => φ (heisenbergMul (horizontalStep i (-(t / r))) w)) := by
  funext z
  simp only [scaledTranslate]
  congr 2
  rw [heisenbergInv_mul_rev, heisenbergInv_horizontalStep, heisenbergMul_assoc,
    dilation_heisenbergMul, dilation_horizontalStep]
  congr 2
  ring

theorem homogeneousNorm_dilation {s : ℝ} (hs : 0 < s) (g : ℝ × ℝ × ℝ) :
    homogeneousNorm (dilation s g) = s * homogeneousNorm g := by
  simp only [homogeneousNorm, dilation, abs_mul, abs_of_pos hs,
    abs_of_pos (pow_pos hs 2)]
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hs.le, mul_max_of_nonneg _ _ hs.le,
    mul_max_of_nonneg _ _ hs.le]

theorem scaledTranslate_eq_zero {r ε : ℝ} (hr : 0 < r) {x z : ℝ × ℝ × ℝ}
    {φ : ℝ × ℝ × ℝ → ℝ} (hφ : ∀ w, ε < homogeneousNorm w → φ w = 0)
    (hz : 10 * ε * r < heisenbergDist x z) : scaledTranslate r x φ z = 0 := by
  simp only [scaledTranslate]
  rw [hφ _ ?_, mul_zero]
  by_contra hle0
  have hle := not_lt.mp hle0
  rw [homogeneousNorm_dilation (inv_pos.mpr hr)] at hle
  have h1 := heisenbergDist_le_homogeneousNorm x z
  have h2 : homogeneousNorm (heisenbergMul (heisenbergInv x) z) ≤ r * ε := by
    rwa [inv_mul_le_iff₀ hr] at hle
  nlinarith

theorem continuous_scaledTranslate (r : ℝ) (x : ℝ × ℝ × ℝ) {φ : ℝ × ℝ × ℝ → ℝ}
    (hφ : Continuous φ) : Continuous (scaledTranslate r x φ) := by
  unfold scaledTranslate dilation heisenbergMul heisenbergInv
  fun_prop

def scaledTranslateHomeomorph {r : ℝ} (hr : r ≠ 0) (x : ℝ × ℝ × ℝ) :
    (ℝ × ℝ × ℝ) ≃ₜ (ℝ × ℝ × ℝ) where
  toFun z := dilation r⁻¹ (heisenbergMul (heisenbergInv x) z)
  invFun v := heisenbergMul x (dilation r v)
  left_inv z := by
    simp only [dilation_dilation, mul_inv_cancel₀ hr, dilation_one,
      heisenbergMul_inv_cancel_left]
  right_inv v := by
    simp only [heisenbergInv_mul_cancel_left, dilation_dilation, inv_mul_cancel₀ hr,
      dilation_one]
  continuous_toFun := by
    unfold dilation heisenbergMul heisenbergInv
    fun_prop
  continuous_invFun := by
    unfold dilation heisenbergMul
    fun_prop

theorem hasCompactSupport_scaledTranslate {r : ℝ} (hr : r ≠ 0) (x : ℝ × ℝ × ℝ)
    {φ : ℝ × ℝ × ℝ → ℝ} (hφ : HasCompactSupport φ) :
    HasCompactSupport (scaledTranslate r x φ) := by
  have h := (hφ.comp_homeomorph (scaledTranslateHomeomorph hr x)).mul_left
    (f := fun _ => (r ^ 2)⁻¹)
  exact h

end

end B0207
