module

public import B0207.Group.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Group.Measure

@[expose] public section

namespace B0207

noncomputable section

open MeasureTheory Measure

theorem measurable_heisenbergMul_left (x : ℝ × ℝ × ℝ) : Measurable (heisenbergMul x) := by
  unfold heisenbergMul
  fun_prop

theorem measurable_dilation (r : ℝ) : Measurable (dilation r) := by
  unfold dilation
  fun_prop

theorem measurePreserving_heisenbergMul_left (x : ℝ × ℝ × ℝ) :
    MeasurePreserving (heisenbergMul x) volume volume := by
  have hin : MeasurePreserving (fun p : ℝ × ℝ => (x.2.1 + p.1, x.2.2 + p.2 + x.1 * p.1))
      volume volume := by
    rw [volume_eq_prod]
    refine (measurePreserving_add_left volume x.2.1).skew_product
      (g := fun a b => x.2.2 + b + x.1 * a) ?_ ?_
    · fun_prop
    · refine ae_of_all _ fun a => ?_
      have : (fun b : ℝ => x.2.2 + b + x.1 * a) = fun b => (x.2.2 + x.1 * a) + b := by
        funext b; ring
      rw [this]
      exact map_add_left_eq_self volume _
  have h := (measurePreserving_add_left volume x.1).prod hin
  rw [← volume_eq_prod] at h
  convert h using 1
  funext z
  simp only [heisenbergMul, Prod.map]

theorem map_dilation_volume {r : ℝ} (hr : 0 < r) :
    Measure.map (dilation r) volume = ENNReal.ofReal (r ^ 4)⁻¹ • volume := by
  have hd : dilation r = Prod.map (r * ·) (Prod.map (r * ·) (r ^ 2 * ·)) := by
    funext g; rfl
  have hr2 : r ^ 2 ≠ 0 := by positivity
  rw [hd, volume_eq_prod, volume_eq_prod, ← map_prod_map _ _ (by fun_prop) (by fun_prop),
    ← map_prod_map _ _ (by fun_prop) (by fun_prop), Real.map_volume_mul_left hr.ne',
    Real.map_volume_mul_left hr2]
  have key : ENNReal.ofReal |r⁻¹| * (ENNReal.ofReal |r⁻¹| * ENNReal.ofReal |(r ^ 2)⁻¹|) =
      ENNReal.ofReal (r ^ 4)⁻¹ := by
    rw [← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul (abs_nonneg _)]
    congr 1
    rw [abs_of_pos (inv_pos.mpr hr), abs_of_pos (inv_pos.mpr (by positivity))]
    field_simp
  simp only [prod_smul_left, prod_smul_right, smul_smul]
  rw [← key]
  congr 1
  ring

theorem lintegral_comp_dilation {r : ℝ} (hr : 0 < r) (F : ℝ × ℝ × ℝ → ENNReal)
    (hF : Measurable F) :
    ∫⁻ w, F (dilation r w) = ENNReal.ofReal (r ^ 4)⁻¹ * ∫⁻ z, F z := by
  rw [← lintegral_map hF (measurable_dilation r), map_dilation_volume hr, lintegral_smul_measure]
  rfl

theorem lintegral_comp_heisenbergMul_left (x : ℝ × ℝ × ℝ) (F : ℝ × ℝ × ℝ → ENNReal)
    (hF : Measurable F) : ∫⁻ w, F (heisenbergMul x w) = ∫⁻ z, F z :=
  (measurePreserving_heisenbergMul_left x).lintegral_comp hF

end

end B0207
