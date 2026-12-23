-- Changed for B0072: ported to Lean v4.36.0 and Mathlib fc4f59e5.
module

public import SelbergOrthogonality.GapTwo.XMellin
public import SelbergOrthogonality.GapTwo.LogPhase

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Topology Complex

namespace Selberg.GapTwo

theorem norm_xker {X : ℝ} (hX : 0 < X) (u A : ℂ) :
    ‖(X : ℂ) ^ (-u - 1) * cexp (-A / X)‖ = X ^ (-u.re - 1) * Real.exp (-(A.re / X)) := by
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hX, Complex.norm_exp]
  congr 2
  simp [neg_div]

theorem xker_low_le {a₀ B : ℝ} (ha₀ : 0 < a₀) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u : ℂ, u.re ≤ B → ∀ A : ℂ, a₀ ≤ A.re → ∀ X ∈ Ioc (0:ℝ) 1,
      ‖(X : ℂ) ^ (-u - 1) * cexp (-A / X)‖ ≤ M * Real.exp (-(A.re / 2)) := by
  obtain ⟨M, hM0, hM⟩ := Std.poly_le_exp (c := a₀ / 2) (B := |B| + 1) (by linarith)
  refine ⟨M, hM0, fun u hu A hA X hX => ?_⟩
  have hX0 : 0 < X := hX.1
  have hy1 : 1 ≤ X⁻¹ := (one_le_inv₀ hX0).2 hX.2
  rw [norm_xker hX0]
  have h1 : X ^ (-u.re - 1) ≤ (1 + X⁻¹) ^ (|B| + 1) := by
    rw [show X ^ (-u.re - 1) = X⁻¹ ^ (u.re + 1) by
      rw [Real.inv_rpow hX0.le, ← Real.rpow_neg hX0.le]; ring_nf]
    exact (Real.rpow_le_rpow_of_exponent_le hy1 (by linarith [le_abs_self B])).trans
      (Real.rpow_le_rpow (by positivity) (by linarith) (by positivity))
  have h2 := hM X⁻¹ (by positivity)
  have hA0 : 0 < A.re := lt_of_lt_of_le ha₀ hA
  have h3 : Real.exp (-(A.re / X)) ≤ Real.exp (-(a₀ / 2 * X⁻¹)) * Real.exp (-(A.re / 2)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    rw [div_eq_mul_inv A.re X]
    linarith [mul_le_mul_of_nonneg_left hy1 hA0.le,
      mul_le_mul_of_nonneg_right hA (inv_nonneg.2 hX0.le)]
  calc X ^ (-u.re - 1) * Real.exp (-(A.re / X))
      ≤ (M * Real.exp (a₀ / 2 * X⁻¹)) * (Real.exp (-(a₀ / 2 * X⁻¹)) * Real.exp (-(A.re / 2))) := by
        gcongr
        exact h1.trans h2
    _ = M * (Real.exp (a₀ / 2 * X⁻¹) * Real.exp (-(a₀ / 2 * X⁻¹))) * Real.exp (-(A.re / 2)) := by
        ring
    _ = M * Real.exp (-(A.re / 2)) := by rw [← Real.exp_add]; simp

theorem xker_continuousOn (u A : ℂ) :
    ContinuousOn (fun X : ℝ => (X : ℂ) ^ (-u - 1) * cexp (-A / X)) (Ioi 0) := by
  intro X hX
  have hX0 : (0:ℝ) < X := hX
  have hne : (X : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hX0.ne'
  refine ContinuousAt.continuousWithinAt ?_
  refine ContinuousAt.mul ?_ ?_
  · exact Complex.continuous_ofReal.continuousAt.cpow continuousAt_const
      (Complex.ofReal_mem_slitPlane.2 hX0)
  · exact (continuousAt_const.div Complex.continuous_ofReal.continuousAt hne).cexp

theorem xker_int_Ioi {A u : ℂ} (hA : 0 ≤ A.re) (hu : 0 < u.re) :
    IntegrableOn (fun X : ℝ => (X : ℂ) ^ (-u - 1) * cexp (-A / X)) (Ioi 1) := by
  refine Integrable.mono' (integrableOn_Ioi_rpow_of_lt (by linarith : -u.re - 1 < -1) one_pos)
    (((xker_continuousOn u A).mono fun X (hX : X ∈ Ioi (1:ℝ)) =>
        mem_Ioi.mpr (lt_trans one_pos (mem_Ioi.mp hX))
      ).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with X hX
  have hX0 : (0:ℝ) < X := lt_trans one_pos hX
  rw [norm_xker hX0]
  have : Real.exp (-(A.re / X)) ≤ 1 := Real.exp_le_one_iff.2 (by
    have := div_nonneg hA hX0.le; linarith)
  calc X ^ (-u.re - 1) * Real.exp (-(A.re / X)) ≤ X ^ (-u.re - 1) * 1 := by gcongr
    _ = _ := mul_one _

theorem xker_int_Ioc {A u : ℂ} (hA : 0 < A.re) :
    IntegrableOn (fun X : ℝ => (X : ℂ) ^ (-u - 1) * cexp (-A / X)) (Ioc 0 1) := by
  obtain ⟨M, -, hM⟩ := xker_low_le (B := u.re) hA
  refine Integrable.mono' (integrableOn_const (C := M * Real.exp (-(A.re / 2)))
      measure_Ioc_lt_top.ne)
    (((xker_continuousOn u A).mono fun X (hX : X ∈ Ioc (0:ℝ) 1) => hX.1).aestronglyMeasurable
      measurableSet_Ioc) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with X hX
  exact hM u le_rfl A le_rfl X hX

def Elow (u A : ℂ) : ℂ := ∫ X in Ioc (0:ℝ) 1, (X : ℂ) ^ (-u - 1) * cexp (-A / X)

theorem xker_split {A u : ℂ} (hA : 0 < A.re) (hu : 0 < u.re) :
    ∫ X in Ioi (1:ℝ), (X : ℂ) ^ (-u - 1) * cexp (-A / X) = Complex.Gamma u * A ^ (-u) - Elow u A := by
  rw [← xmellin_gamma hA hu, ← Ioc_union_Ioi_eq_Ioi zero_le_one,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi (xker_int_Ioc hA)
      (xker_int_Ioi hA.le hu), Elow]
  ring

theorem At_re {κ Y t : ℝ} :
    ((Y : ℂ) * cexp (κ * ((1 - I) * t))).re = Y * (Real.exp (κ * t) * Real.cos (κ * t)) := by
  rw [Complex.re_ofReal_mul, Complex.exp_re]
  congr 2
  · simp
  · simp [Real.cos_neg]

theorem At_re_pos {κ Y t : ℝ} (hY : 0 < Y) (h : |κ * t| ≤ 1) :
    0 < ((Y : ℂ) * cexp (κ * ((1 - I) * t))).re := by
  rw [At_re]
  have hc : 0 < Real.cos (κ * t) := by
    apply Real.cos_pos_of_mem_Ioo
    have := Real.pi_gt_three
    constructor <;> linarith [abs_le.1 h]
  positivity

theorem At_cpow {κ Y t : ℝ} (hY : 0 < Y) (h : |κ * t| ≤ 1) (u : ℂ) :
    ((Y : ℂ) * cexp (κ * ((1 - I) * t))) ^ (-u) =
      cexp (-u * ((Real.log Y : ℂ) + κ * ((1 - I) * t))) := by
  rw [show (Y : ℂ) * cexp (κ * ((1 - I) * t)) = cexp ((Real.log Y : ℂ) + κ * ((1 - I) * t)) by
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hY]]
  apply cpow_cexp_of_im
  have him : ((Real.log Y : ℂ) + κ * ((1 - I) * t)).im = -(κ * t) := by simp
  rw [him, abs_neg]
  linarith [Real.pi_gt_three]

theorem F1_split (d κ : ℝ) (S : Finset ℝ) (b : ℝ → ℝ) (Y X Λ : ℝ) (w η : ℂ) :
    F1 d κ S b Y X Λ w η = cexp (-((Y : ℂ) * cexp (κ * η)) / X) *
      cexp (I * Λ * Psi d S b η + w * η) := by
  unfold F1
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem xm_F1 {d κ : ℝ} (S : Finset ℝ) (b : ℝ → ℝ) {Y Λ r : ℝ} (w : ℂ) {u : ℂ} (hY : 0 < Y)
    (hr : 0 ≤ r) (hκr : |κ| * r ≤ 1) (hu : 0 < u.re) :
    ∫ X in Ioi (1:ℝ), (X : ℂ) ^ (-u - 1) *
        ∫ t in (-r)..r, F1 d κ S b Y X Λ w ((1 - I) * t) * (1 - I) =
      ∫ t in (-r)..r, (Complex.Gamma u * cexp (-u * ((Real.log Y : ℂ) + κ * ((1 - I) * t))) -
        Elow u (Y * cexp (κ * ((1 - I) * t)))) *
          (cexp (I * Λ * Psi d S b ((1 - I) * t) + w * ((1 - I) * t)) * (1 - I)) ∧
    IntervalIntegrable (fun t : ℝ => (Complex.Gamma u *
        cexp (-u * ((Real.log Y : ℂ) + κ * ((1 - I) * t))) - Elow u (Y * cexp (κ * ((1 - I) * t)))) *
          (cexp (I * Λ * Psi d S b ((1 - I) * t) + w * ((1 - I) * t)) * (1 - I))) volume (-r) r ∧
    Integrable (fun X : ℝ => (X : ℂ) ^ (-u - 1) *
        ∫ t in (-r)..r, F1 d κ S b Y X Λ w ((1 - I) * t) * (1 - I)) (volume.restrict (Ioi (1:ℝ))) := by
  set G : ℝ → ℂ := fun t => cexp (I * Λ * Psi d S b ((1 - I) * t) + w * ((1 - I) * t)) * (1 - I)
    with hGdef
  set A : ℝ → ℂ := fun t => (Y : ℂ) * cexp (κ * ((1 - I) * t)) with hAdef
  have hP : Continuous (Psi d S b) := (Psi_differentiable d S b).continuous
  have hGc : Continuous G := by rw [hGdef]; fun_prop
  have hAc : Continuous A := by rw [hAdef]; fun_prop
  have hκt : ∀ t ∈ Ioc (-r) r, |κ * t| ≤ 1 := fun t ht => by
    rw [abs_mul]
    have : |t| ≤ r := abs_le.2 ⟨ht.1.le, ht.2⟩
    calc |κ| * |t| ≤ |κ| * r := by gcongr
      _ ≤ 1 := hκr
  have hApos : ∀ t ∈ Ioc (-r) r, 0 < (A t).re := fun t ht => At_re_pos hY (hκt t ht)
  set H : ℝ → ℝ → ℂ := fun X t => ((X : ℂ) ^ (-u - 1) * cexp (-A t / X)) * G t with hHdef
  have hF : ∀ X : ℝ, ∀ t : ℝ, F1 d κ S b Y X Λ w ((1 - I) * t) * (1 - I) = cexp (-A t / X) * G t := by
    intro X t
    rw [F1_split, hGdef, hAdef]
    ring
  have hm : Measurable (Function.uncurry H) := by
    have h1 : Measurable fun p : ℝ × ℝ => ((p.1 : ℂ)) ^ (-u - 1) :=
      (Complex.measurable_ofReal.comp measurable_fst).pow_const _
    have h2 : Measurable fun p : ℝ × ℝ => A p.2 := hAc.measurable.comp measurable_snd
    have h3 : Measurable fun p : ℝ × ℝ => (p.1 : ℂ) := Complex.measurable_ofReal.comp measurable_fst
    have h4 : Measurable fun p : ℝ × ℝ => G p.2 := hGc.measurable.comp measurable_snd
    exact (h1.mul (h2.neg.div h3).cexp).mul h4
  have hint : Integrable (Function.uncurry H)
      ((volume.restrict (Ioi (1:ℝ))).prod (volume.restrict (Ioc (-r) r))) := by
    have hb1 : Integrable (fun X : ℝ => X ^ (-u.re - 1)) (volume.restrict (Ioi (1:ℝ))) :=
      integrableOn_Ioi_rpow_of_lt (by linarith : -u.re - 1 < -1) one_pos
    have hb2 : Integrable (fun t : ℝ => ‖G t‖) (volume.restrict (Ioc (-r) r)) :=
      (hGc.norm.integrableOn_Icc (a := -r) (b := r)).mono_set Ioc_subset_Icc_self
    refine Integrable.mono' (hb1.mul_prod hb2) hm.aestronglyMeasurable ?_
    have hae : ∀ᵐ p ∂((volume.restrict (Ioi (1:ℝ))).prod (volume.restrict (Ioc (-r) r))),
        p ∈ Ioi (1:ℝ) ×ˢ Ioc (-r) r := by
      rw [Measure.prod_restrict]
      exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioc)
    filter_upwards [hae] with p hp
    obtain ⟨hp1, hp2⟩ := hp
    have hX0 : (0:ℝ) < p.1 := lt_trans one_pos hp1
    change ‖((p.1 : ℂ) ^ (-u - 1) * cexp (-A p.2 / p.1)) * G p.2‖ ≤ p.1 ^ (-u.re - 1) * ‖G p.2‖
    rw [norm_mul, norm_xker hX0]
    have : Real.exp (-((A p.2).re / p.1)) ≤ 1 := Real.exp_le_one_iff.2 (by
      have := div_nonneg (hApos p.2 hp2).le hX0.le; linarith)
    have h0 : 0 ≤ p.1 ^ (-u.re - 1) := by positivity
    calc p.1 ^ (-u.re - 1) * Real.exp (-((A p.2).re / p.1)) * ‖G p.2‖
        ≤ p.1 ^ (-u.re - 1) * 1 * ‖G p.2‖ := by gcongr
      _ = _ := by rw [mul_one]
  have hr' : -r ≤ r := by linarith
  have hpt : ∀ t ∈ Ioc (-r) r, ∫ X in Ioi (1:ℝ), H X t =
      (Complex.Gamma u * cexp (-u * ((Real.log Y : ℂ) + κ * ((1 - I) * t))) -
        Elow u (Y * cexp (κ * ((1 - I) * t)))) * G t := by
    intro t ht
    simp only [hHdef]
    rw [integral_mul_const, xker_split (hApos t ht) hu, hAdef]
    simp only
    rw [At_cpow hY (hκt t ht)]
  have hXeq : ∀ X : ℝ, (X : ℂ) ^ (-u - 1) *
      ∫ t in (-r)..r, F1 d κ S b Y X Λ w ((1 - I) * t) * (1 - I) = ∫ t in Ioc (-r) r, H X t := by
    intro X
    rw [intervalIntegral.integral_of_le hr', ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [hHdef]
    rw [hF X t]
    ring
  refine ⟨?_, ?_, ?_⟩
  · calc ∫ X in Ioi (1:ℝ), (X : ℂ) ^ (-u - 1) *
          ∫ t in (-r)..r, F1 d κ S b Y X Λ w ((1 - I) * t) * (1 - I)
        = ∫ X in Ioi (1:ℝ), ∫ t in Ioc (-r) r, H X t :=
          setIntegral_congr_fun measurableSet_Ioi fun X _ => hXeq X
      _ = ∫ t in Ioc (-r) r, ∫ X in Ioi (1:ℝ), H X t := integral_integral_swap hint
      _ = ∫ t in Ioc (-r) r, (Complex.Gamma u * cexp (-u * ((Real.log Y : ℂ) + κ * ((1 - I) * t))) -
            Elow u (Y * cexp (κ * ((1 - I) * t)))) * G t := setIntegral_congr_fun measurableSet_Ioc hpt
      _ = _ := by rw [intervalIntegral.integral_of_le hr']
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr']
    refine (hint.integral_prod_right).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact hpt t ht
  · refine (hint.integral_prod_left).congr (Eventually.of_forall fun X => ?_)
    exact (hXeq X).symm

end Selberg.GapTwo
