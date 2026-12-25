module

public import SelbergOrthogonality.Interpolation.UOp

@[expose] public section

noncomputable section

open Finset Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace Selberg.Interpolation

theorem wt_meas (a b : ℝ) : Measurable (wt a b) :=
  (measurable_id.pow_const _).add (measurable_id.pow_const _)

theorem lint_tsum_le {a b : ℝ} {κ : Type*} [Countable κ] {v : κ → ℝ → ℂ} {G : ℝ → ℂ} {c : κ → ℝ}
    (hvm : ∀ i, AEStronglyMeasurable (v i) (volume.restrict (Ioi 0)))
    (hc0 : ∀ i, 0 ≤ c i) (hc : Summable c)
    (hb : ∀ i, ∫⁻ x in Ioi 0, ENNReal.ofReal (‖v i x‖ * wt a b x) ≤ ENNReal.ofReal (c i))
    (hpt : ∀ᵐ x ∂(volume.restrict (Ioi 0)), Summable (fun i => ‖v i x‖) ∧ ‖G x‖ ≤ ∑' i, ‖v i x‖) :
    ∫⁻ x in Ioi 0, ENNReal.ofReal (‖G x‖ * wt a b x) ≤ ENNReal.ofReal (∑' i, c i) := by
  calc ∫⁻ x in Ioi 0, ENNReal.ofReal (‖G x‖ * wt a b x)
      ≤ ∫⁻ x in Ioi 0, ∑' i, ENNReal.ofReal (‖v i x‖ * wt a b x) := by
        refine lintegral_mono_ae ?_
        filter_upwards [hpt, ae_restrict_mem measurableSet_Ioi] with x hx hx0
        have hw : 0 ≤ wt a b x := (wt_pos hx0).le
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => mul_nonneg (norm_nonneg _) hw)
          (hx.1.mul_right _), tsum_mul_right]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hx.2 hw)
    _ = ∑' i, ∫⁻ x in Ioi 0, ENNReal.ofReal (‖v i x‖ * wt a b x) :=
        lintegral_tsum fun i =>
          ((hvm i).norm.mul (wt_meas a b).aestronglyMeasurable).aemeasurable.ennreal_ofReal
    _ ≤ ∑' i, ENNReal.ofReal (c i) := ENNReal.tsum_le_tsum hb
    _ = ENNReal.ofReal (∑' i, c i) := (ENNReal.ofReal_tsum_of_nonneg hc0 hc).symm

theorem sp_norm_le {a b B : ℝ} (f : Sp a b) {u : ℝ → ℂ}
    (hfu : (f : ℝ → ℂ) =ᵐ[volume.restrict (Ioi 0)] u)
    (hB : ∫⁻ x in Ioi 0, ENNReal.ofReal (‖u x‖ * wt a b x) ≤ ENNReal.ofReal B) (hB0 : 0 ≤ B) :
    ‖f‖ ≤ B := by
  have hum : AEStronglyMeasurable u (volume.restrict (Ioi 0)) := (sp_aesm f).congr hfu
  have he : f = (memLp_of_bound hum hB).toLp u := by
    apply Lp.ext
    rw [EventuallyEq, spM_ae]
    filter_upwards [hfu, ae_sp (memLp_of_bound hum hB).coeFn_toLp] with x h1 h2
    rw [h1, h2]
  rw [he]
  exact norm_toLp_le hum hB hB0

theorem coeFn_fsum {a b : ℝ} {ι : Type*} (s : Finset ι) (f : ι → Sp a b) :
    (⇑(∑ i ∈ s, f i) : ℝ → ℂ) =ᵐ[volume.restrict (Ioi 0)] ∑ i ∈ s, ⇑(f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty, sum_empty]
    exact ae_sp (Lp.coeFn_zero _ _ _)
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    filter_upwards [ae_sp (Lp.coeFn_add (f i) (∑ j ∈ s, f j)), ih] with x h1 h2
    rw [h1, Pi.add_apply, h2, Pi.add_apply]

theorem hasSum_sp {a b : ℝ} {ι : Type*} [Countable ι] {u : ι → ℝ → ℂ} {F : ℝ → ℂ} {c : ι → ℝ}
    (hum : ∀ i, AEStronglyMeasurable (u i) (volume.restrict (Ioi 0)))
    (hc0 : ∀ i, 0 ≤ c i) (hc : Summable c)
    (hb : ∀ i, ∫⁻ x in Ioi 0, ENNReal.ofReal (‖u i x‖ * wt a b x) ≤ ENNReal.ofReal (c i))
    (hpt : ∀ᵐ x ∂(volume.restrict (Ioi 0)), Summable (fun i => ‖u i x‖) ∧ F x = ∑' i, u i x)
    (Y : ι → Sp a b) (hY : ∀ i, (⇑(Y i) : ℝ → ℂ) =ᵐ[volume.restrict (Ioi 0)] u i) :
    ∃ Z : Sp a b, HasSum Y Z ∧ (⇑Z : ℝ → ℂ) =ᵐ[volume.restrict (Ioi 0)] F := by
  have hFm : AEStronglyMeasurable F (volume.restrict (Ioi 0)) := by
    refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset ι))
      (f := fun s x => ∑ i ∈ s, u i x) (fun s => s.aestronglyMeasurable_fun_sum fun i _ => hum i) ?_
    filter_upwards [hpt] with x hx
    rw [hx.2]
    exact hx.1.of_norm.hasSum
  have hB := lint_tsum_le (G := F) hum hc0 hc hb (by
    filter_upwards [hpt] with x hx
    refine ⟨hx.1, ?_⟩
    rw [hx.2]
    exact norm_tsum_le_tsum_norm hx.1)
  have hF := memLp_of_bound hFm hB
  refine ⟨hF.toLp F, ?_, ae_sp hF.coeFn_toLp⟩
  unfold HasSum
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun s => norm_nonneg _) (fun s => ?_) (tendsto_tsum_compl_atTop_zero c)
  refine sp_norm_le _ (u := fun x => ∑ i ∈ s, u i x - F x) ?_ ?_ (tsum_nonneg fun j => hc0 j)
  · filter_upwards [ae_sp (Lp.coeFn_sub (∑ i ∈ s, Y i) (hF.toLp F)), coeFn_fsum s Y,
      ae_sp hF.coeFn_toLp, ae_all_iff.mpr hY] with x h1 h2 h3 h4
    rw [h1, Pi.sub_apply, h2, h3, Finset.sum_apply]
    simp only [h4]
  · refine lint_tsum_le (κ := {x // x ∉ s}) (fun j => hum j) (fun j => hc0 j)
      (hc.subtype _) (fun j => hb j) ?_
    filter_upwards [hpt] with x hx
    have hs := hx.1.of_norm
    refine ⟨hx.1.subtype _, ?_⟩
    rw [hx.2, ← hs.sum_add_tsum_subtype_compl s, sub_add_cancel_left, norm_neg]
    exact norm_tsum_le_tsum_norm (hx.1.subtype _)

end Selberg.Interpolation
