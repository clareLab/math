module

public import B0070.Robust.Inequality

@[expose] public section

namespace B0070

open MeasureTheory ProbabilityTheory Real Set
open scoped RealInnerProductSpace ENNReal symmDiff

variable {n : ℕ}

theorem halfSpace_neg_ae_eq_compl {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) (b : ℝ) :
    halfSpace (-u) (-b) =ᵐ[γ[n]] (halfSpace u b)ᶜ := by
  rw [ae_eq_set]
  have hnull := stdGaussian_inner_eq (E := EuclideanSpace ℝ (Fin n)) hu b
  constructor
  · refine measure_mono_null (fun x hx ↦ ?_) hnull
    simp only [halfSpace, mem_sdiff, mem_compl_iff, mem_ofPred_eq, not_not, inner_neg_left] at hx
    show ⟪u, x⟫ = b
    exact le_antisymm (by linarith [hx.1]) hx.2
  · refine measure_mono_null (fun x hx ↦ ?_) hnull
    simp only [halfSpace, mem_sdiff, mem_compl_iff, mem_ofPred_eq, inner_neg_left] at hx
    exfalso
    exact hx.2 (by linarith [not_le.1 hx.1])

theorem ornsteinUhlenbeck_indicator_halfSpace_neg {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1)
    (b : ℝ) {ρ : ℝ} (hρ : ρ ∈ Ioo (-1 : ℝ) 1) (x : EuclideanSpace ℝ (Fin n)) :
    ornsteinUhlenbeck ρ ((halfSpace (-u) (-b)).indicator 1) x =
      1 - ornsteinUhlenbeck ρ ((halfSpace u b).indicator 1) x := by
  rw [ornsteinUhlenbeck_congr_ae hρ (indicator_ae_eq_of_ae_eq_set (halfSpace_neg_ae_eq_compl hu b)),
    indicator_compl_eq_one_sub, ornsteinUhlenbeck_sub (linearGrowth_const 1)
      (linearGrowth_indicator (measurableSet_halfSpace u b)), ornsteinUhlenbeck_const]

theorem robust_noise_stability : Statements.RobustNoiseStability := by
  intro n
  dsimp only
  intro A u b ρ hA hA0 hA1 hu hdir hb hρ0 hρ1
  obtain ⟨t, ht, hAx⟩ := hdir
  rcases le_or_gt ((γ[n]).real A) (1 / 2) with hle | hgt
  · exact robust_borell_of_le_half hA hA0 hle hu ht hAx hb hρ0 hρ1
  have hH := measurableSet_halfSpace u b
  have hH' := measurableSet_halfSpace (-u) (-b)
  have hu' : ‖-u‖ = 1 := by rw [norm_neg, hu]
  have hAc : (γ[n]).real Aᶜ =
      1 - (γ[n]).real A := probReal_compl_eq_one_sub hA
  have hAx' : ∫ x in Aᶜ, x ∂γ[n] = t • (-u) := by
    have h := integral_add_compl (f := fun x : EuclideanSpace ℝ (Fin n) ↦ x) hA
      (IsGaussian.integrable_id (μ := γ[n]))
    rw [integral_id_stdGaussian, hAx] at h
    rw [smul_neg]
    exact eq_neg_of_add_eq_zero_right h
  have hb' : (γ[n]).real (halfSpace (-u) (-b)) =
      (γ[n]).real Aᶜ := by
    rw [stdGaussian_real_halfSpace hu', hAc, ← hb, stdGaussian_real_halfSpace hu, normalCdf_neg]
  have hρI : ρ ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, hρ1.le⟩
  have hρs : ρ ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, hρ1⟩
  have key := robust_borell_of_le_half hA.compl (by rw [hAc]; linarith) (by rw [hAc]; linarith)
    hu' ht hAx' hb' hρ0 hρ1
  have hΔ : noiseStability ρ (halfSpace (-u) (-b)) - noiseStability ρ Aᶜ =
      noiseStability ρ (halfSpace u b) - noiseStability ρ A := by
    rw [noiseStability_congr_ae (halfSpace_neg_ae_eq_compl hu b) hρs, noiseStability_compl hH hρI,
      noiseStability_compl hA hρI, hb]
    ring
  have hae := indicator_ae_eq_of_ae_eq_set (f := (1 : EuclideanSpace ℝ (Fin n) → ℝ))
    (halfSpace_neg_ae_eq_compl hu b)
  have lH := linearGrowth_indicator hH
  have lA := linearGrowth_indicator hA
  have hη : ∫ x, ((halfSpace (-u) (-b)).indicator 1 x - Aᶜ.indicator 1 x) *
      ornsteinUhlenbeck ρ ((halfSpace (-u) (-b)).indicator 1) x
      ∂γ[n] =
      ∫ x, ((halfSpace u b).indicator 1 x - A.indicator 1 x) *
        ornsteinUhlenbeck ρ ((halfSpace u b).indicator 1) x
        ∂γ[n] := by
    have hTH := linearGrowth_ornsteinUhlenbeck lH (abs_le.2 hρI)
    calc _ = ∫ x, (((halfSpace u b).indicator 1 x - A.indicator 1 x) *
          ornsteinUhlenbeck ρ ((halfSpace u b).indicator 1) x -
          ((halfSpace u b).indicator 1 x - A.indicator 1 x))
          ∂γ[n] := by
          refine integral_congr_ae ?_
          filter_upwards [hae] with x hx
          rw [ornsteinUhlenbeck_indicator_halfSpace_neg hu b hρs, hx]
          simp only [indicator_compl_eq_one_sub]
          ring
      _ = _ := by
          rw [integral_sub ((lH.sub lA).integrable_mul hTH) (lH.sub lA).integrable,
            integral_indicator_sub_halfSpace hA u hb, sub_zero]
  have hd : (γ[n]).real (Aᶜ ∆ halfSpace (-u) (-b)) =
      (γ[n]).real (A ∆ halfSpace u b) := by
    rw [← integral_indicator_one (hA.compl.symmDiff hH'),
      ← integral_indicator_one (hA.symmDiff hH)]
    simp_rw [← abs_indicator_sub_indicator]
    refine integral_congr_ae ?_
    filter_upwards [hae] with x hx
    rw [hx]
    simp only [indicator_compl_eq_one_sub]
    rw [show 1 - (halfSpace u b).indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x -
        (1 - A.indicator 1 x) = -((halfSpace u b).indicator 1 x - A.indicator 1 x) by ring,
      abs_neg]
  rw [hΔ, hη, hd, hAc, abs_neg, sub_sub_cancel, min_comm] at key
  exact key

end B0070
