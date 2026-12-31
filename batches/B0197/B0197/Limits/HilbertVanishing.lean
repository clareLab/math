module

public import B0197.Limits.HilbertRepresentation
public import Mathlib.MeasureTheory.Covering.DensityTheorem
public import B0197.Product.PartialSumBound

@[expose] public section

namespace B0197

open Statements MeasureTheory Filter Topology Set TopologicalSpace Metric
open scoped ZeroAtInfty

noncomputable section

variable {l : ℕ} [Fact (0 < l)] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

theorem norm_setIntegral_smul_le_average {R : ℝ} {k : Heis l → E} (hks : StronglyMeasurable k)
    {M : ℝ} (hkM : ∀ g, ‖k g‖ ≤ M) {g₀ : Heis l} {r K : ℝ} (hr : 0 < r)
    (hsub : closedBall g₀ r ⊆ closedBall 1 R) {φ : C₀(Heis l, ℝ)} (hφ0 : ∫ g, φ g = 0)
    (hφ : ∀ g, |φ g| ≤ K / r ^ (2 * l + 2) * (closedBall g₀ r).indicator 1 g) :
    ‖∫ g in closedBall 1 R, φ g • k g‖ ≤
      K * volume.real (closedBall (1 : Heis l) 1) * ⨍ g in closedBall g₀ r, ‖k g - k g₀‖ := by
  set B := closedBall (1 : Heis l) R
  set S := closedBall g₀ r
  have hB := volume_closedBall_ne_top (1 : Heis l) R
  have := isFiniteMeasure_restrict.2 hB
  have hS := volume_closedBall_ne_top g₀ r
  have hφS : ∀ g ∉ S, φ g = 0 := fun g hg => by
    have h := hφ g
    rw [indicator_of_notMem hg, mul_zero] at h
    exact abs_nonpos_iff.1 h
  have hφB : ∫ g in B, φ g = 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun g hg => hφS g fun h => hg (hsub h)]
    exact hφ0
  have hφi : Integrable (fun g => φ g) (volume.restrict B) :=
    memLp_one_iff_integrable.1 (MemLp.of_bound φ.continuous.aestronglyMeasurable ‖φ‖
      (Eventually.of_forall fun g => norm_apply_le_zeroAtInfty φ g))
  have hint1 : Integrable (fun g => φ g • k g) (volume.restrict B) :=
    memLp_one_iff_integrable.1 (MemLp.of_bound
      (φ.continuous.stronglyMeasurable.smul hks).aestronglyMeasurable (‖φ‖ * M)
      (Eventually.of_forall fun g => by
        rw [norm_smul]
        exact mul_le_mul (norm_apply_le_zeroAtInfty φ g) (hkM g) (norm_nonneg _)
          (norm_nonneg _)))
  have hint2 : Integrable (fun g => φ g • k g₀) (volume.restrict B) := hφi.smul_const _
  have e1 : ∫ g in B, φ g • k g = ∫ g in B, φ g • (k g - k g₀) := by
    simp_rw [smul_sub]
    rw [integral_sub hint1 hint2, integral_smul_const, hφB, zero_smul, sub_zero]
  have hdm : StronglyMeasurable fun g => ‖k g - k g₀‖ := (hks.sub stronglyMeasurable_const).norm
  have hbd : ∀ g, ‖φ g • (k g - k g₀)‖ ≤
      K / r ^ (2 * l + 2) * S.indicator (fun g => ‖k g - k g₀‖) g := fun g => by
    rw [norm_smul, Real.norm_eq_abs]
    by_cases hg : g ∈ S
    · have h := hφ g
      rw [indicator_of_mem hg, Pi.one_apply, mul_one] at h
      rw [indicator_of_mem hg]
      exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
    · rw [hφS g hg, abs_zero, zero_mul, indicator_of_notMem hg, mul_zero]
  have hint3 : Integrable (fun g => K / r ^ (2 * l + 2) * S.indicator
      (fun g => ‖k g - k g₀‖) g) (volume.restrict B) :=
    (memLp_one_iff_integrable.1 (MemLp.of_bound
      (hdm.indicator measurableSet_closedBall).aestronglyMeasurable (2 * M)
      (Eventually.of_forall fun g => by
        rw [Real.norm_eq_abs, abs_of_nonneg (indicator_nonneg (fun _ _ => norm_nonneg _) g)]
        refine (indicator_le_self' (fun _ _ => norm_nonneg _) g).trans ?_
        refine (norm_sub_le _ _).trans ?_
        linarith [hkM g, hkM g₀]))).const_mul _
  rw [e1]
  refine (norm_integral_le_of_norm_le hint3 (Eventually.of_forall hbd)).trans (le_of_eq ?_)
  rw [integral_const_mul, setIntegral_indicator measurableSet_closedBall,
    inter_eq_self_of_subset_right hsub, setAverage_eq, smul_eq_mul]
  have hvol : volume.real S = r ^ (2 * l + 2) * volume.real (closedBall (1 : Heis l) 1) := by
    simp only [measureReal_def, S]
    rw [volume_closedBall_eq hr, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  have hV : 0 < volume.real (closedBall (1 : Heis l) 1) := volume_closedBall_one_pos
  rw [hvol]
  field_simp

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
theorem eventually_average_lt {k : Heis l → E} (hks : StronglyMeasurable k) {M : ℝ}
    (hkM : ∀ g, ‖k g‖ ≤ M) : ∀ᵐ g₀ ∂volume, ∀ ε > 0, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ⨍ g in closedBall g₀ r, ‖k g - k g₀‖ < ε := by
  have hloc : LocallyIntegrable k volume := fun x => ⟨closedBall x 1,
    closedBall_mem_nhds x one_pos, by
      have := isFiniteMeasure_restrict.2 (volume_closedBall_ne_top x 1)
      exact memLp_one_iff_integrable.1 (MemLp.of_bound hks.aestronglyMeasurable M
        (Eventually.of_forall hkM))⟩
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub (μ := volume) hloc 1]
    with g₀ hg₀
  intro ε hε
  have h := hg₀ (fun _ => g₀) id tendsto_id (eventually_mem_nhdsWithin.mono fun r (hr : 0 < r) => by
    rw [one_mul]
    exact mem_closedBall_self hr.le)
  exact h (Iio_mem_nhds hε)

theorem exists_subseq_weightedIntegral_small (h : ℕ → Heis l → E)
    (hh : ∀ n, StronglyMeasurable (h n)) {M : ℝ} (hM : ∀ n g, ‖h n g‖ ≤ M) (R : ℝ) :
    ∃ ν : ℕ → ℕ, StrictMono ν ∧ ∀ᵐ g₀ ∂volume, g₀ ∈ ball (1 : Heis l) R → ∀ K ε : ℝ, 0 < ε →
      ∃ δ > 0, ∀ r : ℝ, 0 < r → r < δ → ∀ φ : C₀(Heis l, ℝ), ∫ g, φ g = 0 →
        (∀ g, |φ g| ≤ K / r ^ (2 * l + 2) * (closedBall g₀ r).indicator 1 g) →
          ∀ᶠ n in atTop, ‖weightedIntegral (closedBall 1 R) (h (ν n)) φ‖ < ε := by
  obtain ⟨ν, Γf, hν, hsymm, hnonneg, hbound, hlim⟩ :=
    exists_gram_limit (volume_closedBall_ne_top (1 : Heis l) R) h hh hM
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 1)
  set M' := max M 1
  have hM' : 0 < M' := lt_of_lt_of_le one_pos (le_max_right _ _)
  set Γ : GramData l := ⟨Γf, hsymm, hnonneg⟩
  have hΓ : ∀ φ ψ : C₀(Heis l, ℝ), |Γ.form (tensorProduct φ ψ)| ≤
      M' ^ 2 * ((∫ g in closedBall 1 R, |φ g|) * ∫ g in closedBall 1 R, |ψ g|) := fun φ ψ =>
    (hbound φ ψ).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hM0 (le_max_left _ _) 2)
      (mul_nonneg (integral_nonneg fun _ => abs_nonneg _) (integral_nonneg fun _ => abs_nonneg _)))
  obtain ⟨k, hks, hkM, hrep⟩ := exists_layer_representation Γ hM' hΓ
  refine ⟨ν, hν, ?_⟩
  filter_upwards [eventually_average_lt hks hkM] with g₀ hg₀ hgB K ε hε
  have hd : dist g₀ 1 < R := mem_ball.1 hgB
  set V := volume.real (closedBall (1 : Heis l) 1)
  have hV : 0 ≤ V := measureReal_nonneg
  set K' := max K 0
  have hK' : 0 ≤ K' := le_max_right _ _
  set η := ε / (2 * (K' * V + 1))
  have hη : 0 < η := by positivity
  obtain ⟨u, hu, hus⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hg₀ η hη)
  refine ⟨min u (R - dist g₀ 1), lt_min hu (by linarith), fun r hr hrδ φ hφ0 hφ => ?_⟩
  have hsub : closedBall g₀ r ⊆ closedBall 1 R :=
    closedBall_subset_closedBall' (by linarith [min_le_right u (R - dist g₀ 1)])
  have havg : ⨍ g in closedBall g₀ r, ‖k g - k g₀‖ < η :=
    hus ⟨hr, lt_of_lt_of_le hrδ (min_le_left _ _)⟩
  have havg0 : 0 ≤ ⨍ g in closedBall g₀ r, ‖k g - k g₀‖ := by
    rw [setAverage_eq, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 measureReal_nonneg) (integral_nonneg fun _ => norm_nonneg _)
  have hnorm : ‖gramEmbedding Γ φ‖ < ε := by
    rw [hrep]
    refine (norm_setIntegral_smul_le_average hks hkM hr hsub hφ0 hφ).trans_lt ?_
    calc K * V * ⨍ g in closedBall g₀ r, ‖k g - k g₀‖ ≤
          K' * V * ⨍ g in closedBall g₀ r, ‖k g - k g₀‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hV) havg0
      _ ≤ K' * V * η := mul_le_mul_of_nonneg_left havg.le (mul_nonneg hK' hV)
      _ < ε := by
          have h1 : K' * V * η = ε * (K' * V / (2 * (K' * V + 1))) := by
            simp only [η]
            ring
          have h2 : K' * V / (2 * (K' * V + 1)) < 1 := by
            rw [div_lt_one (by positivity)]
            nlinarith [mul_nonneg hK' hV]
          rw [h1]
          nlinarith
  have hlt : Γf (tensorProduct φ φ) < ε ^ 2 := by
    have h1 := norm_gramEmbedding_sq Γ φ
    have h2 : ‖gramEmbedding Γ φ‖ ^ 2 < ε ^ 2 :=
      pow_lt_pow_left₀ hnorm (norm_nonneg _) two_ne_zero
    rw [h1] at h2
    exact h2
  filter_upwards [(hlim φ).eventually (gt_mem_nhds hlt)] with n hn
  exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le two_ne_zero).1 hn

end

end B0197
