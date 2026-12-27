module

public import B0142.Detection.Distribution
public import Mathlib.Analysis.Calculus.Deriv.Slope

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory Real Set Filter Topology

theorem hasDerivAt_cdfDifference_shift (a k x : ℝ) :
    HasDerivAt (fun k ↦ cdfDifference a k x) (normalPDF x * mixtureDensity a k x) k := by
  have h1 := (hasDerivAt_normalCDF (x - (k + a))).comp k
    (((hasDerivAt_id' k).add_const a).const_sub x)
  have h2 := (hasDerivAt_normalCDF (x - (k - a))).comp k
    (((hasDerivAt_id' k).sub_const a).const_sub x)
  have h3 := (hasDerivAt_const k (normalCDF x)).sub ((h1.add h2).const_mul 2⁻¹)
  have e : (fun k ↦ cdfDifference a k x) = fun k ↦ normalCDF x - 2⁻¹ *
      ((normalCDF ∘ fun k ↦ x - (k + a)) k + (normalCDF ∘ fun k ↦ x - (k - a)) k) := by
    funext k
    rfl
  rw [e]
  convert h3 using 1
  rw [normalPDF_mul_mixtureDensity]
  ring

theorem normalPDF_lt_normalPDF {x y : ℝ} (h : y ^ 2 < x ^ 2) : normalPDF x < normalPDF y := by
  unfold normalPDF
  exact mul_lt_mul_of_pos_left (exp_lt_exp.2 (by linarith))
    (inv_pos.2 (sqrt_pos.2 (by positivity)))

theorem exists_slope_pos {G : ℝ → ℝ} {g h : ℝ} (hG : HasDerivAt G g h) (hg : 0 < g) :
    ∃ δ > 0, ∀ k, |k - h| < δ → k ≠ h → 0 < (G k - G h) / (k - h) := by
  have hev : ∀ᶠ k in 𝓝[≠] h, 0 < slope G h k :=
    (hasDerivAt_iff_tendsto_slope.1 hG).eventually (lt_mem_nhds hg)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hk⟩ := hev
  refine ⟨δ, hδ, fun k hk1 hk2 ↦ ?_⟩
  have := hk (by rwa [Real.dist_eq]) (mem_compl_singleton_iff.2 hk2)
  rwa [slope_def_field] at this

theorem hasDerivAt_cdfDifference_roots {a h r s : ℝ} (hr : mixtureDensity a h r = 1)
    (hs : mixtureDensity a h s = 1) :
    HasDerivAt (fun k ↦ cdfDifference a k s - cdfDifference a k r)
      (normalPDF s - normalPDF r) h := by
  have := (hasDerivAt_cdfDifference_shift a h s).sub (hasDerivAt_cdfDifference_shift a h r)
  rwa [hr, hs, mul_one, mul_one] at this

theorem exists_right_lt_mixtureDistance {a h r s : ℝ} (hr0 : r < 0) (hs0 : 0 < s)
    (hr : mixtureDensity a h r = 1) (hs : mixtureDensity a h s = 1)
    (hD : mixtureDistance a h = cdfDifference a h s - cdfDifference a h r) (hsum : s + r < 0) :
    ∃ δ > 0, ∀ k ∈ Ioo h (h + δ), mixtureDistance a h < mixtureDistance a k := by
  have hg0 : 0 < normalPDF s - normalPDF r :=
    sub_pos.2 (normalPDF_lt_normalPDF (by nlinarith))
  obtain ⟨δ, hδ, hk⟩ := exists_slope_pos (hasDerivAt_cdfDifference_roots hr hs) hg0
  refine ⟨δ, hδ, fun k hk' ↦ ?_⟩
  have h1 := hk k (by rw [abs_of_pos (by linarith [hk'.1])]; linarith [hk'.2]) (ne_of_gt hk'.1)
  have h2 := sub_le_mixtureDistance a k (by linarith : r ≤ s)
  rcases div_pos_iff.1 h1 with ⟨h3, -⟩ | ⟨-, h3⟩
  · linarith
  · linarith [hk'.1]

theorem exists_left_lt_mixtureDistance {a h r s : ℝ} (hr0 : r < 0) (hs0 : 0 < s)
    (hr : mixtureDensity a h r = 1) (hs : mixtureDensity a h s = 1)
    (hD : mixtureDistance a h = cdfDifference a h s - cdfDifference a h r) (hsum : 0 < s + r) :
    ∃ δ > 0, ∀ k ∈ Ioo (h - δ) h, mixtureDistance a h < mixtureDistance a k := by
  have hg0 : 0 < normalPDF r - normalPDF s :=
    sub_pos.2 (normalPDF_lt_normalPDF (by nlinarith))
  have hn := (hasDerivAt_cdfDifference_roots hr hs).neg
  rw [neg_sub] at hn
  obtain ⟨δ, hδ, hk⟩ := exists_slope_pos hn hg0
  refine ⟨δ, hδ, fun k hk' ↦ ?_⟩
  have h1 := hk k (by rw [abs_of_neg (by linarith [hk'.2])]; linarith [hk'.1]) (ne_of_lt hk'.2)
  have h2 := sub_le_mixtureDistance a k (by linarith : r ≤ s)
  rcases div_pos_iff.1 h1 with ⟨-, h3⟩ | ⟨h3, -⟩
  · linarith [hk'.2]
  · simp only [Pi.neg_apply] at h3
    linarith

end B0142
