module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Topology.Order.LeftRightNhds

@[expose] public section

namespace B0142

open Real Set Filter Topology

theorem nonpos_of_hasDerivAt_of_le_left {f : ℝ → ℝ} {f' t₀ δ : ℝ} (hf : HasDerivAt f f' t₀)
    (hδ : 0 < δ) (h : ∀ t ∈ Ioo (t₀ - δ) t₀, f t₀ ≤ f t) : f' ≤ 0 := by
  refine le_of_tendsto hf.tendsto_slope_zero_left ?_
  filter_upwards [Ioo_mem_nhdsLT (by linarith : -δ < 0)] with s hs
  have h1 := h (t₀ + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
  rw [smul_eq_mul]
  exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.2 hs.2.le) (by linarith)

theorem nonneg_of_isLocalMin_of_hasDerivAt {g g₁ : ℝ → ℝ} {g₂ x₀ : ℝ}
    (hg : ∀ᶠ x in 𝓝 x₀, HasDerivAt g (g₁ x) x) (hg₁ : HasDerivAt g₁ g₂ x₀)
    (hmin : IsLocalMin g x₀) : 0 ≤ g₂ := by
  have h0 : g₁ x₀ = 0 := hmin.hasDerivAt_eq_zero hg.self_of_nhds
  by_contra hneg
  push Not at hneg
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), s⁻¹ • (g₁ (x₀ + s) - g₁ x₀) < 0 :=
    hg₁.tendsto_slope_zero_right.eventually (gt_mem_nhds hneg)
  have hc : Tendsto (fun s : ℝ ↦ x₀ + s) (𝓝 0) (𝓝 x₀) := by
    have := (continuous_const.add continuous_id).tendsto (0 : ℝ) (f := fun s : ℝ ↦ x₀ + s)
    simpa using this
  have hg' : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt g (g₁ (x₀ + s)) (x₀ + s) ∧ g x₀ ≤ g (x₀ + s) :=
    hc.eventually (hg.and hmin)
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (hev.and (hg'.filter_mono nhdsWithin_le_nhds))
  have hu0 : 0 < u := hu
  have hs0 : u / 2 ∈ Ioo 0 u := ⟨by linarith, by linarith⟩
  have hderiv : ∀ x ∈ Icc x₀ (x₀ + u / 2), HasDerivAt g (g₁ x) x := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with h | h
    · rw [← h]
      exact hg.self_of_nhds
    · have hmem : x - x₀ ∈ Ioo 0 u := ⟨by linarith, by linarith [hx.2]⟩
      have := (hsub hmem).2.1
      simpa using this
  obtain ⟨c, hc', hceq⟩ := exists_hasDerivAt_eq_slope g g₁ (by linarith : x₀ < x₀ + u / 2)
    (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ hderiv x (Ioo_subset_Icc_self hx))
  have hend := (hsub hs0).2.2
  have hcm : c - x₀ ∈ Ioo 0 u := ⟨by linarith [hc'.1], by linarith [hc'.2]⟩
  have hneg' := (hsub hcm).1
  simp only [add_sub_cancel, h0, sub_zero, smul_eq_mul] at hneg'
  have hpos : 0 < c - x₀ := hcm.1
  have hg1 : g₁ c < 0 := by
    by_contra hge
    push Not at hge
    have := mul_nonneg (inv_nonneg.2 hpos.le) hge
    linarith
  have hslope : 0 ≤ (g (x₀ + u / 2) - g x₀) / (x₀ + u / 2 - x₀) :=
    div_nonneg (by linarith) (by linarith)
  linarith

end B0142
