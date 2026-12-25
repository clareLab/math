module

public import SelbergOrthogonality.Interpolation.JRegA
public import SelbergOrthogonality.Interpolation.JRegB

@[expose] public section

noncomputable section

open Finset Real Set MeasureTheory
open scoped Classical ENNReal

namespace Selberg.Interpolation

def CJ (Cb η : ℝ) : ℝ := 1728 * gramK * Cb + 8 * gramK * Cb / η

theorem CJ_nonneg {Cb η : ℝ} (hCb : 0 ≤ Cb) (hη : 0 < η) : 0 ≤ CJ Cb η := by
  unfold CJ gramK
  positivity

theorem integrableOn_of_lint {f : ℝ → ℝ} {B : ℝ} (hf : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (h0 : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ f x) (hB0 : 0 ≤ B)
    (hB : ∫⁻ x in Ioi 0, ENNReal.ofReal (f x) ≤ ENNReal.ofReal B) :
    IntegrableOn f (Ioi 0) ∧ ∫ x in Ioi 0, f x ≤ B := by
  have hae : 0 ≤ᵐ[volume.restrict (Ioi 0)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact h0 x hx
  refine ⟨⟨hf, (hasFiniteIntegral_iff_ofReal hae).mpr (hB.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hae hf]
  exact ENNReal.toReal_le_of_le_ofReal hB0 hB

namespace Data

variable (D : Data)

theorem Jp_total (hL : 1 ≤ D.L) (I : Idx) (z : Fin 2 → ℂ) {Cb ε η σ : ℝ}
    (hb : ShortB D.b Cb ε) (hbg : ∀ m : ℕ, 1 ≤ m → ‖D.b m‖ ≤ Cb * (m : ℝ) ^ η) (hCb : 0 ≤ Cb)
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 1000) (hη0 : 0 < η) (hη1 : η ≤ 1) (hησ : η ≤ σ / 16)
    (hσ : σ ≤ 1 / 10) (hX : 1 < D.X I) (hH : 0 < D.H I) (hHX : D.H I ≤ D.X I)
    (hXH : D.X I ^ (3 / 10 : ℝ) / 2 ≤ D.H I) (hYH : D.X I ^ (1 / 4 : ℝ) ≤ D.H I)
    (hinv : ∀ r r', |(gram 2 (D.X I) (D.H I))⁻¹ r r'| ≤ gramK) :
    ∫⁻ x in Ioi 0, ENNReal.ofReal (‖D.Jp I z x‖ * x ^ (-σ)) ≤
      ENNReal.ofReal (CJ Cb η * D.X I ^ (-(3 * σ / 16)) * Real.log (D.X I) * ‖z‖) := by
  have hσ0 : 0 ≤ σ := by linarith
  set Y := D.X I ^ (1 / 4 : ℝ)
  have hsub : Ioi (0 : ℝ) ⊆ Ioo 0 (D.L : ℝ) ∪ (Ico (D.L : ℝ) Y ∪ Ici Y) := by
    intro x hx
    by_cases h1 : x < D.L
    · exact Or.inl ⟨hx, h1⟩
    · by_cases h2 : x < Y
      · exact Or.inr (Or.inl ⟨not_lt.mp h1, h2⟩)
      · exact Or.inr (Or.inr (not_lt.mp h2))
  have h0 : ∫⁻ x in Ioo 0 (D.L : ℝ), ENNReal.ofReal (‖D.Jp I z x‖ * x ^ (-σ)) = 0 := by
    refine le_antisymm ((setLIntegral_mono' measurableSet_Ioo fun x hx => ?_).trans
      (le_of_eq lintegral_zero)) zero_le
    rw [D.Jp_low I z hx.2, norm_zero, zero_mul, ENNReal.ofReal_zero]
  have hA := D.Jp_regionA hL I z hb hCb hε0 hε hσ0 hσ hX hH hHX hXH hYH hinv
  have hB := D.Jp_regionB hL I z hbg hCb hη0 hη1 hησ hX hH hHX hinv
  have hlog0 : 0 ≤ Real.log (D.X I) := Real.log_nonneg hX.le
  have hK : 0 ≤ gramK := by unfold gramK; norm_num
  have hXp : 0 ≤ D.X I ^ (-(3 * σ / 16)) := rpow_nonneg (by linarith) _
  calc ∫⁻ x in Ioi 0, ENNReal.ofReal (‖D.Jp I z x‖ * x ^ (-σ))
      ≤ ∫⁻ x in Ioo 0 (D.L : ℝ) ∪ (Ico (D.L : ℝ) Y ∪ Ici Y), ENNReal.ofReal (‖D.Jp I z x‖ * x ^ (-σ)) :=
        lintegral_mono_set hsub
    _ ≤ (∫⁻ x in Ioo 0 (D.L : ℝ), ENNReal.ofReal (‖D.Jp I z x‖ * x ^ (-σ))) +
          ∫⁻ x in Ico (D.L : ℝ) Y ∪ Ici Y, ENNReal.ofReal (‖D.Jp I z x‖ * x ^ (-σ)) :=
        lintegral_union_le _ _ _
    _ ≤ 0 + ((∫⁻ x in Ico (D.L : ℝ) Y, ENNReal.ofReal (‖D.Jp I z x‖ * x ^ (-σ))) +
          ∫⁻ x in Ici Y, ENNReal.ofReal (‖D.Jp I z x‖ * x ^ (-σ))) := by
        rw [h0]
        gcongr
        exact lintegral_union_le _ _ _
    _ ≤ 0 + (ENNReal.ofReal (1728 * gramK * Cb * D.X I ^ (-(3 * σ / 16)) * Real.log (D.X I) * ‖z‖) +
          ENNReal.ofReal (8 * gramK * Cb / η * D.X I ^ (-(3 * σ / 16)) * Real.log (D.X I) * ‖z‖)) := by
        gcongr
    _ = ENNReal.ofReal (CJ Cb η * D.X I ^ (-(3 * σ / 16)) * Real.log (D.X I) * ‖z‖) := by
        rw [zero_add, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        unfold CJ
        ring

theorem Jp_finNorm (hL : 1 ≤ D.L) (I : Idx) (z : Fin 2 → ℂ) {Cb ε η σ : ℝ}
    (hb : ShortB D.b Cb ε) (hbg : ∀ m : ℕ, 1 ≤ m → ‖D.b m‖ ≤ Cb * (m : ℝ) ^ η) (hCb : 0 ≤ Cb)
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 1000) (hη0 : 0 < η) (hη1 : η ≤ 1) (hησ : η ≤ σ / 16)
    (hσ : σ ≤ 1 / 10) (hX : 1 < D.X I) (hH : 0 < D.H I) (hHX : D.H I ≤ D.X I)
    (hXH : D.X I ^ (3 / 10 : ℝ) / 2 ≤ D.H I) (hYH : D.X I ^ (1 / 4 : ℝ) ≤ D.H I)
    (hinv : ∀ r r', |(gram 2 (D.X I) (D.H I))⁻¹ r r'| ≤ gramK) :
    IntegrableOn (fun x => ‖D.Jp I z x‖ * x ^ (-σ)) (Ioi 0) ∧
      testNorm σ (D.Jp I z) ≤ CJ Cb η * D.X I ^ (-(3 * σ / 16)) * Real.log (D.X I) * ‖z‖ := by
  have hm := D.Jp_measurable hL I z
  have hf : AEStronglyMeasurable (fun x => ‖D.Jp I z x‖ * x ^ (-σ)) (volume.restrict (Ioi 0)) :=
    (hm.norm.mul (measurable_id.pow_const _)).aestronglyMeasurable
  have hlog0 : 0 ≤ Real.log (D.X I) := Real.log_nonneg hX.le
  have hB0 : 0 ≤ CJ Cb η * D.X I ^ (-(3 * σ / 16)) * Real.log (D.X I) * ‖z‖ := by
    have := CJ_nonneg hCb hη0
    have : 0 ≤ D.X I ^ (-(3 * σ / 16)) := rpow_nonneg (by linarith) _
    positivity
  exact integrableOn_of_lint hf (fun x hx => mul_nonneg (norm_nonneg _) (rpow_nonneg (le_of_lt hx) _))
    hB0 (D.Jp_total hL I z hb hbg hCb hε0 hε hη0 hη1 hησ hσ hX hH hHX hXH hYH hinv)

end Data

end Selberg.Interpolation
