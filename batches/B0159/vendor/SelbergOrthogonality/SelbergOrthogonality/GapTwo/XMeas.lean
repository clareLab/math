module

public import SelbergOrthogonality.GapTwo.Voronoi
public import SelbergOrthogonality.GapTwo.ISplit

@[expose] public section

noncomputable section

open Real Complex MeasureTheory Set Filter Topology

namespace Selberg.GapTwo.XMS

theorem measurable_Gamma : Measurable Complex.Gamma := by
  refine measurable_of_tendsto_metrizable (f := fun n s => Complex.GammaSeq s n)
    (fun n => ?_) (tendsto_pi_nhds.2 fun s => Complex.GammaSeq_tendsto_Gamma s)
  unfold Complex.GammaSeq
  fun_prop

theorem sm_integral {H : ℝ × ℝ → ℂ} (hH : Measurable H) :
    StronglyMeasurable fun X => ∫ v, H (X, v) :=
  hH.stronglyMeasurable.integral_prod_right'

theorem measurable_EC (f : Phase) : Measurable fun q : ℝ × ℝ => EC f q.1 q.2 := by
  unfold EC uX fC Finsupp.sum
  fun_prop

theorem measurable_MX_line (f : Phase) (c : ℝ) :
    Measurable fun p : ℝ × ℝ => MX f p.1 (c + p.2 * I) := by
  have hE := measurable_EC f
  have hG : Measurable fun q : (ℝ × ℝ) × ℝ =>
      (q.2 : ℂ) ^ ((c : ℂ) + q.1.2 * I - 1) • (EC f q.1.1 q.2 - 1) := by
    have h2 : Measurable fun q : (ℝ × ℝ) × ℝ => EC f q.1.1 q.2 :=
      hE.comp (measurable_fst.fst.prodMk measurable_snd)
    fun_prop
  exact (hG.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioi (0:ℝ)))).measurable

end Selberg.GapTwo.XMS

namespace Selberg.GapTwo

open Selberg.GapTwo.XMS

theorem Tm_meas (A : Archimedean) {f : Phase} {d₀ : ℝ} (_hf : f.Good d₀) (c σ sg : ℝ) (ℓ n : ℕ) :
    AEStronglyMeasurable (fun X => Tm A f X c σ sg ℓ n) (volume.restrict (Ioi (1:ℝ))) := by
  have hΓ := measurable_Gamma
  have hM := measurable_MX_line f c
  have hH : Measurable fun p : ℝ × ℝ =>
      Bpow A sg (σ + (c + p.2 * I)) * Complex.Gamma (alphaL A ℓ - A.degree * (σ + (c + p.2 * I))) *
        (n : ℂ) ^ ((σ : ℂ) + (c + p.2 * I) - 1) * MX f p.1 (c + p.2 * I) := by
    unfold Bpow
    fun_prop
  exact (sm_integral hH).aestronglyMeasurable

theorem Rm_meas (A : Archimedean) (cp cm : Fin 2 → ℂ) {f : Phase} {d₀ : ℝ} (_hf : f.Good d₀)
    (c σ : ℝ) (n : ℕ) :
    AEStronglyMeasurable (fun X => Rm A cp cm f X c σ n) (volume.restrict (Ioi (1:ℝ))) := by
  have hΓ := measurable_Gamma
  have hM := measurable_MX_line f c
  have hH : Measurable fun p : ℝ × ℝ =>
      (Hfac A (σ + (c + p.2 * I)) - mainK A cp cm (σ + (c + p.2 * I))) *
        (n : ℂ) ^ ((σ : ℂ) + (c + p.2 * I) - 1) * MX f p.1 (c + p.2 * I) := by
    unfold Hfac Archimedean.factor mainK Bpow
    fun_prop
  exact (sm_integral hH).aestronglyMeasurable

end Selberg.GapTwo
