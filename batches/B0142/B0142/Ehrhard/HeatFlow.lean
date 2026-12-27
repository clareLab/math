module

public import B0142.HeatSemigroup.Derivatives
public import B0142.OneDim.NormalInverse

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory Real Set Filter Topology

theorem lipschitzWith_normalCDF_comp {u : ℝ → ℝ} {L : NNReal} (hL : LipschitzWith L u) :
    LipschitzWith ((normalPDF 0).toNNReal * L) (fun x ↦ normalCDF (u x)) :=
  lipschitzWith_normalCDF.comp hL

theorem abs_normalCDF_le_one (x : ℝ) : |normalCDF x| ≤ 1 := by
  rw [abs_of_nonneg (normalCDF_nonneg x)]
  exact (normalCDF_lt_one x).le

theorem normalCDF_mem_Icc_of_abs_le {x K : ℝ} (h : |x| ≤ K) :
    normalCDF x ∈ Icc (normalCDF (-K)) (normalCDF K) :=
  ⟨strictMono_normalCDF.monotone (abs_le.1 h).1, strictMono_normalCDF.monotone (abs_le.1 h).2⟩

theorem heatSemigroup_normalCDF_mem_Icc {u : ℝ → ℝ} {K : ℝ} {L : NNReal}
    (hK : ∀ x, |u x| ≤ K) (hL : LipschitzWith L u) (t x : ℝ) :
    heatSemigroup t (fun x ↦ normalCDF (u x)) x ∈ Icc (normalCDF (-K)) (normalCDF K) :=
  heatSemigroup_mem_Icc (lipschitzWith_normalCDF_comp hL).continuous.measurable
    (fun x ↦ normalCDF_mem_Icc_of_abs_le (hK x)) t x

theorem heatSemigroup_normalCDF_mem_Ioo {u : ℝ → ℝ} {K : ℝ} {L : NNReal}
    (hK : ∀ x, |u x| ≤ K) (hL : LipschitzWith L u) (t x : ℝ) :
    heatSemigroup t (fun x ↦ normalCDF (u x)) x ∈ Ioo 0 1 :=
  mem_Ioo_of_mem_Icc_normalCDF (heatSemigroup_normalCDF_mem_Icc hK hL t x)

theorem abs_normalQuantile_heatSemigroup_le {u : ℝ → ℝ} {K : ℝ} {L : NNReal}
    (hK : ∀ x, |u x| ≤ K) (hL : LipschitzWith L u) (t x : ℝ) :
    |normalQuantile (heatSemigroup t (fun x ↦ normalCDF (u x)) x)| ≤ K :=
  abs_normalQuantile_le (heatSemigroup_normalCDF_mem_Icc hK hL t x)

theorem continuous_normalQuantile_heatSemigroup {u : ℝ → ℝ} {K : ℝ} {L : NNReal}
    (hK : ∀ x, |u x| ≤ K) (hL : LipschitzWith L u) :
    Continuous (fun p : ℝ × ℝ ↦
      normalQuantile (heatSemigroup p.1 (fun x ↦ normalCDF (u x)) p.2)) :=
  continuousOn_normalQuantile.comp_continuous
    (continuous_heatSemigroup (lipschitzWith_normalCDF_comp hL)
      (fun x ↦ abs_normalCDF_le_one (u x)))
    (fun p ↦ heatSemigroup_normalCDF_mem_Ioo hK hL p.1 p.2)

theorem normalQuantile_heatSemigroup_zero (u : ℝ → ℝ) (x : ℝ) :
    normalQuantile (heatSemigroup 0 (fun x ↦ normalCDF (u x)) x) = u x := by
  rw [heatSemigroup_zero, normalQuantile_normalCDF]

theorem hasDerivAt_heatSemigroup_normalCDF {u : ℝ → ℝ} {L : NNReal} (hL : LipschitzWith L u)
    {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (heatSemigroup t (fun x ↦ normalCDF (u x)))
      (deriv (heatSemigroup t (fun x ↦ normalCDF (u x))) x) x :=
  (hasDerivAt_heatSemigroup_space ht (lipschitzWith_normalCDF_comp hL).continuous.measurable
    (fun x ↦ abs_normalCDF_le_one (u x)) x).differentiableAt.hasDerivAt

theorem hasDerivAt_normalQuantile_heatSemigroup {u : ℝ → ℝ} {K : ℝ} {L : NNReal}
    (hK : ∀ x, |u x| ≤ K) (hL : LipschitzWith L u) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun x ↦ normalQuantile (heatSemigroup t (fun x ↦ normalCDF (u x)) x))
      ((normalPDF (normalQuantile (heatSemigroup t (fun x ↦ normalCDF (u x)) x)))⁻¹ *
        deriv (heatSemigroup t (fun x ↦ normalCDF (u x))) x) x :=
  (hasDerivAt_normalQuantile (heatSemigroup_normalCDF_mem_Ioo hK hL t x)).comp x
    (hasDerivAt_heatSemigroup_normalCDF hL ht x)

theorem hasDerivAt_deriv_normalQuantile_heatSemigroup {u : ℝ → ℝ} {K : ℝ} {L : NNReal}
    (hK : ∀ x, |u x| ≤ K) (hL : LipschitzWith L u) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun x ↦ (normalPDF (normalQuantile
        (heatSemigroup t (fun x ↦ normalCDF (u x)) x)))⁻¹ *
        deriv (heatSemigroup t (fun x ↦ normalCDF (u x))) x)
      ((normalPDF (normalQuantile (heatSemigroup t (fun x ↦ normalCDF (u x)) x)))⁻¹ *
          deriv (deriv (heatSemigroup t (fun x ↦ normalCDF (u x)))) x +
        normalQuantile (heatSemigroup t (fun x ↦ normalCDF (u x)) x) *
          ((normalPDF (normalQuantile (heatSemigroup t (fun x ↦ normalCDF (u x)) x)))⁻¹ *
            deriv (heatSemigroup t (fun x ↦ normalCDF (u x))) x) ^ 2) x := by
  have h1 := (hasDerivAt_inv_normalPDF_normalQuantile
    (heatSemigroup_normalCDF_mem_Ioo hK hL t x)).comp x
    (hasDerivAt_heatSemigroup_normalCDF hL ht x)
  have h2 := hasDerivAt_deriv_heatSemigroup ht
    (lipschitzWith_normalCDF_comp hL).continuous.measurable
    (fun x ↦ abs_normalCDF_le_one (u x)) x
  refine (h1.mul h2).congr_deriv ?_
  simp only [Function.comp_apply]
  ring

theorem hasDerivAt_normalQuantile_heatSemigroup_time {u : ℝ → ℝ} {K : ℝ} {L : NNReal}
    (hK : ∀ x, |u x| ≤ K) (hL : LipschitzWith L u) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun s ↦ normalQuantile (heatSemigroup s (fun x ↦ normalCDF (u x)) x))
      ((normalPDF (normalQuantile (heatSemigroup t (fun x ↦ normalCDF (u x)) x)))⁻¹ *
        (deriv (deriv (heatSemigroup t (fun x ↦ normalCDF (u x)))) x / 2)) t := by
  have h := heat_equation ht (lipschitzWith_normalCDF_comp hL).continuous.measurable
    (fun x ↦ abs_normalCDF_le_one (u x)) x
  exact HasDerivAt.comp (h₂ := normalQuantile) t
    (hasDerivAt_normalQuantile (heatSemigroup_normalCDF_mem_Ioo hK hL t x)) h

theorem abs_deriv_normalQuantile_heatSemigroup_le {u : ℝ → ℝ} {K : ℝ} {L : NNReal}
    (hK : ∀ x, |u x| ≤ K) (hL : LipschitzWith L u) (t x : ℝ) :
    |(normalPDF (normalQuantile (heatSemigroup t (fun x ↦ normalCDF (u x)) x)))⁻¹ *
        deriv (heatSemigroup t (fun x ↦ normalCDF (u x))) x| ≤
      (normalPDF K)⁻¹ * (normalPDF 0 * L) := by
  have h1 := abs_deriv_heatSemigroup_le (lipschitzWith_normalCDF_comp hL)
    (fun x ↦ abs_normalCDF_le_one (u x)) t x
  rw [NNReal.coe_mul, Real.coe_toNNReal _ (normalPDF_nonneg 0)] at h1
  have hA := abs_normalQuantile_heatSemigroup_le hK hL t x
  have h2 : (normalPDF (normalQuantile (heatSemigroup t (fun x ↦ normalCDF (u x)) x)))⁻¹ ≤
      (normalPDF K)⁻¹ :=
    inv_anti₀ (normalPDF_pos K) (normalPDF_le_of_abs_le hA)
  rw [abs_mul, abs_of_pos (inv_pos.2 (normalPDF_pos _))]
  exact mul_le_mul h2 h1 (abs_nonneg _) (inv_nonneg.2 (normalPDF_nonneg K))

end B0142
