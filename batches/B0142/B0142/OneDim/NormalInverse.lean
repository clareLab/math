module

public import B0142.OneDim.Normal
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.MonotoneContinuity

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory Real Set Filter Topology

noncomputable def normalQuantile (p : ℝ) : ℝ := sInf {x | p ≤ normalCDF x}

theorem exists_normalCDF_eq {p : ℝ} (hp : p ∈ Ioo 0 1) : ∃ x, normalCDF x = p := by
  obtain ⟨a, ha⟩ := (tendsto_normalCDF_atBot.eventually (gt_mem_nhds hp.1)).exists
  obtain ⟨b, hb⟩ := (tendsto_normalCDF_atTop.eventually (lt_mem_nhds hp.2)).exists
  exact intermediate_value_univ a b continuous_normalCDF ⟨ha.le, hb.le⟩

theorem normalQuantile_normalCDF (x : ℝ) : normalQuantile (normalCDF x) = x := by
  have : {y | normalCDF x ≤ normalCDF y} = Ici x := by
    ext y
    simp [strictMono_normalCDF.le_iff_le]
  rw [normalQuantile, this, csInf_Ici]

theorem normalCDF_normalQuantile {p : ℝ} (hp : p ∈ Ioo 0 1) :
    normalCDF (normalQuantile p) = p := by
  obtain ⟨x, rfl⟩ := exists_normalCDF_eq hp
  rw [normalQuantile_normalCDF]

theorem strictMonoOn_normalQuantile : StrictMonoOn normalQuantile (Ioo 0 1) := by
  intro p hp q hq hpq
  rw [← strictMono_normalCDF.lt_iff_lt, normalCDF_normalQuantile hp, normalCDF_normalQuantile hq]
  exact hpq

theorem monotoneOn_normalQuantile : MonotoneOn normalQuantile (Ioo 0 1) :=
  strictMonoOn_normalQuantile.monotoneOn

theorem image_normalQuantile : normalQuantile '' Ioo 0 1 = univ :=
  eq_univ_of_forall fun x ↦ ⟨normalCDF x, normalCDF_mem_Ioo x, normalQuantile_normalCDF x⟩

theorem continuousAt_normalQuantile {p : ℝ} (hp : p ∈ Ioo 0 1) :
    ContinuousAt normalQuantile p := by
  refine continuousAt_of_monotoneOn_of_image_mem_nhds monotoneOn_normalQuantile
    (Ioo_mem_nhds hp.1 hp.2) ?_
  rw [image_normalQuantile]
  exact univ_mem

theorem continuousOn_normalQuantile : ContinuousOn normalQuantile (Ioo 0 1) :=
  fun _ hp ↦ (continuousAt_normalQuantile hp).continuousWithinAt

theorem hasDerivAt_normalQuantile {p : ℝ} (hp : p ∈ Ioo 0 1) :
    HasDerivAt normalQuantile (normalPDF (normalQuantile p))⁻¹ p := by
  refine HasDerivAt.of_local_left_inverse (continuousAt_normalQuantile hp)
    (hasDerivAt_normalCDF _) (normalPDF_pos _).ne' ?_
  filter_upwards [Ioo_mem_nhds hp.1 hp.2] with q hq using normalCDF_normalQuantile hq

theorem hasDerivAt_inv_normalPDF_normalQuantile {p : ℝ} (hp : p ∈ Ioo 0 1) :
    HasDerivAt (fun q ↦ (normalPDF (normalQuantile q))⁻¹)
      (normalQuantile p * ((normalPDF (normalQuantile p))⁻¹) ^ 2) p := by
  have h1 := (hasDerivAt_normalPDF (normalQuantile p)).comp p (hasDerivAt_normalQuantile hp)
  refine (h1.inv (normalPDF_pos _).ne').congr_deriv ?_
  have h := (normalPDF_pos (normalQuantile p)).ne'
  simp only [Function.comp_apply]
  field_simp

theorem normalPDF_le_of_abs_le {x K : ℝ} (h : |x| ≤ K) : normalPDF K ≤ normalPDF x := by
  unfold normalPDF
  have hK : x ^ 2 ≤ K ^ 2 := by
    rw [← sq_abs x]
    exact pow_le_pow_left₀ (abs_nonneg x) h 2
  have : exp (-K ^ 2 / 2) ≤ exp (-x ^ 2 / 2) := exp_le_exp.2 (by linarith)
  exact mul_le_mul_of_nonneg_left this (by positivity)

theorem normalCDF_sub_eq (x y : ℝ) :
    normalCDF y - normalCDF x = ∫ t in x..y, normalPDF t := by
  rw [normalCDF_eq_add, normalCDF_eq_add, add_sub_add_left_eq_sub,
    intervalIntegral.integral_interval_sub_left integrable_normalPDF.intervalIntegrable
      integrable_normalPDF.intervalIntegrable]

theorem mul_sub_le_normalCDF_sub {x y K : ℝ} (hx : |x| ≤ K) (hy : |y| ≤ K) (hxy : x ≤ y) :
    normalPDF K * (y - x) ≤ normalCDF y - normalCDF x := by
  rw [normalCDF_sub_eq]
  have h := intervalIntegral.integral_mono_on hxy intervalIntegrable_const
    integrable_normalPDF.intervalIntegrable (f := fun _ ↦ normalPDF K) fun t ht ↦
      normalPDF_le_of_abs_le (abs_le.2 ⟨by linarith [(abs_le.1 hx).1, ht.1],
        by linarith [(abs_le.1 hy).2, ht.2]⟩)
  rw [intervalIntegral.integral_const, smul_eq_mul] at h
  linarith

theorem normalCDF_sub_le (x y : ℝ) (hxy : x ≤ y) :
    normalCDF y - normalCDF x ≤ normalPDF 0 * (y - x) := by
  rw [normalCDF_sub_eq]
  have h := intervalIntegral.integral_mono_on hxy integrable_normalPDF.intervalIntegrable
    intervalIntegrable_const (g := fun _ ↦ normalPDF 0) fun t _ ↦ normalPDF_le t
  rw [intervalIntegral.integral_const, smul_eq_mul] at h
  linarith

theorem mem_Ioo_of_mem_Icc_normalCDF {p K : ℝ} (hp : p ∈ Icc (normalCDF (-K)) (normalCDF K)) :
    p ∈ Ioo 0 1 :=
  ⟨lt_of_lt_of_le (normalCDF_pos _) hp.1, lt_of_le_of_lt hp.2 (normalCDF_lt_one _)⟩

theorem abs_normalQuantile_le {p K : ℝ} (hp : p ∈ Icc (normalCDF (-K)) (normalCDF K)) :
    |normalQuantile p| ≤ K := by
  have h := normalCDF_normalQuantile (mem_Ioo_of_mem_Icc_normalCDF hp)
  refine abs_le.2 ⟨?_, ?_⟩
  · rw [← strictMono_normalCDF.le_iff_le, h]
    exact hp.1
  · rw [← strictMono_normalCDF.le_iff_le, h]
    exact hp.2

theorem normalQuantile_sub_le {p q K : ℝ} (hp : p ∈ Icc (normalCDF (-K)) (normalCDF K))
    (hq : q ∈ Icc (normalCDF (-K)) (normalCDF K)) (hpq : p ≤ q) :
    normalQuantile q - normalQuantile p ≤ (q - p) / normalPDF K := by
  have hp' := mem_Ioo_of_mem_Icc_normalCDF hp
  have hq' := mem_Ioo_of_mem_Icc_normalCDF hq
  have hle : normalQuantile p ≤ normalQuantile q := monotoneOn_normalQuantile hp' hq' hpq
  have h := mul_sub_le_normalCDF_sub (abs_normalQuantile_le hp) (abs_normalQuantile_le hq) hle
  rw [normalCDF_normalQuantile hp', normalCDF_normalQuantile hq'] at h
  rw [le_div_iff₀ (normalPDF_pos K)]
  linarith

theorem abs_normalQuantile_sub_le {p q K : ℝ} (hp : p ∈ Icc (normalCDF (-K)) (normalCDF K))
    (hq : q ∈ Icc (normalCDF (-K)) (normalCDF K)) :
    |normalQuantile q - normalQuantile p| ≤ |q - p| / normalPDF K := by
  rcases le_total p q with hpq | hpq
  · have h := normalQuantile_sub_le hp hq hpq
    have hle : normalQuantile p ≤ normalQuantile q :=
      monotoneOn_normalQuantile (mem_Ioo_of_mem_Icc_normalCDF hp)
        (mem_Ioo_of_mem_Icc_normalCDF hq) hpq
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    exact h
  · have h := normalQuantile_sub_le hq hp hpq
    have hle : normalQuantile q ≤ normalQuantile p :=
      monotoneOn_normalQuantile (mem_Ioo_of_mem_Icc_normalCDF hq)
        (mem_Ioo_of_mem_Icc_normalCDF hp) hpq
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), neg_sub, neg_sub]
    exact h

end B0142
