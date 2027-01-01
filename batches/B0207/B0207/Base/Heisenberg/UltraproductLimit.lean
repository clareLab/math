module

public import B0207.Base.Heisenberg.BlowUp
public import B0207.Base.CStar.Ultraproduct
public import Mathlib.Analysis.CStarAlgebra.lpSpace
public import Mathlib.Order.Filter.Ultrafilter.Basic

@[expose] public section

namespace B0207

open MeasureTheory Set Function Filter Topology ComplexConjugate
open scoped ContDiff ComplexOrder ENNReal

noncomputable instance lpInftyCStarAlgebra {ι : Type*} {A : ι → Type*} [∀ i, Nontrivial (A i)]
    [∀ i, CStarAlgebra (A i)] : CStarAlgebra (lp A ∞) where

theorem continuous_of_norm_sub_le_heisenbergDistance {E : Type*} [NormedAddCommGroup E]
    {f : ℝ × ℝ × ℝ → E} {L : ℝ} (h : ∀ x y, ‖f x - f y‖ ≤ L * heisenbergDistance x y) :
    Continuous f := by
  refine Metric.continuous_iff.2 fun x₀ ε hε => ?_
  have hL : 0 < |L| + 1 := by positivity
  have hev := eventually_heisenbergDistance_lt x₀ (ε := ε / (|L| + 1)) (by positivity)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hev
  refine ⟨δ, hδ, fun x hx => ?_⟩
  have hd := hball (Metric.mem_ball.2 hx)
  simp only [mem_ofPred_eq] at hd
  rw [dist_eq_norm]
  calc ‖f x - f x₀‖ ≤ L * heisenbergDistance x x₀ := h x x₀
    _ ≤ |L| * heisenbergDistance x₀ x := by
        rw [heisenbergDistance_comm]
        exact mul_le_mul_of_nonneg_right (le_abs_self L) (heisenbergDistance_nonneg _ _)
    _ ≤ |L| * (ε / (|L| + 1)) := mul_le_mul_of_nonneg_left hd.le (abs_nonneg L)
    _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ hL]
        nlinarith [abs_nonneg L]

theorem isOpen_heisenbergDistance_lt (x : ℝ × ℝ × ℝ) (η : ℝ) :
    IsOpen {y | heisenbergDistance x y < η} := by
  refine isOpen_iff_mem_nhds.2 fun y₀ hy₀ => ?_
  simp only [mem_ofPred_eq] at hy₀
  filter_upwards [eventually_heisenbergDistance_lt y₀ (sub_pos.2 hy₀)] with y hy
  calc heisenbergDistance x y ≤ heisenbergDistance x y₀ + heisenbergDistance y₀ y :=
        heisenbergDistance_triangle _ _ _
    _ < η := by linarith

theorem tendsto_integral_smul_of_lipschitz {ι : Type*} {U : Filter ι}
    {h : ι → ℝ × ℝ × ℝ → ℂ} {h₀ : ℝ × ℝ × ℝ → ℂ} {K : ℝ}
    (hh : ∀ n x y, ‖h n x - h n y‖ ≤ K * heisenbergDistance x y)
    (hh₀ : ∀ x y, ‖h₀ x - h₀ y‖ ≤ K * heisenbergDistance x y)
    (hlim : ∀ x, Tendsto (fun n => h n x) U (𝓝 (h₀ x))) {w : ℝ × ℝ × ℝ → ℝ}
    (hw : Continuous w) (hwc : HasCompactSupport w) :
    Tendsto (fun n => ∫ x, w x • h n x) U (𝓝 (∫ x, w x • h₀ x)) := by
  have hhc : ∀ n, Continuous (h n) := fun n => continuous_of_norm_sub_le_heisenbergDistance (hh n)
  have hh₀c : Continuous h₀ := continuous_of_norm_sub_le_heisenbergDistance hh₀
  have hwi : Integrable w := hw.integrable_of_hasCompactSupport hwc
  set W := ∫ x, ‖w x‖ with hW
  have hW0 : 0 ≤ W := integral_nonneg fun x => norm_nonneg _
  have hK : 0 ≤ |K| := abs_nonneg K
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  set η := ε / (2 * (W + 1) * (2 * |K| + 1)) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨J, hJ⟩ := hwc.isCompact.elim_finite_subcover (fun j : ℝ × ℝ × ℝ =>
    {y | heisenbergDistance j y < η}) (fun j => isOpen_heisenbergDistance_lt j η)
    (fun y _ => mem_iUnion.2 ⟨y, by simp [heisenbergDistance_self, hη0]⟩)
  have hev : ∀ᶠ n in U, ∀ j ∈ J, ‖h n j - h₀ j‖ < η :=
    (Filter.eventually_all_finset J).2 fun j _ => (Metric.tendsto_nhds.1 (hlim j)) η hη0 |>.mono
      fun n hn => by rwa [dist_eq_norm] at hn
  filter_upwards [hev] with n hn
  have hpt : ∀ x, ‖w x • h n x - w x • h₀ x‖ ≤ ‖w x‖ * ((2 * |K| + 1) * η) := fun x => by
    rw [← smul_sub, norm_smul]
    by_cases hx : x ∈ tsupport w
    · refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      obtain ⟨j, hjJ, hj⟩ := mem_iUnion₂.1 (hJ hx)
      simp only [mem_ofPred_eq] at hj
      have k1 : ‖h n x - h n j‖ ≤ |K| * η := ((hh n x j).trans (mul_le_mul_of_nonneg_right
        (le_abs_self K) (heisenbergDistance_nonneg _ _))).trans (by
          rw [heisenbergDistance_comm]
          exact mul_le_mul_of_nonneg_left hj.le hK)
      have k3 : ‖h₀ j - h₀ x‖ ≤ |K| * η := ((hh₀ j x).trans (mul_le_mul_of_nonneg_right
        (le_abs_self K) (heisenbergDistance_nonneg _ _))).trans
          (mul_le_mul_of_nonneg_left hj.le hK)
      have k2 := (hn j hjJ).le
      calc ‖h n x - h₀ x‖ = ‖(h n x - h n j) + (h n j - h₀ j) + (h₀ j - h₀ x)‖ := by
            congr 1
            abel
        _ ≤ ‖h n x - h n j‖ + ‖h n j - h₀ j‖ + ‖h₀ j - h₀ x‖ := norm_add₃_le
        _ ≤ (2 * |K| + 1) * η := by linarith
    · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero, zero_mul, zero_mul]
  have hi1 : Integrable fun x => w x • h n x :=
    (hw.smul (hhc n)).integrable_of_hasCompactSupport hwc.smul_right
  have hi2 : Integrable fun x => w x • h₀ x :=
    (hw.smul hh₀c).integrable_of_hasCompactSupport hwc.smul_right
  rw [dist_eq_norm, ← integral_sub hi1 hi2]
  calc ‖∫ x, (w x • h n x - w x • h₀ x)‖ ≤ ∫ x, ‖w x‖ * ((2 * |K| + 1) * η) :=
        norm_integral_le_of_norm_le (hwi.norm.mul_const _) (Eventually.of_forall hpt)
    _ = W * ((2 * |K| + 1) * η) := integral_mul_const _ _
    _ < ε := by
        rw [hη]
        have h1 : W * ((2 * |K| + 1) * (ε / (2 * (W + 1) * (2 * |K| + 1)))) =
            ε * (W / (2 * (W + 1))) := by
          field_simp
        rw [h1]
        have h2 : W / (2 * (W + 1)) < 1 := by
          rw [div_lt_one (by positivity)]
          linarith
        nlinarith

end B0207
