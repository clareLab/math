module

public import B0142.Event.Bounds
public import B0142.Recovery.Average

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped RealInnerProductSpace

variable {d m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Ω → EuclideanSpace ℝ (Fin d)}

theorem integrable_mul_centred (hX : Measurable X) {w : Ω → ℝ} (hw : AEStronglyMeasurable w P)
    (hw1 : ∀ ω, |w ω| ≤ 1) (y : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ω ↦ w ω * (likelihoodRatio (X ω) y - marginalDensity P X y)) P := by
  refine ((integrable_likelihoodRatio_comp hX y).add
    (integrable_const (marginalDensity P X y))).mono'
    (hw.mul ((measurable_likelihoodRatio.comp (hX.prodMk measurable_const)).sub
      measurable_const).aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
  have h1 := likelihoodRatio_pos (X ω) y
  have h2 := marginalDensity_pos hX (P := P) y
  rw [Real.norm_eq_abs, abs_mul]
  have h3 : |likelihoodRatio (X ω) y - marginalDensity P X y| ≤
      likelihoodRatio (X ω) y + marginalDensity P X y := by
    rw [abs_le]
    constructor <;> linarith
  calc |w ω| * |likelihoodRatio (X ω) y - marginalDensity P X y|
      ≤ 1 * |likelihoodRatio (X ω) y - marginalDensity P X y| :=
        mul_le_mul_of_nonneg_right (hw1 ω) (abs_nonneg _)
    _ ≤ _ := by rw [one_mul]; exact h3

theorem abs_integral_mul_centred_le (hX : Measurable X) {w : Ω → ℝ}
    (hw : AEStronglyMeasurable w P) (hw1 : ∀ ω, |w ω| ≤ 1) (y : EuclideanSpace ℝ (Fin d)) :
    |∫ ω, w ω * (likelihoodRatio (X ω) y - marginalDensity P X y) ∂P| ≤
      2 * marginalDensity P X y := by
  have hi : Integrable (fun ω ↦ likelihoodRatio (X ω) y + marginalDensity P X y) P :=
    (integrable_likelihoodRatio_comp hX y).add (integrable_const _)
  refine (abs_integral_le_integral_abs).trans ((integral_mono
    (integrable_mul_centred hX hw hw1 y).abs hi fun ω ↦ ?_).trans_eq ?_)
  · have h1 := likelihoodRatio_pos (X ω) y
    have h2 := marginalDensity_pos hX (P := P) y
    simp only
    rw [abs_mul]
    have h3 : |likelihoodRatio (X ω) y - marginalDensity P X y| ≤
        likelihoodRatio (X ω) y + marginalDensity P X y := by
      rw [abs_le]
      constructor <;> linarith
    calc |w ω| * |likelihoodRatio (X ω) y - marginalDensity P X y|
        ≤ 1 * |likelihoodRatio (X ω) y - marginalDensity P X y| :=
          mul_le_mul_of_nonneg_right (hw1 ω) (abs_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact h3
  · rw [integral_add (integrable_likelihoodRatio_comp hX y) (integrable_const _)]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    unfold marginalDensity
    ring

theorem integral_mul_centred_eq (hX : Measurable X) {w : Ω → ℝ} (hw : AEStronglyMeasurable w P)
    (hw1 : ∀ ω, |w ω| ≤ 1) (y : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, w ω * (likelihoodRatio (X ω) y - marginalDensity P X y) ∂P =
      likelihood P X w y - (∫ ω, w ω ∂P) * marginalDensity P X y := by
  have hwi : Integrable w P :=
    Integrable.of_bound hw 1 (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hw1 ω)
  have e : ∀ ω, w ω * (likelihoodRatio (X ω) y - marginalDensity P X y) =
      w ω * likelihoodRatio (X ω) y - marginalDensity P X y * w ω := fun ω ↦ by ring
  simp_rw [e]
  rw [integral_sub (integrable_mul_likelihoodRatio hw hw1 hX y) (hwi.const_mul _),
    integral_const_mul]
  unfold likelihood
  ring

theorem integral_sign_mul_centred (hX : Measurable X) {V : Ω → EuclideanSpace ℝ (Fin m)}
    (hV : Measurable V) (ξ : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, ((Ioi (0 : ℝ)).indicator (fun _ ↦ (2 : ℝ)) ⟪V ω, ξ⟫ - 1) *
        (likelihoodRatio (X ω) y - marginalDensity P X y) ∂P =
      2 * (likelihood P X ({ω | 0 < ⟪V ω, ξ⟫}.indicator fun _ ↦ (1 : ℝ)) y -
        (∫ ω, {ω | 0 < ⟪V ω, ξ⟫}.indicator (fun _ ↦ (1 : ℝ)) ω ∂P) * marginalDensity P X y) := by
  set E := {ω | 0 < ⟪V ω, ξ⟫} with hEdef
  have hE : MeasurableSet E := measurableSet_lt measurable_const (hV.inner measurable_const)
  have hpt : ∀ ω, (Ioi (0 : ℝ)).indicator (fun _ ↦ (2 : ℝ)) ⟪V ω, ξ⟫ - 1 =
      2 * E.indicator (fun _ ↦ (1 : ℝ)) ω - 1 := by
    intro ω
    by_cases h : 0 < ⟪V ω, ξ⟫
    · rw [Set.indicator_of_mem (show ⟪V ω, ξ⟫ ∈ Ioi 0 from h),
        Set.indicator_of_mem (show ω ∈ E from h)]
      ring
    · rw [Set.indicator_of_notMem (show ⟪V ω, ξ⟫ ∉ Ioi 0 from h),
        Set.indicator_of_notMem (show ω ∉ E from h)]
      ring
  simp_rw [hpt]
  have hb : ∀ ω, |E.indicator (fun _ ↦ (1 : ℝ)) ω| ≤ 1 := fun ω ↦ by
    by_cases h : ω ∈ E <;> simp [h]
  have hm : AEStronglyMeasurable (E.indicator fun _ ↦ (1 : ℝ)) P :=
    (measurable_const.indicator hE).aestronglyMeasurable
  have e : ∀ ω, (2 * E.indicator (fun _ ↦ (1 : ℝ)) ω - 1) *
      (likelihoodRatio (X ω) y - marginalDensity P X y) =
      2 * (E.indicator (fun _ ↦ (1 : ℝ)) ω * (likelihoodRatio (X ω) y - marginalDensity P X y)) -
        (likelihoodRatio (X ω) y - marginalDensity P X y) := fun ω ↦ by ring
  simp_rw [e]
  have h1 := integrable_mul_centred hX hm hb y
  have h2 := integrable_mul_centred (P := P) hX (w := fun _ ↦ 1) aestronglyMeasurable_const
    (fun _ ↦ by simp) y
  simp only [one_mul] at h2
  rw [integral_sub (h1.const_mul 2) h2, integral_const_mul,
    integral_mul_centred_eq hX hm hb y,
    integral_sub (integrable_likelihoodRatio_comp hX y) (integrable_const _)]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  unfold marginalDensity
  ring

end B0142
