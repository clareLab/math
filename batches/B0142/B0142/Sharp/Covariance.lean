module

public import B0142.Sharp.Formula

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal RealInnerProductSpace

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem integral_comp_label {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E]
    {B : Ω → Fin n} (hB : Measurable B) (g : Fin n → E) :
    ∫ ω, g (B ω) ∂P = ∑ i, P.real (B ⁻¹' {i}) • g i := by
  rw [← integral_map hB.aemeasurable StronglyMeasurable.of_discrete.aestronglyMeasurable,
    integral_fintype (Integrable.of_finite)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [measureReal_def, measureReal_def, Measure.map_apply hB (measurableSet_singleton i)]

theorem covarianceHSNorm_label {n : ℕ} {B : Ω → Fin n} (hB : Measurable B) (w : Fin n → H) :
    covarianceHSNorm P (fun ω ↦ w (B ω)) = √(∑ i, ∑ j, P.real (B ⁻¹' {i}) * P.real (B ⁻¹' {j}) *
      ⟪w i - ∑ l, P.real (B ⁻¹' {l}) • w l, w j - ∑ l, P.real (B ⁻¹' {l}) • w l⟫ ^ 2) := by
  unfold covarianceHSNorm
  rw [integral_comp_label hB w]
  set c := ∑ l, P.real (B ⁻¹' {l}) • w l
  congr 1
  rw [integral_comp_label hB (fun i ↦ ∫ ω', ⟪w i - c, w (B ω') - c⟫ ^ 2 ∂P)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_comp_label hB (fun j ↦ ⟪w i - c, w j - c⟫ ^ 2), smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_eq_mul]
  ring

theorem integral_norm_sub_integral_sq_le {V : Ω → H} (hV : AEStronglyMeasurable V P) {C : ℝ}
    (hC : ∀ ω, ‖V ω‖ ≤ C) :
    ∫ ω, ‖V ω - ∫ x, V x ∂P‖ ^ 2 ∂P ≤ ∫ ω, ‖V ω‖ ^ 2 ∂P := by
  have hVi : Integrable V P := Integrable.of_bound hV C (ae_of_all _ hC)
  set c := ∫ x, V x ∂P with hc
  have h2 : Integrable (fun ω ↦ ‖V ω‖ ^ 2) P :=
    Integrable.of_bound (hV.norm.pow 2) (C ^ 2) (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hC ω) 2)
  have hin : Integrable (fun ω ↦ ⟪c, V ω⟫) P := hVi.const_inner c
  have e : ∀ ω, ‖V ω - c‖ ^ 2 = ‖V ω‖ ^ 2 - 2 * ⟪c, V ω⟫ + ‖c‖ ^ 2 := fun ω ↦ by
    rw [norm_sub_sq_real, real_inner_comm]
  simp_rw [e]
  have s1 : ∫ ω, (‖V ω‖ ^ 2 - 2 * ⟪c, V ω⟫ + ‖c‖ ^ 2) ∂P =
      ∫ ω, (‖V ω‖ ^ 2 - 2 * ⟪c, V ω⟫) ∂P + ∫ ω, ‖c‖ ^ 2 ∂P :=
    integral_add (h2.sub (hin.const_mul 2)) (integrable_const _)
  have s2 : ∫ ω, (‖V ω‖ ^ 2 - 2 * ⟪c, V ω⟫) ∂P =
      ∫ ω, ‖V ω‖ ^ 2 ∂P - ∫ ω, 2 * ⟪c, V ω⟫ ∂P := integral_sub h2 (hin.const_mul 2)
  rw [s1, s2, integral_const_mul, integral_const, probReal_univ, one_smul,
    integral_inner hVi c, ← hc, real_inner_self_eq_norm_sq]
  nlinarith [sq_nonneg ‖c‖]

theorem sqrt_integral_sq_add_le {β : Type*} [MeasurableSpace β] {μ : Measure β}
    [IsFiniteMeasure μ] {a b : β → ℝ} (ha : AEStronglyMeasurable a μ)
    (hb : AEStronglyMeasurable b μ) {C : ℝ} (haC : ∀ z, |a z| ≤ C) (hbC : ∀ z, |b z| ≤ C) :
    √(∫ z, (a z + b z) ^ 2 ∂μ) ≤ √(∫ z, a z ^ 2 ∂μ) + √(∫ z, b z ^ 2 ∂μ) := by
  have hsq : ∀ f : β → ℝ, AEStronglyMeasurable f μ → (∀ z, |f z| ≤ C) →
      Integrable (fun z ↦ f z ^ 2) μ := fun f hf hfC ↦
    Integrable.of_bound (hf.pow 2) (C ^ 2) (ae_of_all _ fun z ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hfC z) 2)
  have ia := hsq a ha haC
  have ib := hsq b hb hbC
  have iab : Integrable (fun z ↦ a z * b z) μ :=
    Integrable.of_bound (ha.mul hb) (C * C) (ae_of_all _ fun z ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (haC z) (hbC z) (abs_nonneg _) ((abs_nonneg _).trans (haC z)))
  have hA : 0 ≤ ∫ z, a z ^ 2 ∂μ := integral_nonneg fun z ↦ sq_nonneg _
  have hB : 0 ≤ ∫ z, b z ^ 2 ∂μ := integral_nonneg fun z ↦ sq_nonneg _
  have hcs := sq_integral_mul_le ha hb ia ib
  have hab : ∫ z, a z * b z ∂μ ≤ √(∫ z, a z ^ 2 ∂μ) * √(∫ z, b z ^ 2 ∂μ) := by
    rw [← Real.sqrt_mul hA]
    exact (le_abs_self _).trans (Real.abs_le_sqrt hcs)
  have e : ∫ z, (a z + b z) ^ 2 ∂μ =
      ∫ z, a z ^ 2 ∂μ + 2 * ∫ z, a z * b z ∂μ + ∫ z, b z ^ 2 ∂μ := by
    calc ∫ z, (a z + b z) ^ 2 ∂μ = ∫ z, ((a z ^ 2 + 2 * (a z * b z)) + b z ^ 2) ∂μ := by
          congr 1
          funext z
          ring
      _ = ∫ z, (a z ^ 2 + 2 * (a z * b z)) ∂μ + ∫ z, b z ^ 2 ∂μ :=
          integral_add (ia.add (iab.const_mul 2)) ib
      _ = ∫ z, a z ^ 2 ∂μ + 2 * ∫ z, a z * b z ∂μ + ∫ z, b z ^ 2 ∂μ := by
          rw [integral_add ia (iab.const_mul 2), integral_const_mul]
  calc √(∫ z, (a z + b z) ^ 2 ∂μ)
      ≤ √((√(∫ z, a z ^ 2 ∂μ) + √(∫ z, b z ^ 2 ∂μ)) ^ 2) := by
        refine Real.sqrt_le_sqrt ?_
        rw [e, add_sq, Real.sq_sqrt hA, Real.sq_sqrt hB]
        nlinarith
    _ = √(∫ z, a z ^ 2 ∂μ) + √(∫ z, b z ^ 2 ∂μ) := Real.sqrt_sq (by positivity)

theorem abs_sqrt_integral_sq_sub_le {β : Type*} [MeasurableSpace β] {μ : Measure β}
    [IsFiniteMeasure μ] {F F' : β → ℝ} (hF : AEStronglyMeasurable F μ)
    (hF' : AEStronglyMeasurable F' μ) {C : ℝ} (hFC : ∀ z, |F z| ≤ C) (hF'C : ∀ z, |F' z| ≤ C) :
    |√(∫ z, F z ^ 2 ∂μ) - √(∫ z, F' z ^ 2 ∂μ)| ≤ √(∫ z, (F z - F' z) ^ 2 ∂μ) := by
  have hd : ∀ z, |F z - F' z| ≤ C + C := fun z ↦ (abs_sub _ _).trans (add_le_add (hFC z) (hF'C z))
  have hd' : ∀ z, |F' z - F z| ≤ C + C := fun z ↦ by rw [abs_sub_comm]; exact hd z
  have hFC' : ∀ z, |F z| ≤ C + C := fun z ↦ by linarith [hFC z, (abs_nonneg _).trans (hFC z)]
  have hF'C' : ∀ z, |F' z| ≤ C + C := fun z ↦ by
    linarith [hF'C z, (abs_nonneg _).trans (hF'C z)]
  have h1 := sqrt_integral_sq_add_le (a := F') (b := fun z ↦ F z - F' z) hF' (hF.sub hF') hF'C' hd
  have h2 := sqrt_integral_sq_add_le (a := F) (b := fun z ↦ F' z - F z) hF (hF'.sub hF) hFC' hd'
  have e1 : ∫ z, (F' z + (F z - F' z)) ^ 2 ∂μ = ∫ z, F z ^ 2 ∂μ := by
    congr 1
    funext z
    ring
  have e2 : ∫ z, (F z + (F' z - F z)) ^ 2 ∂μ = ∫ z, F' z ^ 2 ∂μ := by
    congr 1
    funext z
    ring
  have e3 : ∫ z, (F' z - F z) ^ 2 ∂μ = ∫ z, (F z - F' z) ^ 2 ∂μ := by
    congr 1
    funext z
    ring
  rw [e1] at h1
  rw [e2, e3] at h2
  rw [abs_sub_le_iff]
  constructor <;> linarith

theorem abs_covarianceHSNorm_sub_le {V W : Ω → H} (hV : StronglyMeasurable V)
    (hW : StronglyMeasurable W) {C : ℝ} (hVC : ∀ ω, ‖V ω‖ ≤ C) (hWC : ∀ ω, ‖W ω‖ ≤ C) :
    |covarianceHSNorm P V - covarianceHSNorm P W| ≤
      √(2 * (∫ ω, ‖V ω - W ω‖ ^ 2 ∂P) * ((∫ ω, ‖V ω‖ ^ 2 ∂P) + ∫ ω, ‖W ω‖ ^ 2 ∂P)) := by
  set cV := ∫ x, V x ∂P with hcV
  set cW := ∫ x, W x ∂P with hcW
  have hVi : Integrable V P := Integrable.of_bound hV.aestronglyMeasurable C (ae_of_all _ hVC)
  have hWi : Integrable W P := Integrable.of_bound hW.aestronglyMeasurable C (ae_of_all _ hWC)

  have hcVC : ‖cV‖ ≤ C := by
    have := norm_integral_le_of_norm_le_const (μ := P) (ae_of_all _ hVC)
    rwa [probReal_univ, mul_one] at this
  have hcWC : ‖cW‖ ≤ C := by
    have := norm_integral_le_of_norm_le_const (μ := P) (ae_of_all _ hWC)
    rwa [probReal_univ, mul_one] at this
  have hC0 : 0 ≤ C := (norm_nonneg _).trans hcVC
  have hV2 : ∀ ω, ‖V ω - cV‖ ≤ C + C := fun ω ↦ (norm_sub_le _ _).trans (add_le_add (hVC ω) hcVC)
  have hW2 : ∀ ω, ‖W ω - cW‖ ≤ C + C := fun ω ↦ (norm_sub_le _ _).trans (add_le_add (hWC ω) hcWC)
  set F : Ω × Ω → ℝ := fun z ↦ ⟪V z.1 - cV, V z.2 - cV⟫ with hF
  set F' : Ω × Ω → ℝ := fun z ↦ ⟪W z.1 - cW, W z.2 - cW⟫ with hF'
  have hFm : StronglyMeasurable F :=
    ((hV.comp_measurable measurable_fst).sub stronglyMeasurable_const).inner
      ((hV.comp_measurable measurable_snd).sub stronglyMeasurable_const)
  have hF'm : StronglyMeasurable F' :=
    ((hW.comp_measurable measurable_fst).sub stronglyMeasurable_const).inner
      ((hW.comp_measurable measurable_snd).sub stronglyMeasurable_const)
  have hbd : ∀ (U : Ω → H) (c : H), (∀ ω, ‖U ω - c‖ ≤ C + C) →
      ∀ z : Ω × Ω, |⟪U z.1 - c, U z.2 - c⟫| ≤ (C + C) * (C + C) := fun U c hU z ↦
    (abs_real_inner_le_norm _ _).trans (mul_le_mul (hU _) (hU _) (norm_nonneg _) (by linarith))
  have hFb : ∀ z, |F z| ≤ (C + C) * (C + C) := hbd V cV hV2
  have hF'b : ∀ z, |F' z| ≤ (C + C) * (C + C) := hbd W cW hW2
  have hsqi : ∀ f : Ω × Ω → ℝ, StronglyMeasurable f → (∀ z, |f z| ≤ (C + C) * (C + C)) →
      Integrable (fun z ↦ f z ^ 2) (P.prod P) := fun f hf hfb ↦
    Integrable.of_bound (hf.aestronglyMeasurable.pow 2) (((C + C) * (C + C)) ^ 2)
      (ae_of_all _ fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hfb z) 2)
  have hcovV : covarianceHSNorm P V = √(∫ z, F z ^ 2 ∂(P.prod P)) := by
    unfold covarianceHSNorm
    rw [integral_prod _ (hsqi F hFm hFb)]
  have hcovW : covarianceHSNorm P W = √(∫ z, F' z ^ 2 ∂(P.prod P)) := by
    unfold covarianceHSNorm
    rw [integral_prod _ (hsqi F' hF'm hF'b)]
  rw [hcovV, hcovW]
  refine (abs_sqrt_integral_sq_sub_le hFm.aestronglyMeasurable hF'm.aestronglyMeasurable hFb
    hF'b).trans (Real.sqrt_le_sqrt ?_)
  set Δ : Ω → H := fun ω ↦ (V ω - cV) - (W ω - cW) with hΔ
  have hΔm : StronglyMeasurable Δ :=
    (hV.sub stronglyMeasurable_const).sub (hW.sub stronglyMeasurable_const)
  have hn2 : ∀ (U : Ω → H), StronglyMeasurable U → ∀ D : ℝ, (∀ ω, ‖U ω‖ ≤ D) →
      Integrable (fun ω ↦ ‖U ω‖ ^ 2) P := fun U hU D hD ↦
    Integrable.of_bound (hU.aestronglyMeasurable.norm.pow 2) (D ^ 2) (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hD ω) 2)
  have hΔb : ∀ ω, ‖Δ ω‖ ≤ (C + C) + (C + C) := fun ω ↦
    (norm_sub_le _ _).trans (add_le_add (hV2 ω) (hW2 ω))
  have iΔ := hn2 Δ hΔm _ hΔb
  have iV := hn2 (fun ω ↦ V ω - cV) (hV.sub stronglyMeasurable_const) _ hV2
  have iW := hn2 (fun ω ↦ W ω - cW) (hW.sub stronglyMeasurable_const) _ hW2
  have hpw : ∀ z : Ω × Ω, (F z - F' z) ^ 2 ≤
      2 * (‖Δ z.1‖ ^ 2 * ‖V z.2 - cV‖ ^ 2) + 2 * (‖W z.1 - cW‖ ^ 2 * ‖Δ z.2‖ ^ 2) := by
    intro z
    have e : F z - F' z = ⟪Δ z.1, V z.2 - cV⟫ + ⟪W z.1 - cW, Δ z.2⟫ := by
      simp only [hF, hF', hΔ, inner_sub_left, inner_sub_right]
      ring
    rw [e]
    have h1 : ⟪Δ z.1, V z.2 - cV⟫ ^ 2 ≤ ‖Δ z.1‖ ^ 2 * ‖V z.2 - cV‖ ^ 2 := by
      rw [← mul_pow, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
    have h2 : ⟪W z.1 - cW, Δ z.2⟫ ^ 2 ≤ ‖W z.1 - cW‖ ^ 2 * ‖Δ z.2‖ ^ 2 := by
      rw [← mul_pow, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
    nlinarith [sq_nonneg (⟪Δ z.1, V z.2 - cV⟫ - ⟪W z.1 - cW, Δ z.2⟫)]
  have hR1 : Integrable (fun z : Ω × Ω ↦ ‖Δ z.1‖ ^ 2 * ‖V z.2 - cV‖ ^ 2) (P.prod P) :=
    iΔ.mul_prod iV
  have hR2 : Integrable (fun z : Ω × Ω ↦ ‖W z.1 - cW‖ ^ 2 * ‖Δ z.2‖ ^ 2) (P.prod P) :=
    iW.mul_prod iΔ
  have hFF : Integrable (fun z ↦ (F z - F' z) ^ 2) (P.prod P) := by
    refine ((hR1.const_mul 2).add (hR2.const_mul 2)).mono'
      ((hFm.sub hF'm).aestronglyMeasurable.pow 2) (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hpw z
  refine (integral_mono (g := fun z : Ω × Ω ↦ 2 * (‖Δ z.1‖ ^ 2 * ‖V z.2 - cV‖ ^ 2) +
    2 * (‖W z.1 - cW‖ ^ 2 * ‖Δ z.2‖ ^ 2)) hFF ((hR1.const_mul 2).add (hR2.const_mul 2))
    hpw).trans ?_
  rw [integral_add (hR1.const_mul 2) (hR2.const_mul 2), integral_const_mul, integral_const_mul,
    integral_prod_mul (fun ω ↦ ‖Δ ω‖ ^ 2) (fun ω ↦ ‖V ω - cV‖ ^ 2),
    integral_prod_mul (fun ω ↦ ‖W ω - cW‖ ^ 2) (fun ω ↦ ‖Δ ω‖ ^ 2)]
  have hΔe : ∀ ω, Δ ω = (V ω - W ω) - ∫ x, (V x - W x) ∂P := fun ω ↦ by
    rw [integral_sub hVi hWi, ← hcV, ← hcW, hΔ]
    abel_nf
  have kΔ : ∫ ω, ‖Δ ω‖ ^ 2 ∂P ≤ ∫ ω, ‖V ω - W ω‖ ^ 2 ∂P := by
    simp_rw [hΔe]
    exact integral_norm_sub_integral_sq_le (hV.sub hW).aestronglyMeasurable (C := C + C)
      fun ω ↦ (norm_sub_le _ _).trans (add_le_add (hVC ω) (hWC ω))
  have kV : ∫ ω, ‖V ω - cV‖ ^ 2 ∂P ≤ ∫ ω, ‖V ω‖ ^ 2 ∂P :=
    integral_norm_sub_integral_sq_le hV.aestronglyMeasurable hVC
  have kW : ∫ ω, ‖W ω - cW‖ ^ 2 ∂P ≤ ∫ ω, ‖W ω‖ ^ 2 ∂P :=
    integral_norm_sub_integral_sq_le hW.aestronglyMeasurable hWC
  have p1 : 0 ≤ ∫ ω, ‖Δ ω‖ ^ 2 ∂P := integral_nonneg fun ω ↦ sq_nonneg _
  have p2 : 0 ≤ ∫ ω, ‖V ω - cV‖ ^ 2 ∂P := integral_nonneg fun ω ↦ sq_nonneg _
  have p3 : 0 ≤ ∫ ω, ‖W ω - cW‖ ^ 2 ∂P := integral_nonneg fun ω ↦ sq_nonneg _
  have p4 : 0 ≤ ∫ ω, ‖V ω - W ω‖ ^ 2 ∂P := integral_nonneg fun ω ↦ sq_nonneg _
  have q1 := mul_le_mul kΔ kV p2 p4
  have q2 := mul_le_mul kW kΔ p1 (integral_nonneg fun ω ↦ sq_nonneg _)
  nlinarith

end B0142
