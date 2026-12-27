module

public import B0142.Coupling.Square
public import B0142.OneDim.Intervals
public import B0142.Quantile.Basic
public import B0142.Stein.Hermite
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal

theorem sq_le_mul_of_forall {A B C : ℝ} (hC : 0 ≤ C)
    (h : ∀ t : ℝ, 0 ≤ A - 2 * t * B + t ^ 2 * C) : B ^ 2 ≤ A * C := by
  rcases hC.eq_or_lt with hC0 | hCpos
  · have hB : B = 0 := by
      by_contra hB
      have h1 := h ((A + 1) / (2 * B))
      have e : A - 2 * ((A + 1) / (2 * B)) * B + ((A + 1) / (2 * B)) ^ 2 * C = -1 := by
        rw [← hC0]
        field_simp
        ring
      linarith
    rw [hB, ← hC0]
    simp
  · have h1 := h (B / C)
    have e : A - 2 * (B / C) * B + (B / C) ^ 2 * C = A - B ^ 2 / C := by
      field_simp
      ring
    rw [e, sub_nonneg, div_le_iff₀ hCpos] at h1
    linarith

theorem integrable_of_sq {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : AEStronglyMeasurable f μ) (hf2 : Integrable (fun z ↦ f z ^ 2) μ) :
    Integrable f μ := by
  have := integrable_mul_of_sq (g := fun _ ↦ (1 : ℝ)) hf aestronglyMeasurable_const hf2 (by simp)
  simpa using this

theorem sq_integral_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hf2 : Integrable (fun z ↦ f z ^ 2) μ) (hg2 : Integrable (fun z ↦ g z ^ 2) μ) :
    (∫ z, f z * g z ∂μ) ^ 2 ≤ (∫ z, f z ^ 2 ∂μ) * ∫ z, g z ^ 2 ∂μ := by
  have hfg := integrable_mul_of_sq hf hg hf2 hg2
  refine sq_le_mul_of_forall (integral_nonneg fun _ ↦ sq_nonneg _) fun t ↦ ?_
  have i1 : Integrable (fun z ↦ f z ^ 2 - 2 * t * (f z * g z)) μ := hf2.sub (hfg.const_mul _)
  have h0 : 0 ≤ ∫ z, (f z ^ 2 - 2 * t * (f z * g z) + t ^ 2 * g z ^ 2) ∂μ :=
    integral_nonneg fun z ↦ by
      simp only [Pi.zero_apply]
      nlinarith [sq_nonneg (f z - t * g z)]
  rwa [integral_add i1 (hg2.const_mul _), integral_sub hf2 (hfg.const_mul _),
    integral_const_mul, integral_const_mul] at h0

theorem abs_primitive_sub_le {h : ℝ → ℝ} {L : ℝ} (hc : Continuous h)
    (hL : ∀ x y, |h x - h y| ≤ L * |x - y|) (x δ : ℝ) :
    |(∫ u in (0 : ℝ)..x + δ, h u) - (∫ u in (0 : ℝ)..x, h u) - h x * δ| ≤ L * δ ^ 2 := by
  rw [intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)]
  have e : h x * δ = ∫ _ in x..x + δ, h x := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [e, ← intervalIntegral.integral_sub (hc.intervalIntegrable _ _) intervalIntegrable_const]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := x) (b := x + δ)
    (f := fun u ↦ h u - h x) (C := L * |δ|) (fun u hu ↦ by
      rw [Real.norm_eq_abs]
      refine (hL u x).trans ?_
      have hu' : |u - x| ≤ |δ| := by
        rcases hu with ⟨h1, h2⟩
        rw [abs_le]
        constructor
        · rcases le_total 0 δ with hd | hd
          · simp only [min_eq_left (by linarith : x ≤ x + δ)] at h1
            rw [abs_of_nonneg hd]
            linarith
          · simp only [min_eq_right (by linarith : x + δ ≤ x)] at h1
            rw [abs_of_nonpos hd]
            linarith
        · rcases le_total 0 δ with hd | hd
          · simp only [max_eq_right (by linarith : x ≤ x + δ)] at h2
            rw [abs_of_nonneg hd]
            linarith
          · simp only [max_eq_left (by linarith : x + δ ≤ x)] at h2
            rw [abs_of_nonpos hd]
            linarith [abs_nonneg δ]
      have hL0 : 0 ≤ L := by
        have := hL 1 0
        norm_num at this
        exact (abs_nonneg _).trans this
      exact mul_le_mul_of_nonneg_left hu' hL0)
  rw [Real.norm_eq_abs, add_sub_cancel_left] at hb
  calc _ ≤ L * |δ| * |δ| := hb
    _ = L * δ ^ 2 := by rw [mul_assoc, abs_mul_abs_self, sq]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Y V : Ω → ℝ}

omit [IsProbabilityMeasure P] in
theorem integral_comp_eq_of_map (hY : Measurable Y) (hYlaw : P.map Y = gaussianReal 0 1)
    {φ : ℝ → ℝ} (hφ : AEStronglyMeasurable φ (gaussianReal 0 1)) :
    ∫ ω, φ (Y ω) ∂P = ∫ z, φ z ∂gaussianReal 0 1 := by
  rw [← hYlaw] at hφ ⊢
  exact (integral_map hY.aemeasurable hφ).symm

omit [IsProbabilityMeasure P] in
theorem integrable_comp_of_map (hY : Measurable Y) (hYlaw : P.map Y = gaussianReal 0 1)
    {φ : ℝ → ℝ} (hφ : AEStronglyMeasurable φ (gaussianReal 0 1))
    (hi : Integrable φ (gaussianReal 0 1)) : Integrable (fun ω ↦ φ (Y ω)) P := by
  rw [← hYlaw] at hφ hi
  exact (integrable_map_measure hφ hY.aemeasurable).1 hi

theorem integral_sq_sub_le_of_map (hY : Measurable Y) (hV : Measurable V)
    (hYlaw : P.map Y = gaussianReal 0 1) (hV2 : Integrable (fun ω ↦ V ω ^ 2) P) {s : ℝ}
    {Q : ℝ → ℝ} (hQ : Monotone Q)
    (hQlaw : (gaussianReal 0 1).map Q = P.map fun ω ↦ Y ω + s * V ω) :
    Integrable (fun z ↦ (Q z - z) ^ 2) (gaussianReal 0 1) ∧
      ∫ z, (Q z - z) ^ 2 ∂gaussianReal 0 1 ≤ s ^ 2 * ∫ ω, V ω ^ 2 ∂P := by
  have hlaw2 : (gaussianReal 0 1).map (fun z ↦ -z) = P.map fun ω ↦ -Y ω := by
    rw [show (fun ω ↦ -Y ω) = (fun x : ℝ ↦ -x) ∘ Y from rfl,
      ← Measure.map_map measurable_neg hY, hYlaw]
  have h := lintegral_sq_countermonotone_le (P := P) (μ := gaussianReal 0 1)
    (A := fun ω ↦ Y ω + s * V ω) (B := fun ω ↦ -Y ω)
    (hY.add (hV.const_mul s)) hY.neg hQ (fun a b hab ↦ neg_le_neg hab) hQlaw hlaw2
  have e1 : ∀ z : ℝ, (Q z + -z) ^ 2 = (Q z - z) ^ 2 := fun z ↦ by ring
  have e2 : ∀ ω, (Y ω + s * V ω + -Y ω) ^ 2 = s ^ 2 * V ω ^ 2 := fun ω ↦ by ring
  beta_reduce at h
  simp_rw [e1, e2] at h
  rw [← ofReal_integral_eq_lintegral_ofReal (hV2.const_mul _)
    (ae_of_all _ fun ω ↦ by positivity)] at h
  have hm : Measurable fun z ↦ (Q z - z) ^ 2 := (hQ.measurable.sub measurable_id).pow_const 2
  have hi : Integrable (fun z ↦ (Q z - z) ^ 2) (gaussianReal 0 1) := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ sq_nonneg _)]
    exact h.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hi, ?_⟩
  rw [← integral_const_mul, ← ENNReal.ofReal_le_ofReal_iff
    (integral_nonneg fun ω ↦ by positivity),
    ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ ↦ sq_nonneg _)]
  exact h

theorem abs_integral_test_sub_le (hY : Measurable Y) (hV : Measurable V)
    (hYlaw : P.map Y = gaussianReal 0 1) (hV2 : Integrable (fun ω ↦ V ω ^ 2) P) {s : ℝ}
    {Q : ℝ → ℝ} (hQ : Monotone Q)
    (hQlaw : (gaussianReal 0 1).map Q = P.map fun ω ↦ Y ω + s * V ω)
    (hQ2 : Integrable (fun z ↦ (Q z - z) ^ 2) (gaussianReal 0 1))
    {h : ℝ → ℝ} {L M : ℝ} (hc : Continuous h) (hL : ∀ x y, |h x - h y| ≤ L * |x - y|)
    (hM : ∀ x, |h x| ≤ M) :
    |∫ z, h z * (Q z - z) ∂gaussianReal 0 1 - s * ∫ ω, h (Y ω) * V ω ∂P| ≤
      L * (∫ z, (Q z - z) ^ 2 ∂gaussianReal 0 1 + s ^ 2 * ∫ ω, V ω ^ 2 ∂P) := by
  set γ := gaussianReal 0 1
  set H : ℝ → ℝ := fun x ↦ ∫ u in (0 : ℝ)..x, h u with hH
  have hHc : Continuous H :=
    intervalIntegral.continuous_primitive (fun a b ↦ hc.intervalIntegrable a b) 0
  have hHb : ∀ x, |H x| ≤ M * |x| := fun x ↦ by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := x) (C := M)
      (f := h) (fun u _ ↦ by rw [Real.norm_eq_abs]; exact hM u)
    rwa [Real.norm_eq_abs, sub_zero] at this
  have hQm : Measurable Q := hQ.measurable
  have hγ2 : Integrable (fun z : ℝ ↦ z ^ 2) γ := integrable_sq_gaussianReal
  have hz1 : Integrable (fun z : ℝ ↦ z) γ := integrable_of_sq aestronglyMeasurable_id hγ2
  have hD1 : Integrable (fun z ↦ Q z - z) γ :=
    integrable_of_sq (hQm.sub measurable_id).aestronglyMeasurable hQ2
  have hQ1 : Integrable Q γ :=
    (hD1.add hz1).congr (ae_of_all _ fun z ↦ by simp)
  have hY1 : Integrable Y P :=
    integrable_comp_of_map (φ := fun z ↦ z) hY hYlaw aestronglyMeasurable_id hz1
  have hV1 : Integrable V P := integrable_of_sq hV.aestronglyMeasurable hV2
  have hboundI : ∀ {μ : Measure ℝ} {F : ℝ → ℝ} {G : ℝ → ℝ}, Continuous G → Measurable F →
      Integrable F μ → (∀ x, |G x| ≤ M * |x|) → Integrable (fun z ↦ G (F z)) μ := by
    intro μ F G hG hF hFi hGb
    refine (hFi.abs.const_mul M).mono' (hG.measurable.comp hF).aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs]
    exact hGb (F z)
  have iHQ : Integrable (fun z ↦ H (Q z)) γ := hboundI hHc hQm hQ1 hHb
  have iHz : Integrable (fun z ↦ H z) γ := hboundI hHc measurable_id hz1 hHb
  have ihD : Integrable (fun z ↦ h z * (Q z - z)) γ := by
    have hm : Measurable fun z ↦ h z * (Q z - z) := hc.measurable.mul (hQm.sub measurable_id)
    refine (hD1.abs.const_mul M).mono' hm.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hM z) (abs_nonneg _)
  have hYsm : Measurable fun ω ↦ Y ω + s * V ω := hY.add (hV.const_mul s)
  have iHYs : Integrable (fun ω ↦ H (Y ω + s * V ω)) P := by
    refine ((hY1.abs.add (hV1.abs.const_mul |s|)).const_mul M).mono'
      (hHc.measurable.comp hYsm).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    refine (hHb _).trans ?_
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
    refine mul_le_mul_of_nonneg_left ?_ hM0
    calc |Y ω + s * V ω| ≤ |Y ω| + |s * V ω| := abs_add_le _ _
      _ = |Y ω| + |s| * |V ω| := by rw [abs_mul]
  have iHY : Integrable (fun ω ↦ H (Y ω)) P := by
    refine (hY1.abs.const_mul M).mono' (hHc.measurable.comp hY).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    exact hHb _
  have ihV : Integrable (fun ω ↦ h (Y ω) * V ω) P := by
    refine (hV1.abs.const_mul M).mono' ((hc.measurable.comp hY).mul hV).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hM _) (abs_nonneg _)
  have E1 : ∫ z, H (Q z) ∂γ = ∫ ω, H (Y ω + s * V ω) ∂P := by
    rw [← integral_map hQm.aemeasurable hHc.aestronglyMeasurable, hQlaw,
      integral_map hYsm.aemeasurable hHc.aestronglyMeasurable]
  have E2 : ∫ ω, H (Y ω) ∂P = ∫ z, H z ∂γ :=
    integral_comp_eq_of_map hY hYlaw hHc.aestronglyMeasurable
  have RZ : ∀ z, |H (Q z) - H z - h z * (Q z - z)| ≤ L * (Q z - z) ^ 2 := by
    intro z
    have := abs_primitive_sub_le hc hL z (Q z - z)
    rwa [add_sub_cancel] at this
  have RY : ∀ ω, |H (Y ω + s * V ω) - H (Y ω) - h (Y ω) * (s * V ω)| ≤
      L * (s * V ω) ^ 2 := fun ω ↦ abs_primitive_sub_le hc hL (Y ω) (s * V ω)
  have iHQz : Integrable (fun z ↦ H (Q z) - H z) γ := iHQ.sub iHz
  have iHYd : Integrable (fun ω ↦ H (Y ω + s * V ω) - H (Y ω)) P := iHYs.sub iHY
  have ihVs : Integrable (fun ω ↦ h (Y ω) * (s * V ω)) P :=
    (ihV.const_mul s).congr (ae_of_all _ fun ω ↦ by simp only; ring)
  have bZ := norm_integral_le_of_norm_le (hQ2.const_mul L)
    (ae_of_all γ fun z ↦ (Real.norm_eq_abs _).trans_le (RZ z))
  have bY := norm_integral_le_of_norm_le ((hV2.const_mul (s ^ 2)).const_mul L)
    (ae_of_all P fun ω ↦ (Real.norm_eq_abs _).trans_le ((RY ω).trans_eq (by ring)))
  rw [Real.norm_eq_abs] at bZ bY
  rw [integral_sub iHQz ihD, integral_sub iHQ iHz, integral_const_mul] at bZ
  rw [integral_sub iHYd ihVs, integral_sub iHYs iHY, integral_const_mul,
    integral_const_mul] at bY
  have e3 : ∫ ω, h (Y ω) * (s * V ω) ∂P = s * ∫ ω, h (Y ω) * V ω ∂P := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    simp only
    ring
  rw [e3, ← E1, E2] at bY
  have key : ∫ z, h z * (Q z - z) ∂γ - s * ∫ ω, h (Y ω) * V ω ∂P =
      (∫ z, H (Q z) ∂γ - ∫ z, H z ∂γ - s * ∫ ω, h (Y ω) * V ω ∂P) -
        (∫ z, H (Q z) ∂γ - ∫ z, H z ∂γ - ∫ z, h z * (Q z - z) ∂γ) := by ring
  rw [key]
  calc _ ≤ |∫ z, H (Q z) ∂γ - ∫ z, H z ∂γ - s * ∫ ω, h (Y ω) * V ω ∂P| +
        |∫ z, H (Q z) ∂γ - ∫ z, H z ∂γ - ∫ z, h z * (Q z - z) ∂γ| := abs_sub _ _
    _ ≤ L * (s ^ 2 * ∫ ω, V ω ^ 2 ∂P) + L * ∫ z, (Q z - z) ^ 2 ∂γ := add_le_add bY bZ
    _ = _ := by ring

end B0142
