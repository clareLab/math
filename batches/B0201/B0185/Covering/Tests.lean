module

public import B0185.Arrays.Sharp
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

noncomputable section

namespace B0185

open B0184

open Finset Real Classical Filter Topology

open MeasureTheory
open scoped ENNReal NNReal

variable {X U V : Type} [MeasurableSpace X] [MetricSpace U] [MeasurableSpace U] [BorelSpace U]

theorem weighted_image (μ : Measure X) [IsFiniteMeasure μ] {p : X → U} (hp : Measurable p)
    {f : X → ℝ} (hf : Integrable f μ) (ha : ∀ x, 0 ≤ f x) :
    ∃ ν : Measure U, IsFiniteMeasure ν ∧
      (∀ g : U → ℝ, Continuous g →
        (∫ y, g y ∂ν) = ∫ x, f x * g (p x) ∂μ) ∧
      ∀ s : Set U, MeasurableSet s → (ν s).toReal = ∫ x in p ⁻¹' s, f x ∂μ := by
  let ρ := μ.withDensity fun x => ENNReal.ofReal (f x)
  have hρ : IsFiniteMeasure ρ := isFiniteMeasure_withDensity_ofReal hf.2
  refine ⟨ρ.map p, inferInstance, ?_, ?_⟩
  · intro g hg
    rw [integral_map hp.aemeasurable hg.aestronglyMeasurable]
    unfold ρ
    rw [integral_withDensity_eq_integral_toReal_smul₀ hf.aemeasurable.ennreal_ofReal
      (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (ha _), smul_eq_mul]
  · intro s hs
    rw [Measure.map_apply hp hs, withDensity_apply _ (hp hs),
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall ha)
        hf.integrableOn.aestronglyMeasurable]

theorem transfer_tests (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {p : X → U} (hp : Measurable p) {f g : X → ℝ}
    (hf : Integrable f μ) (hg : Integrable g ν) (ha : ∀ x, 0 ≤ f x) (hb : ∀ x, 0 ≤ g x)
    (h : ∀ φ : U → ℝ, Continuous φ →
      (∫ x, f x * φ (p x) ∂μ) = ∫ x, g x * φ (p x) ∂ν)
    (s : Set U) (hs : MeasurableSet s) :
    (∫ x in p ⁻¹' s, f x ∂μ) = ∫ x in p ⁻¹' s, g x ∂ν := by
  obtain ⟨m, hm, hm1, hm2⟩ := weighted_image μ hp hf ha
  obtain ⟨n, hn, hn1, hn2⟩ := weighted_image ν hp hg hb
  have he : m = n := by
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro φ
    rw [hm1 _ φ.continuous, hn1 _ φ.continuous, h _ φ.continuous]
  rw [← hm2 s hs, ← hn2 s hs, he]

theorem calibration_of_tests (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {p : X → U} (hp : Measurable p) {f : X → ℝ} (hf : Integrable f μ) (ha : ∀ x, 0 ≤ f x)
    (h : ∀ φ : U → ℝ, Continuous φ →
      (∫ x, φ (p x) ∂ν) = ∫ x, f x * φ (p x) ∂μ)
    (s : Set U) (hs : MeasurableSet s) :
    (ν (p ⁻¹' s)).toReal = ∫ x in p ⁻¹' s, f x ∂μ := by
  simpa [Measure.real] using transfer_tests ν μ hp (integrable_const (1 : ℝ)) hf
    (fun _ => zero_le_one) ha (fun φ hφ => by simpa using h φ hφ) s hs

variable [CompactSpace U] [MetricSpace V] [MeasurableSpace V] [BorelSpace V] [CompactSpace V]

theorem independence_of_tests (μ : Measure (U × V)) [IsFiniteMeasure μ]
    (h : ∀ (φ : U → ℝ) (ψ : V → ℝ), Continuous φ → Continuous ψ →
      (∫ x, φ x.1 * ψ x.2 ∂μ) = (∫ x, φ x.1 ∂μ) * ∫ x, ψ x.2 ∂μ)
    (s : Set U) (hs : MeasurableSet s) (t : Set V) (ht : MeasurableSet t) :
    μ (s ×ˢ t) = μ (Prod.fst ⁻¹' s) * μ (Prod.snd ⁻¹' t) := by
  let S : Set (U × V) := Prod.fst ⁻¹' s
  have hS : MeasurableSet S := measurable_fst hs
  have aux : ∀ ψ : V → ℝ, Continuous ψ → (∀ v, 0 ≤ ψ v) →
      (∫ x in S, ψ x.2 ∂μ) = (μ S).toReal * ∫ x, ψ x.2 ∂μ := by
    intro ψ hψ h0
    have hi := (hψ.comp (continuous_snd (X := U))).integrable_of_hasCompactSupport
      (μ := μ) (HasCompactSupport.of_compactSpace _)
    have he := transfer_tests μ μ measurable_fst hi
      (integrable_const (∫ x, ψ x.2 ∂μ)) (fun x => h0 x.2)
      (fun _ => integral_nonneg fun x => h0 x.2) (fun φ hφ => by
        simp only [Function.comp_apply, mul_comm (ψ _), integral_const_mul]
        rw [h φ ψ hφ hψ, mul_comm]) s hs
    simpa [S, Measure.real] using he
  have hall : ∀ ψ : V → ℝ, Continuous ψ →
      (∫ x in S, ψ x.2 ∂μ) = (μ S).toReal * ∫ x, ψ x.2 ∂μ := by
    intro ψ hψ
    let a := fun y => max (ψ y) 0
    let b := fun y => max (-ψ y) 0
    have ha : Continuous a := hψ.max continuous_const
    have hb : Continuous b := hψ.neg.max continuous_const
    have he : (fun x : U × V => ψ x.2) = fun x => a x.2 - b x.2 := by
      funext x
      unfold a b
      cases le_total (ψ x.2) 0 with
      | inl h0 => rw [max_eq_right h0, max_eq_left (by linarith)]; ring
      | inr h0 => rw [max_eq_left h0, max_eq_right (by linarith)]; ring
    have hi : ∀ f : V → ℝ, Continuous f → Integrable (fun x => f x.2) μ :=
      fun f hf => (hf.comp continuous_snd).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [he, integral_sub (hi a ha).integrableOn (hi b hb).integrableOn,
      integral_sub (hi a ha) (hi b hb), aux a ha (fun _ => le_max_right _ _),
      aux b hb (fun _ => le_max_right _ _), mul_sub]
  have he := calibration_of_tests μ (μ.restrict S) measurable_snd
    (integrable_const (μ S).toReal) (fun _ => ENNReal.toReal_nonneg)
    (fun ψ hψ => by rw [integral_const_mul]; exact hall ψ hψ) t ht
  rw [Measure.restrict_apply (measurable_snd ht), Set.inter_comm,
    show S ∩ Prod.snd ⁻¹' t = s ×ˢ t from rfl, setIntegral_const, smul_eq_mul] at he
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) (by finiteness)).mp
  rw [ENNReal.toReal_mul, he, mul_comm]
  rfl

end B0185
