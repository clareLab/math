module

public import B0197.Heis.Measure
public import Mathlib.MeasureTheory.Group.Measure

@[expose] public section

namespace B0197

open Statements MeasureTheory Module

noncomputable section

variable {k : ℕ}

theorem map_eq_of_coord_skew {f : Heis k → Heis k}
    {A : (Fin k → ℝ) × (Fin k → ℝ) → (Fin k → ℝ) × (Fin k → ℝ)}
    {B : (Fin k → ℝ) × (Fin k → ℝ) → ℝ → ℝ} {c₁ c₂ : ENNReal}
    (hA : MeasurePreserving A volume (c₁ • volume)) (hB : Measurable (Function.uncurry B))
    (hB' : ∀ v, Measure.map (B v) volume = c₂ • volume)
    (hf : ∀ z, coordMeasurableEquiv k (f z) = (A (coordMeasurableEquiv k z).1,
      B (coordMeasurableEquiv k z).1 (coordMeasurableEquiv k z).2)) :
    Measurable f ∧ Measure.map f volume = (c₁ * c₂) • volume := by
  set S : ((Fin k → ℝ) × (Fin k → ℝ)) × ℝ → ((Fin k → ℝ) × (Fin k → ℝ)) × ℝ :=
    fun p => (A p.1, B p.1 p.2)
  have hS := hA.skew_product hB (Filter.Eventually.of_forall hB')
  rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul] at hS
  have hfe : f = (coordMeasurableEquiv k).symm ∘ S ∘ coordMeasurableEquiv k := by
    funext z
    simp only [Function.comp_apply, S, ← hf, MeasurableEquiv.symm_apply_apply]
  have hm : Measurable f := by
    rw [hfe]
    exact (coordMeasurableEquiv k).symm.measurable.comp (hS.measurable.comp
      (coordMeasurableEquiv k).measurable)
  refine ⟨hm, ?_⟩
  have hS' : Measure.map S volume = (c₁ * c₂) • volume := hS.map_eq
  rw [hfe, ← Measure.map_map (coordMeasurableEquiv k).symm.measurable
    (hS.measurable.comp (coordMeasurableEquiv k).measurable),
    ← Measure.map_map hS.measurable (coordMeasurableEquiv k).measurable,
    measurePreserving_coord.map_eq, hS', Measure.map_smul, ← volume_heis_eq]
  exact (coordMeasurableEquiv k).symm.measurable.aemeasurable

theorem map_translate_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (μ : Measure E)
    [μ.IsAddHaarMeasure] (c : E) : Measure.map (fun v => c + v) μ = (1 : ENNReal) • μ := by
  rw [one_smul]
  exact map_add_left_eq_self μ c

theorem map_translate_right_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (μ : Measure E)
    [μ.IsAddHaarMeasure] (c : E) : Measure.map (fun v => v + c) μ = (1 : ENNReal) • μ := by
  rw [one_smul]
  exact map_add_right_eq_self μ c

theorem isAddHaarMeasure_horizontal :
    (volume : Measure ((Fin k → ℝ) × (Fin k → ℝ))).IsAddHaarMeasure := by
  have := isAddHaarMeasure_volume_pi (Fin k)
  exact Measure.prod.instIsAddHaarMeasure _ _

instance : (volume : Measure (Heis k)).IsMulLeftInvariant := by
  have := isAddHaarMeasure_horizontal (k := k)
  refine ⟨fun g => ?_⟩
  have h := map_eq_of_coord_skew (f := fun z => g * z) (c₁ := 1) (c₂ := 1)
    (A := fun v => (g.x, g.y) + v) (B := fun v t => g.t + t + symp g.x g.y v.1 v.2 / 2)
    ⟨by fun_prop, map_translate_eq _ _⟩ (by unfold symp Function.uncurry; fun_prop)
    (fun v => by
      have e : (fun t => g.t + t + symp g.x g.y v.1 v.2 / 2) =
          fun t => (g.t + symp g.x g.y v.1 v.2 / 2) + t := by
        funext t
        ring
      rw [e]
      exact map_translate_eq _ _)
    (fun z => rfl)
  rw [h.2, one_mul, one_smul]

instance : (volume : Measure (Heis k)).IsMulRightInvariant := by
  have := isAddHaarMeasure_horizontal (k := k)
  refine ⟨fun g => ?_⟩
  have h := map_eq_of_coord_skew (f := fun z => z * g) (c₁ := 1) (c₂ := 1)
    (A := fun v => v + (g.x, g.y)) (B := fun v t => t + g.t + symp v.1 v.2 g.x g.y / 2)
    ⟨by fun_prop, map_translate_right_eq _ _⟩ (by unfold symp Function.uncurry; fun_prop)
    (fun v => by
      have e : (fun t => t + g.t + symp v.1 v.2 g.x g.y / 2) =
          fun t => t + (g.t + symp v.1 v.2 g.x g.y / 2) := by
        funext t
        ring
      rw [e]
      exact map_translate_right_eq _ _)
    (fun z => rfl)
  rw [h.2, one_mul, one_smul]

theorem map_neg_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (μ : Measure E)
    [μ.IsAddHaarMeasure] : Measure.map (fun v => -v) μ = (1 : ENNReal) • μ := by
  have e : (fun v : E => -v) = fun v => (1 : ℝ) • (0 - v) := by
    funext v
    simp
  rw [e, map_affine_reflection μ one_ne_zero, one_pow, inv_one, abs_one, ENNReal.ofReal_one]

instance : (volume : Measure (Heis k)).IsInvInvariant := by
  have := isAddHaarMeasure_horizontal (k := k)
  refine ⟨?_⟩
  have h := map_eq_of_coord_skew (f := fun z : Heis k => z⁻¹) (c₁ := 1) (c₂ := 1)
    (A := fun v => -v) (B := fun _ t => -t) ⟨by fun_prop, map_neg_eq _⟩
    (by unfold Function.uncurry; fun_prop) (fun _ => map_neg_eq _) (fun z => rfl)
  show Measure.map (fun z : Heis k => z⁻¹) volume = volume
  rw [h.2, one_mul, one_smul]

theorem map_dilation {s : ℝ} (hs : 0 < s) :
    Measure.map (dilation s) (volume : Measure (Heis k)) =
      ENNReal.ofReal ((s ^ (2 * k + 2))⁻¹) • volume := by
  have := isAddHaarMeasure_horizontal (k := k)
  have h := map_eq_of_coord_skew (f := dilation s)
    (c₁ := ENNReal.ofReal |(s ^ finrank ℝ ((Fin k → ℝ) × (Fin k → ℝ)))⁻¹|)
    (c₂ := ENNReal.ofReal |((s ^ 2) ^ finrank ℝ ℝ)⁻¹|)
    (A := fun v => s • v) (B := fun _ t => s ^ 2 * t)
    ⟨by fun_prop, Measure.map_addHaar_smul _ hs.ne'⟩ (by unfold Function.uncurry; fun_prop)
    (fun _ => Measure.map_addHaar_smul _ (pow_ne_zero 2 hs.ne')) (fun z => rfl)
  rw [h.2, ← ENNReal.ofReal_mul (abs_nonneg _), finrank_horizontal, Module.finrank_self,
    pow_one, abs_of_pos (by positivity), abs_of_pos (by positivity), ← mul_inv, ← pow_add,
    show k + k + 2 = 2 * k + 2 by ring]

end

end B0197
