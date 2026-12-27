module

public import B0142.Quantile.Convex
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory Real Set Filter Topology

theorem convexOn_exp_comp {Q : ℝ → ℝ} (hQ : ConvexOn ℝ univ Q) :
    ConvexOn ℝ univ (fun z ↦ exp (Q z)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have h1 := hQ.2 (mem_univ x) (mem_univ y) ha hb hab
  have h2 := convexOn_exp.2 (mem_univ (Q x)) (mem_univ (Q y)) ha hb hab
  simp only [smul_eq_mul] at h1 h2 ⊢
  exact (exp_le_exp.2 h1).trans h2

theorem exists_logConvex_quantile {n : ℕ} {M : (Fin n → ℝ) → ℝ} (hpos : ∀ x, 0 < M x)
    (hc : Continuous M) (hlog : ConvexOn ℝ univ (fun x ↦ log (M x))) :
    ∃ f : ℝ → ℝ, (∀ z, 0 < f z) ∧ Monotone f ∧ ConvexOn ℝ univ f ∧
      ConvexOn ℝ univ (fun z ↦ log (f z)) ∧
      (gaussianReal 0 1).map f = (Measure.pi fun _ ↦ gaussianReal 0 1).map M := by
  set γ : Measure (Fin n → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1 with hγ
  have hlc : Continuous fun x ↦ log (M x) := hc.log fun x ↦ (hpos x).ne'
  set ν := γ.map (fun x ↦ log (M x)) with hν
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hlc.aemeasurable).2 inferInstance
  have hQ := convexOn_quantile_normalCDF hlog hlc
  refine ⟨fun z ↦ exp (quantile ν (normalCDF z)), fun z ↦ exp_pos _,
    fun a b h ↦ exp_le_exp.2 (monotone_quantile_normalCDF h), convexOn_exp_comp hQ, ?_, ?_⟩
  · simpa only [log_exp] using hQ
  · have hm : Measurable fun z ↦ quantile ν (normalCDF z) := monotone_quantile_normalCDF.measurable
    have h1 : (fun z ↦ exp (quantile ν (normalCDF z))) =
        exp ∘ fun z ↦ quantile ν (normalCDF z) := rfl
    have h2 : M = exp ∘ fun x ↦ log (M x) := by
      ext x
      simp [exp_log (hpos x)]
    rw [h1, ← Measure.map_map measurable_exp hm, map_quantile_normalCDF, hν,
      Measure.map_map measurable_exp hlc.measurable, ← h2]

end B0142
