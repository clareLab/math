module

public import B0142.Model.LogConvex
public import B0142.Quantile.LogConvex

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory Real Set Filter Topology WithLp

variable {d : ℕ}

theorem exists_monotone_quantile {M : EuclideanSpace ℝ (Fin d) → ℝ} (hpos : ∀ x, 0 < M x)
    (hc : Continuous M) (hlog : ConvexOn ℝ univ (fun x ↦ log (M x))) :
    ∃ f : ℝ → ℝ, (∀ z, 0 < f z) ∧ Monotone f ∧ ConvexOn ℝ univ f ∧
      ConvexOn ℝ univ (fun z ↦ log (f z)) ∧
      (gaussianReal 0 1).map f = (stdGaussian (EuclideanSpace ℝ (Fin d))).map M := by
  have ht : Continuous (toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) := by fun_prop
  have hlog' : ConvexOn ℝ univ (fun x : Fin d → ℝ ↦ log (M (toLp 2 x))) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have h := hlog.2 (mem_univ (toLp 2 x)) (mem_univ (toLp 2 y)) ha hb hab
    simpa only [WithLp.toLp_add, WithLp.toLp_smul] using h
  obtain ⟨f, hf1, hf2, hf3, hf4, hf5⟩ :=
    exists_logConvex_quantile (M := fun x ↦ M (toLp 2 x)) (fun x ↦ hpos _) (hc.comp ht) hlog'
  refine ⟨f, hf1, hf2, hf3, hf4, ?_⟩
  rw [hf5, ← map_pi_eq_stdGaussian, Measure.map_map hc.measurable ht.measurable]
  rfl

theorem exists_antitone_quantile {M : EuclideanSpace ℝ (Fin d) → ℝ} (hpos : ∀ x, 0 < M x)
    (hc : Continuous M) (hlog : ConvexOn ℝ univ (fun x ↦ log (M x))) :
    ∃ g : ℝ → ℝ, (∀ z, 0 < g z) ∧ Antitone g ∧ ConvexOn ℝ univ g ∧
      ConvexOn ℝ univ (fun z ↦ log (g z)) ∧
      (gaussianReal 0 1).map g = (stdGaussian (EuclideanSpace ℝ (Fin d))).map M := by
  obtain ⟨f, hf1, hf2, hf3, hf4, hf5⟩ := exists_monotone_quantile hpos hc hlog
  have hneg : ∀ {F : ℝ → ℝ}, ConvexOn ℝ univ F → ConvexOn ℝ univ (fun z ↦ F (-z)) := by
    intro F hF
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have h := hF.2 (mem_univ (-x)) (mem_univ (-y)) ha hb hab
    simp only [smul_eq_mul] at h ⊢
    convert h using 2
    ring
  refine ⟨fun z ↦ f (-z), fun z ↦ hf1 _, fun a b h ↦ hf2 (neg_le_neg h), hneg hf3, hneg hf4, ?_⟩
  have h1 : (fun z ↦ f (-z)) = f ∘ fun z ↦ -z := rfl
  rw [h1, ← Measure.map_map hf2.measurable measurable_neg, gaussianReal_map_neg, neg_zero, hf5]

end B0142
