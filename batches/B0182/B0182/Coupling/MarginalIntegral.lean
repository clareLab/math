module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.UniformSpace.UniformApproximation

@[expose] public section

namespace B0182

open MeasureTheory Filter Topology

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [TopologicalSpace Z]
  {μ : Measure X} [IsFiniteMeasure μ] {ρ : Z → Measure Y} {p : Y → X}
  (hp : ∀ z, MeasurePreserving p (ρ z) μ) {S : Set Y}
  (hc : ∀ A, MeasurableSet A → Continuous fun z => (ρ z).real (S ∩ p ⁻¹' A))

include hp hc

theorem continuous_setIntegral_simpleFunc_of_map (f : SimpleFunc X ℝ) :
    Continuous fun z => ∫ y in S, f (p y) ∂ρ z := by
  induction f using SimpleFunc.induction with
  | @const c A hA =>
    have e : (fun z => ∫ y in S,
        (SimpleFunc.piecewise A hA (SimpleFunc.const X c) (SimpleFunc.const X 0)) (p y) ∂ρ z) =
        fun z => (ρ z).real (S ∩ p ⁻¹' A) * c := by
      funext z
      have ha := (hp z).measurable hA
      have he : (fun y =>
          (SimpleFunc.piecewise A hA (SimpleFunc.const X c) (SimpleFunc.const X 0)) (p y)) =
          (p ⁻¹' A).indicator fun _ => c := by
        funext y
        by_cases hy : p y ∈ A <;> simp [hy]
      rw [he, integral_indicator_const c ha, Measure.real, Measure.restrict_apply ha,
        Set.inter_comm, smul_eq_mul]
      rfl
    rw [e]
    exact (hc A hA).mul continuous_const
  | @add f g _ hf hg =>
    have e : (fun z => ∫ y in S, (f + g) (p y) ∂ρ z) =
        fun z => (∫ y in S, f (p y) ∂ρ z) + ∫ y in S, g (p y) ∂ρ z := by
      funext z
      exact integral_add
        ((hp z).integrable_comp_of_integrable f.integrable_of_isFiniteMeasure).integrableOn
        ((hp z).integrable_comp_of_integrable g.integrable_of_isFiniteMeasure).integrableOn
    rw [e]
    exact hf.add hg

theorem continuous_setIntegral_of_map {f : X → ℝ} (hf : Measurable f) (hi : Integrable f μ) :
    Continuous fun z => ∫ y in S, f (p y) ∂ρ z := by
  let g := SimpleFunc.approxOn f hf (Set.range f ∪ {0}) 0 (by simp)
  have he : Tendsto (fun n => ∫ x, ‖g n x - f x‖ ∂μ) atTop (𝓝 0) :=
    tendsto_integral_norm_approxOn_sub hf hi
  have ht : TendstoUniformly (fun n z => ∫ y in S, g n (p y) ∂ρ z)
      (fun z => ∫ y in S, f (p y) ∂ρ z) atTop := by
    refine Metric.tendstoUniformly_iff.2 fun ε hε => ?_
    filter_upwards [he.eventually (gt_mem_nhds hε)] with n hn
    intro z
    have hg : Integrable (fun y => g n (p y)) (ρ z) :=
      (hp z).integrable_comp_of_integrable (g n).integrable_of_isFiniteMeasure
    have hfi : Integrable (fun y => f (p y)) (ρ z) := (hp z).integrable_comp_of_integrable hi
    rw [dist_comm, dist_eq_norm, ← integral_sub hg.integrableOn hfi.integrableOn]
    refine lt_of_le_of_lt (norm_integral_le_integral_norm _)
      (lt_of_le_of_lt (integral_mono_measure Measure.restrict_le_self
        (ae_of_all _ fun _ => norm_nonneg _) (hg.sub hfi).norm) ?_)
    have e := integral_map (μ := ρ z) (hp z).measurable.aemeasurable
      (f := fun x => ‖g n x - f x‖) ((g n).measurable.sub hf).norm.aestronglyMeasurable
    rw [(hp z).map_eq] at e
    exact e.symm.trans_lt hn
  exact ht.continuous (Eventually.frequently (Eventually.of_forall fun n =>
    continuous_setIntegral_simpleFunc_of_map hp hc (g n)))

end B0182
