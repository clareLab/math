module

public import B0172.Gaussian.Partition
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

namespace B0172

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

variable {n n' m : ℕ}

noncomputable def innerMap (u : Fin m → EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  (EuclideanSpace.equiv (Fin m) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i ↦ innerSL ℝ (u i))

theorem innerMap_apply (u : Fin m → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n))
    (i : Fin m) : innerMap u x i = ⟪u i, x⟫ := rfl

theorem inner_innerMap (u : Fin m → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n))
    (t : EuclideanSpace ℝ (Fin m)) : ⟪innerMap u x, t⟫ = ⟪x, ∑ i, t i • u i⟫ := by
  rw [inner_sum, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [innerMap_apply, real_inner_smul_right, real_inner_comm x (u i)]
  simp only [RCLike.inner_apply, conj_trivial]

theorem norm_sum_smul_sq_eq (u : Fin m → EuclideanSpace ℝ (Fin n)) (t : Fin m → ℝ) :
    ‖∑ i, t i • u i‖ ^ 2 = ∑ i, ∑ j, t i * t j * ⟪u i, u j⟫ := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_smul_left, real_inner_smul_right]
  ring

theorem map_innerMap_eq {u : Fin m → EuclideanSpace ℝ (Fin n)}
    {u' : Fin m → EuclideanSpace ℝ (Fin n')} (h : ∀ i j, ⟪u i, u j⟫ = ⟪u' i, u' j⟫) :
    (stdGaussian (EuclideanSpace ℝ (Fin n))).map (innerMap u) =
      (stdGaussian (EuclideanSpace ℝ (Fin n'))).map (innerMap u') := by
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  rw [charFun_apply, charFun_apply, integral_map (innerMap u).continuous.aemeasurable
    (Continuous.aestronglyMeasurable (by fun_prop)), integral_map
    (innerMap u').continuous.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
  simp_rw [inner_innerMap]
  have e : ∀ {d : ℕ} (w : Fin m → EuclideanSpace ℝ (Fin d)),
      ∫ x, Complex.exp (⟪x, ∑ i, t i • w i⟫ * Complex.I)
        ∂stdGaussian (EuclideanSpace ℝ (Fin d)) =
        Complex.exp (-((∑ i, ∑ j, t i * t j * ⟪w i, w j⟫ : ℝ) : ℂ) / 2) := fun w ↦ by
    rw [← charFun_apply, charFun_stdGaussian, ← norm_sum_smul_sq_eq]
    push_cast
    ring_nf
  rw [e u, e u']
  simp_rw [h]

theorem integral_comp_innerMap_eq {u : Fin m → EuclideanSpace ℝ (Fin n)}
    {u' : Fin m → EuclideanSpace ℝ (Fin n')} (h : ∀ i j, ⟪u i, u j⟫ = ⟪u' i, u' j⟫)
    {f : EuclideanSpace ℝ (Fin m) → ℝ} (hf : Measurable f) :
    ∫ x, f (innerMap u x) ∂stdGaussian (EuclideanSpace ℝ (Fin n)) =
      ∫ x, f (innerMap u' x) ∂stdGaussian (EuclideanSpace ℝ (Fin n')) := by
  rw [← integral_map (innerMap u).continuous.aemeasurable hf.aestronglyMeasurable,
    ← integral_map (innerMap u').continuous.aemeasurable hf.aestronglyMeasurable,
    map_innerMap_eq h]

theorem measure_preimage_innerMap_eq {u : Fin m → EuclideanSpace ℝ (Fin n)}
    {u' : Fin m → EuclideanSpace ℝ (Fin n')} (h : ∀ i j, ⟪u i, u j⟫ = ⟪u' i, u' j⟫)
    {S : Set (EuclideanSpace ℝ (Fin m))} (hS : MeasurableSet S) :
    stdGaussian (EuclideanSpace ℝ (Fin n)) (innerMap u ⁻¹' S) =
      stdGaussian (EuclideanSpace ℝ (Fin n')) (innerMap u' ⁻¹' S) := by
  rw [← Measure.map_apply (innerMap u).continuous.measurable hS,
    ← Measure.map_apply (innerMap u').continuous.measurable hS, map_innerMap_eq h]

theorem maxInner_eq_sup_innerMap [NeZero m] (u : Fin m → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    maxInner u x = Finset.univ.sup' Finset.univ_nonempty fun i ↦ innerMap u x i := rfl

theorem integral_maxInner_eq [NeZero m] {u : Fin m → EuclideanSpace ℝ (Fin n)}
    {u' : Fin m → EuclideanSpace ℝ (Fin n')} (h : ∀ i j, ⟪u i, u j⟫ = ⟪u' i, u' j⟫) :
    ∫ x, maxInner u x ∂stdGaussian (EuclideanSpace ℝ (Fin n)) =
      ∫ x, maxInner u' x ∂stdGaussian (EuclideanSpace ℝ (Fin n')) := by
  have hf : Measurable fun y : EuclideanSpace ℝ (Fin m) ↦
      Finset.univ.sup' Finset.univ_nonempty fun i ↦ y i :=
    (Continuous.finset_sup'_apply (s := Finset.univ) Finset.univ_nonempty
      (f := fun i (y : EuclideanSpace ℝ (Fin m)) ↦ y i) fun i _ ↦ by fun_prop).measurable
  simp_rw [maxInner_eq_sup_innerMap]
  exact integral_comp_innerMap_eq h hf

end B0172
