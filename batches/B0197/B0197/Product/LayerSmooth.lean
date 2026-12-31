module

public import B0197.Product.Representation

@[expose] public section

namespace B0197

open Statements MeasureTheory Filter Topology
open scoped ContDiff

noncomputable section

variable {k : ℕ}

abbrev CoordinateTriple (k : ℕ) := ((Fin k → ℝ) × (Fin k → ℝ)) × ℝ

theorem contDiff_derivCoord_top (q : (Fin k → ℝ) × (Fin k → ℝ)) :
    ContDiff ℝ ∞ (derivCoord (k := k) q) := by
  have h1 : ContDiff ℝ ∞ (fderiv ℝ (bumpCoord k)) :=
    (contDiff_infty_iff_fderiv.1 (bumpCoord k).contDiff).2
  have h2 : ContDiff ℝ ∞ fun e : CoordinateTriple k => (q, symp e.1.1 e.1.2 q.1 q.2 / 2) := by
    unfold symp
    fun_prop
  exact h1.clm_apply h2

theorem contDiff_coord_chart (r : ℝ) :
    ContDiff ℝ ∞ fun q : CoordinateTriple k × CoordinateTriple k =>
      coordEquiv k (chart r ((coordEquiv k).symm q.1) ((coordEquiv k).symm q.2)) := by
  show ContDiff ℝ ∞ fun q : CoordinateTriple k × CoordinateTriple k =>
    (((r⁻¹ • (-q.2.1.1 + q.1.1.1), r⁻¹ • (-q.2.1.2 + q.1.1.2)),
      r⁻¹ ^ 2 * (-q.2.2 + q.1.2 + symp (-q.2.1.1) (-q.2.1.2) q.1.1.1 q.1.1.2 / 2)) :
        CoordinateTriple k)
  unfold symp
  fun_prop

theorem contDiff_coord_mul :
    ContDiff ℝ ∞ fun q : CoordinateTriple k × CoordinateTriple k =>
      coordEquiv k ((coordEquiv k).symm q.1 * (coordEquiv k).symm q.2) := by
  show ContDiff ℝ ∞ fun q : CoordinateTriple k × CoordinateTriple k =>
    (((q.1.1.1 + q.2.1.1, q.1.1.2 + q.2.1.2),
      q.1.2 + q.2.2 + symp q.1.1.1 q.1.1.2 q.2.1.1 q.2.1.2 / 2) : CoordinateTriple k)
  unfold symp
  fun_prop

theorem contDiff_coord_rescaledPoint (r : ℝ) (ζ : Heis k) :
    ContDiff ℝ ∞ fun w : CoordinateSpace k => coordEquiv k (rescaledPoint r ζ w) :=
  (contDiff_coord_mul_left ζ).comp ((contDiff_coord_dilation r).comp contDiff_coordinatePoint)

def layerComponent (i : ℤ) (p : (Fin k → ℝ) × (Fin k → ℝ))
    (b : Lp ℝ 2 (volume : Measure (Heis k))) (x : Heis k) : ℝ :=
  ∫ z, b z * ((scale i)⁻¹ ^ (k + 1) * horizontalDeriv (bump k) (chart (scale i) x z) p)

theorem inner_layerField_eq_layerComponent (hk : 0 < k) (i : ℤ)
    (b : Lp ℝ 2 (volume : Measure (Heis k))) (x : Heis k) (p : (Fin k → ℝ) × (Fin k → ℝ)) :
    inner ℝ (layerField hk i b x) (horizontalEquiv k p) = layerComponent i p b x := by
  rw [inner_layerField_apply, inner_bumpDerivL2, ← integral_const_mul, layerComponent]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  have hr := (scale_pos i).ne'
  simp only [bumpDerivAt]
  rw [show scale i * ((scale i)⁻¹ ^ (k + 1) * ((scale i)⁻¹ *
      horizontalDeriv (bump k) (chart (scale i) x z) p) * b z) =
    (scale i * (scale i)⁻¹) * ((scale i)⁻¹ ^ (k + 1) *
      horizontalDeriv (bump k) (chart (scale i) x z) p) * b z by ring,
    mul_inv_cancel₀ hr, one_mul, mul_comm]

theorem integral_heis_eq_coord (h : Heis k → ℝ) :
    ∫ z, h z = ∫ Z : CoordinateTriple k, h ((coordEquiv k).symm Z) := by
  rw [← measurePreserving_coord.integral_comp']
  rfl

theorem locallyIntegrable_coord (b : Lp ℝ 2 (volume : Measure (Heis k))) :
    LocallyIntegrable (fun Z : CoordinateTriple k => b ((coordEquiv k).symm Z)) volume :=
  ((Lp.memLp b).comp_measurePreserving
    (measurePreserving_coord.symm (coordMeasurableEquiv k))).locallyIntegrable one_le_two

theorem layerComponent_eq_integral (i : ℤ) (p : (Fin k → ℝ) × (Fin k → ℝ))
    (b : Lp ℝ 2 (volume : Measure (Heis k))) (X : CoordinateTriple k) :
    layerComponent i p b ((coordEquiv k).symm X) =
      ∫ Z : CoordinateTriple k, b ((coordEquiv k).symm Z) * ((scale i)⁻¹ ^ (k + 1) *
        derivCoord p (coordEquiv k (chart (scale i) ((coordEquiv k).symm X)
          ((coordEquiv k).symm Z)))) := by
  rw [layerComponent, integral_heis_eq_coord]
  rfl

theorem derivCoord_eq_zero (hk : 0 < k) {r : ℝ} (hr : 0 < r) (p : (Fin k → ℝ) × (Fin k → ℝ))
    {x z : Heis k} (h : r / 8 ≤ heisDist z x) : derivCoord p (coordEquiv k (chart r x z)) = 0 := by
  have h1 : 1 / 8 ≤ heisDist 1 (chart r x z) := by
    rw [heisDist_one_chart hk hr, le_inv_mul_iff₀ hr]
    linarith
  rw [← horizontalDeriv_bump_eq_derivCoord, horizontalDeriv_bump_eq_zero hk h1,
    zero_apply]

def layerIntegrand {E : Type*} (i : ℤ) (p : (Fin k → ℝ) × (Fin k → ℝ))
    (P : E → CoordinateTriple k) (q : E × CoordinateTriple k) : ℝ :=
  (scale i)⁻¹ ^ (k + 1) * derivCoord p (coordEquiv k (chart (scale i)
    ((coordEquiv k).symm (P q.1)) ((coordEquiv k).symm q.2)))

theorem contDiff_layerIntegrand {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (i : ℤ)
    (p : (Fin k → ℝ) × (Fin k → ℝ)) {P : E → CoordinateTriple k} (hP : ContDiff ℝ ∞ P) :
    ContDiff ℝ ∞ (layerIntegrand i p P) :=
  contDiff_const.mul ((contDiff_derivCoord_top p).comp
    ((contDiff_coord_chart (scale i)).comp ((hP.comp contDiff_fst).prodMk contDiff_snd)))

theorem layerIntegrand_support (hk : 0 < k) (i : ℤ) (p : (Fin k → ℝ) × (Fin k → ℝ))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P : E → CoordinateTriple k} (hP : Continuous P) (R : ℝ) :
    ∃ K : Set (CoordinateTriple k), IsCompact K ∧
      ∀ y : E, ‖y‖ < R → ∀ Z ∉ K, layerIntegrand i p P (y, Z) = 0 := by
  have : Fact (0 < k) := ⟨hk⟩
  have hr := scale_pos i
  set S := (coordEquiv k).symm '' (P '' Metric.closedBall 0 R)
  have hS : IsCompact S :=
    ((isCompact_closedBall 0 R).image hP).image continuous_coord_symm
  refine ⟨coordEquiv k '' Metric.cthickening (scale i / 8) S,
    (hS.cthickening).image continuous_coord, fun y hy Z hZ => ?_⟩
  rw [layerIntegrand, derivCoord_eq_zero hk hr p, mul_zero]
  by_contra hlt
  rw [not_le] at hlt
  refine hZ ⟨(coordEquiv k).symm Z, ?_, (coordEquiv k).apply_symm_apply Z⟩
  refine Metric.mem_cthickening_of_dist_le _ _ _ S
    ⟨P y, ⟨y, mem_closedBall_zero_iff.2 hy.le, rfl⟩, rfl⟩ ?_
  rw [dist_eq_heisDist]
  exact hlt.le

theorem layerComponent_comp_eq {E : Type*} (i : ℤ) (p : (Fin k → ℝ) × (Fin k → ℝ))
    (b : Lp ℝ 2 (volume : Measure (Heis k))) (P : E → CoordinateTriple k) :
    (fun y => layerComponent i p b ((coordEquiv k).symm (P y))) =
      fun y => ∫ Z, b ((coordEquiv k).symm Z) * layerIntegrand i p P (y, Z) := by
  funext y
  exact layerComponent_eq_integral i p b (P y)

theorem contDiff_layerComponent_comp (hk : 0 < k) (i : ℤ) (p : (Fin k → ℝ) × (Fin k → ℝ))
    (b : Lp ℝ 2 (volume : Measure (Heis k))) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {P : E → CoordinateTriple k}
    (hP : ContDiff ℝ ∞ P) :
    ContDiff ℝ ∞ fun y => layerComponent i p b ((coordEquiv k).symm (P y)) := by
  rw [layerComponent_comp_eq]
  exact contDiff_integral_mul (contDiff_layerIntegrand i p hP) (locallyIntegrable_coord b)
    (layerIntegrand_support hk i p hP.continuous)

theorem contDiff_coordRep_layerComponent (hk : 0 < k) (i : ℤ) (p : (Fin k → ℝ) × (Fin k → ℝ))
    (b : Lp ℝ 2 (volume : Measure (Heis k))) :
    ContDiff ℝ ∞ (coordRep (layerComponent i p b)) :=
  contDiff_layerComponent_comp hk i p b contDiff_id

end

end B0197
