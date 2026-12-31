module

public import B0197.Product.LayerSmooth
public import Mathlib.Algebra.QuadraticDiscriminant

@[expose] public section

namespace B0197

open Statements MeasureTheory Filter Topology
open scoped ContDiff

noncomputable section

variable {k : ℕ}

def scaleWeight (c : ℝ) : CoordinateIndex k → ℝ
  | Sum.inl _ => c
  | Sum.inr _ => c ^ 2

def scaleCoord (c : ℝ) : CoordinateSpace k →L[ℝ] CoordinateSpace k :=
  ContinuousLinearMap.pi fun i => scaleWeight c i • ContinuousLinearMap.proj i

theorem scaleCoord_apply (c : ℝ) (w : CoordinateSpace k) (i : CoordinateIndex k) :
    scaleCoord c w i = scaleWeight c i * w i := by
  simp [scaleCoord]

theorem dilation_coordinatePoint (c : ℝ) (w : CoordinateSpace k) :
    dilation c (coordinatePoint w) = coordinatePoint (scaleCoord c w) := by
  ext i <;> simp [dilation, coordinatePoint, scaleCoord_apply, scaleWeight]

theorem scaleWeight_nonneg {c : ℝ} (hc : 0 ≤ c) (i : CoordinateIndex k) :
    0 ≤ scaleWeight c i := by
  rcases i with i | i
  · exact hc
  · exact sq_nonneg c

theorem scaleWeight_le {c : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1) (i : CoordinateIndex k) :
    scaleWeight c i ≤ c := by
  rcases i with i | i
  · exact le_rfl
  · show c ^ 2 ≤ c
    nlinarith

theorem norm_scaleCoord_le {c : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1) :
    ‖(scaleCoord c : CoordinateSpace k →L[ℝ] CoordinateSpace k)‖ ≤ c := by
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun w => ?_
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  rw [scaleCoord_apply, norm_mul, Real.norm_of_nonneg (scaleWeight_nonneg hc i)]
  exact mul_le_mul (scaleWeight_le hc hc1 i) (norm_le_pi_norm w i) (norm_nonneg _) hc

theorem norm_scaleCoord_apply_le {c : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1) (w : CoordinateSpace k) :
    ‖scaleCoord c w‖ ≤ ‖w‖ :=
  ((scaleCoord c).le_opNorm w).trans
    (mul_le_of_le_one_left (norm_nonneg w) ((norm_scaleCoord_le hc hc1).trans hc1))

theorem chart_rescaledPoint (s r : ℝ) (ζ z : Heis k) (w : CoordinateSpace k) :
    chart s (rescaledPoint r ζ w) z = chart s ζ z * coordinatePoint (scaleCoord (s⁻¹ * r) w) := by
  rw [rescaledPoint, chart_mul, dilation_dilation, dilation_coordinatePoint]

theorem continuous_mul_heis : Continuous fun q : Heis k × Heis k => q.1 * q.2 :=
  continuous_of_coord ((contDiff_coord_mul (k := k)).continuous.comp
    ((continuous_coord.comp continuous_fst).prodMk (continuous_coord.comp continuous_snd)))

theorem continuous_inv_heis : Continuous fun g : Heis k => g⁻¹ := by
  refine continuous_of_coord ?_
  have hx := continuous_x (k := k)
  have hy := continuous_y (k := k)
  have ht := continuous_t (k := k)
  show Continuous fun g : Heis k => (((-g.x, -g.y), -g.t) : CoordinateTriple k)
  fun_prop

theorem continuous_coordinatePoint : Continuous (coordinatePoint (k := k)) :=
  continuous_of_coord contDiff_coordinatePoint.continuous

def layerSupport (k : ℕ) : Set (Heis k) :=
  (fun q : Heis k × CoordinateSpace k => q.1 * (coordinatePoint q.2)⁻¹) ''
    ({u : Heis k | heisDist 1 u ≤ 1 / 8} ×ˢ Metric.closedBall (0 : CoordinateSpace k) 2)

theorem isCompact_layerSupport (hk : 0 < k) : IsCompact (layerSupport k) := by
  have : Fact (0 < k) := ⟨hk⟩
  have h1 : {u : Heis k | heisDist 1 u ≤ 1 / 8} = Metric.closedBall 1 (1 / 8) := by
    ext u
    rw [Set.mem_ofPred_eq, Metric.mem_closedBall, dist_eq_heisDist, heisDist_comm]
  rw [layerSupport, h1]
  exact ((isCompact_closedBall_one _).prod (isCompact_closedBall _ _)).image
    (continuous_mul_heis.comp (continuous_fst.prodMk
      (continuous_inv_heis.comp (continuous_coordinatePoint.comp continuous_snd))))

theorem measurableSet_layerSupport (hk : 0 < k) : MeasurableSet (layerSupport k) := by
  have : Fact (0 < k) := ⟨hk⟩
  exact (isCompact_layerSupport hk).isClosed.measurableSet

def layerKernelCoord (p : (Fin k → ℝ) × (Fin k → ℝ)) (q : CoordinateSpace k × CoordinateTriple k) :
    ℝ :=
  derivCoord p (coordEquiv k ((coordEquiv k).symm q.2 * coordinatePoint q.1))

theorem contDiff_layerKernelCoord (p : (Fin k → ℝ) × (Fin k → ℝ)) :
    ContDiff ℝ ∞ (layerKernelCoord (k := k) p) :=
  (contDiff_derivCoord_top p).comp (contDiff_coord_mul.comp
    (contDiff_snd.prodMk (contDiff_coordinatePoint.comp contDiff_fst)))

theorem layerKernelCoord_eq_zero (hk : 0 < k) (p : (Fin k → ℝ) × (Fin k → ℝ))
    {v : CoordinateSpace k} (hv : ‖v‖ ≤ 2) {A : CoordinateTriple k}
    (hA : (coordEquiv k).symm A ∉ layerSupport k) : layerKernelCoord p (v, A) = 0 := by
  by_contra hne
  have h1 : heisDist 1 ((coordEquiv k).symm A * coordinatePoint v) < 1 / 8 := by
    by_contra h2
    exact hne (by
      rw [layerKernelCoord, ← horizontalDeriv_bump_eq_derivCoord,
        horizontalDeriv_bump_eq_zero hk (not_lt.1 h2), zero_apply])
  refine hA ⟨((coordEquiv k).symm A * coordinatePoint v, v), ⟨h1.le, ?_⟩, ?_⟩
  · exact mem_closedBall_zero_iff.2 hv
  · exact mul_inv_cancel_right _ _

theorem norm_iteratedFDeriv_layerKernelCoord_le (hk : 0 < k) (p : (Fin k → ℝ) × (Fin k → ℝ))
    (m : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ (v : CoordinateSpace k) (A : CoordinateTriple k), ‖v‖ ≤ 1 →
      ‖iteratedFDeriv ℝ m (fun v' => layerKernelCoord p (v', A)) v‖ ≤
        M * (layerSupport k).indicator (fun _ => (1 : ℝ)) ((coordEquiv k).symm A) := by
  have hK : IsCompact (Metric.closedBall (0 : CoordinateSpace k) 1 ×ˢ
      (coordEquiv k '' layerSupport k)) :=
    (isCompact_closedBall _ _).prod ((isCompact_layerSupport hk).image continuous_coord)
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn
    ((contDiff_layerKernelCoord (k := k) p).continuous_iteratedFDeriv
      (natCast_le_infinity m)).continuousOn
  refine ⟨max M₀ 0, le_max_right _ _, fun v A hv => ?_⟩
  by_cases hA : (coordEquiv k).symm A ∈ layerSupport k
  · rw [Set.indicator_of_mem hA, mul_one,
      iteratedFDeriv_slice (contDiff_layerKernelCoord p) A m v]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    have h1 : ‖iteratedFDeriv ℝ m (layerKernelCoord p) (v, A)‖ ≤ M₀ :=
      hM₀ (v, A) ⟨mem_closedBall_zero_iff.2 hv, ⟨_, hA, (coordEquiv k).apply_symm_apply A⟩⟩
    calc ‖iteratedFDeriv ℝ m (layerKernelCoord p) (v, A)‖ *
          ∏ _j : Fin m, ‖ContinuousLinearMap.inl ℝ (CoordinateSpace k) (CoordinateTriple k)‖ ≤
          M₀ * ∏ _j : Fin m, (1 : ℝ) :=
          mul_le_mul h1 (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
            fun _ _ => ContinuousLinearMap.norm_inl_le_one ℝ _ _) (by positivity)
            ((norm_nonneg _).trans h1)
      _ ≤ max M₀ 0 := by simp
  · rw [Set.indicator_of_notMem hA, mul_zero, norm_le_zero_iff]
    refine iteratedFDeriv_eq_zero_of_eventually ?_ m
    filter_upwards [Metric.ball_mem_nhds v one_pos] with v' hv'
    refine layerKernelCoord_eq_zero hk p ?_ hA
    linarith [norm_sub_norm_le v' v, mem_ball_iff_norm.1 hv', hv]

end

end B0197
