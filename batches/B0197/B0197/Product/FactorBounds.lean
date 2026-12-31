module

public import B0197.Product.PartialSumSup
public import B0197.Calculus.ParametricMixed

@[expose] public section

namespace B0197

open Statements MeasureTheory Filter Topology
open scoped ContDiff

noncomputable section

variable {k : ℕ}

theorem norm_iteratedFDeriv_partialComponent_le' (hk : 0 < k) (p : (Fin k → ℝ) × (Fin k → ℝ))
    (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ a : Test k, a ∈ testBall k →
      ∀ (j j' : ℤ) (ζ : Heis k) (w : CoordinateSpace k), j ≤ j' → ‖w‖ ≤ 1 →
      ‖iteratedFDeriv ℝ m (fun w => partialComponent a p j (rescaledPoint (scale j') ζ w)) w‖ ≤
        C := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · obtain ⟨C, hC0, hC⟩ := abs_partialComponent_le hk p
    refine ⟨C, hC0, fun a ha j j' ζ w _ _ => ?_⟩
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    exact hC a ha j _
  · obtain ⟨C, hC0, hC⟩ := norm_iteratedFDeriv_partialComponent_le hk p (m := m) hm
    exact ⟨C, hC0, fun a ha j j' ζ w hjj hw =>
      hC a (norm_le_one_of_mem_testBall hk ha) j j' ζ w hjj hw⟩

theorem norm_iteratedFDeriv_partialComponent_le_uniform (hk : 0 < k)
    (p : (Fin k → ℝ) × (Fin k → ℝ)) (N : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ a : Test k, a ∈ testBall k →
      ∀ (j j' : ℤ) (ζ : Heis k) (w : CoordinateSpace k), j ≤ j' → ‖w‖ ≤ 1 → ∀ m ≤ N,
      ‖iteratedFDeriv ℝ m (fun w => partialComponent a p j (rescaledPoint (scale j') ζ w)) w‖ ≤
        C := by
  choose C hC0 hC using fun m => norm_iteratedFDeriv_partialComponent_le' hk p m
  refine ⟨1 + ∑ m ∈ Finset.range (N + 1), C m,
    le_add_of_nonneg_right (Finset.sum_nonneg fun m _ => hC0 m),
    fun a ha j j' ζ w hjj hw m hm => (hC m a ha j j' ζ w hjj hw).trans ?_⟩
  have h := Finset.single_le_sum (f := C) (fun m _ => hC0 m)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hm))
  linarith

theorem norm_iteratedFDeriv_layerComponent_le_uniform (hk : 0 < k)
    (p : (Fin k → ℝ) × (Fin k → ℝ)) (N : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ (i : ℤ) (ζ : Heis k)
      (b : Lp ℝ 2 (volume : Measure (Heis k))) (w : CoordinateSpace k), ‖w‖ ≤ 1 → ∀ m ≤ N,
      ‖iteratedFDeriv ℝ m (fun w => layerComponent i p b (rescaledPoint (scale i) ζ w)) w‖ ≤
        M * ((scale i)⁻¹ ^ (k + 1) *
          ∫ z, (layerSupport k).indicator (fun _ => (1 : ℝ)) (chart (scale i) ζ z) * |b z|) := by
  choose M hM0 hM using fun m => norm_iteratedFDeriv_layerComponent_le hk p m
  refine ⟨∑ m ∈ Finset.range (N + 1), M m, Finset.sum_nonneg fun m _ => hM0 m,
    fun i ζ b w hw m hm => ?_⟩
  have hs := scale_pos i
  have h := hM m i (scale i) ζ b w hs le_rfl hw
  rw [inv_mul_cancel₀ hs.ne', one_pow, one_mul] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ ?_)
  · exact Finset.single_le_sum (f := M) (fun m _ => hM0 m)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hm))
  · exact mul_nonneg (by positivity) (integral_nonneg fun z =>
      mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _) (abs_nonneg _))

end

end B0197
