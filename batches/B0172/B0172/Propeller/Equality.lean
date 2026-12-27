module

public import B0172.Propeller.Optimality
public import B0172.Propeller.CaseReduction
public import B0172.Propeller.Gram
public import B0172.Gaussian.MomentBound
public import OAI.Probability.GaussianPropeller.FourCells

@[expose] public section

namespace B0172

open MeasureTheory ProbabilityTheory Real Set
open scoped RealInnerProductSpace
open OAI.GaussianPropeller.Reduction (NondegenerateOptimal minimal_universal_loss
  minimal_loss_constraint minimal_cap_three normalized_tuple_pair four_incompatibility
  active_probability_mem)
open OAI.GaussianPropeller.ProbabilityBounds (linear_quadratic_of_loss)

variable {d c : ℕ}

theorem nondegenerateOptimal_of_maximal [NeZero c] {B : Fin c → Set (EuclideanSpace ℝ (Fin d))}
    (hB : IsPartition B) (hnn : ∀ i, stdGaussian (EuclideanSpace ℝ (Fin d)) (B i) ≠ 0)
    (hmax : ∀ B' : Fin c → Set (EuclideanSpace ℝ (Fin d)), IsPartition B' →
      ∑ m, ‖moment (B' m)‖ ^ 2 ≤ ∑ m, ‖moment (B m)‖ ^ 2)
    (hF : 0 < ∑ m, ‖moment (B m)‖ ^ 2) : NondegenerateOptimal B :=
  ⟨⟨hB, fun B' hB' ↦ hmax B' hB'⟩,
    fun _ _ hij _ _ ↦ (inner_moment_neg_of_maximal hB hmax hF hij (hnn _) (hnn _)).ne⟩

theorem norm_moment_div_le {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B) {F : ℝ}
    (hF : 9 / (8 * π) ≤ F) : ‖moment B‖ / √F ≤ 2 / 3 := by
  have hF0 : 0 < F := lt_of_lt_of_le (by positivity) hF
  have h := sq_norm_moment_le hB hF
  rw [div_le_iff₀ (sqrt_pos.2 hF0)]
  nlinarith [sq_sqrt hF0.le, sqrt_nonneg F, norm_nonneg (moment B)]

theorem linear_lt_measure_of_maximal (hc : 2 ≤ c) {B : Fin c → Set (EuclideanSpace ℝ (Fin d))}
    (hB : IsPartition B) (hnn : ∀ i, stdGaussian (EuclideanSpace ℝ (Fin d)) (B i) ≠ 0)
    (hmax : ∀ B' : Fin c → Set (EuclideanSpace ℝ (Fin d)), IsPartition B' →
      ∑ m, ‖moment (B' m)‖ ^ 2 ≤ ∑ m, ‖moment (B m)‖ ^ 2)
    (hF : 9 / (8 * π) ≤ ∑ m, ‖moment (B m)‖ ^ 2) (i : Fin c) :
    0.415 * (‖moment (B i)‖ / √(∑ m, ‖moment (B m)‖ ^ 2)) +
      0.15 * (‖moment (B i)‖ / √(∑ m, ‖moment (B m)‖ ^ 2)) ^ 2 <
        (stdGaussian (EuclideanSpace ℝ (Fin d))).real (B i) := by
  have : NeZero c := ⟨by omega⟩
  have hF0 : 0 < ∑ m, ‖moment (B m)‖ ^ 2 := lt_of_lt_of_le (by positivity) hF
  have hA := nondegenerateOptimal_of_maximal hB hnn hmax hF0
  obtain ⟨x, hx, hp, hl⟩ := minimal_universal_loss hc hA hF hnn i
  have hz := moment_ne_zero_of_maximal hB hmax hF0 (hnn i)
  have hr : 0 < ‖moment (B i)‖ / √(∑ m, ‖moment (B m)‖ ^ 2) :=
    div_pos (norm_pos_iff.2 hz) (sqrt_pos.2 hF0)
  have h := linear_quadratic_of_loss hr (norm_moment_div_le (hB.1 i) hF) hx hl
  rwa [hp] at h

theorem linear_le_measure_of_maximal (hc : 2 ≤ c) {B : Fin c → Set (EuclideanSpace ℝ (Fin d))}
    (hB : IsPartition B) (hnn : ∀ i, stdGaussian (EuclideanSpace ℝ (Fin d)) (B i) ≠ 0)
    (hmax : ∀ B' : Fin c → Set (EuclideanSpace ℝ (Fin d)), IsPartition B' →
      ∑ m, ‖moment (B' m)‖ ^ 2 ≤ ∑ m, ‖moment (B m)‖ ^ 2)
    (hF : 9 / (8 * π) ≤ ∑ m, ‖moment (B m)‖ ^ 2) (i : Fin c) :
    415 / 1000 * (‖moment (B i)‖ / √(∑ m, ‖moment (B m)‖ ^ 2)) +
      15 / 100 * (‖moment (B i)‖ / √(∑ m, ‖moment (B m)‖ ^ 2)) ^ 2 ≤
        (stdGaussian (EuclideanSpace ℝ (Fin d))).real (B i) := by
  have key : ∀ r P : ℝ, 0.415 * r + 0.15 * r ^ 2 < P → 415 / 1000 * r + 15 / 100 * r ^ 2 ≤ P :=
    fun r P h ↦ by norm_num at h ⊢; linarith
  exact key _ _ (linear_lt_measure_of_maximal hc hB hnn hmax hF i)

theorem sum_norm_sq_lt_of_four_cells (B : Fin 4 → Set (EuclideanSpace ℝ (Fin 3)))
    (hB : IsPartition B) (hnn : ∀ i, stdGaussian (EuclideanSpace ℝ (Fin 3)) (B i) ≠ 0)
    (hmax : ∀ B' : Fin 4 → Set (EuclideanSpace ℝ (Fin 3)), IsPartition B' →
      ∑ m, ‖moment (B' m)‖ ^ 2 ≤ ∑ m, ‖moment (B m)‖ ^ 2) :
    ∑ m, ‖moment (B m)‖ ^ 2 < 9 / (8 * π) := by
  by_contra hlt
  have hF : 9 / (8 * π) ≤ ∑ m, ‖moment (B m)‖ ^ 2 := not_lt.1 hlt
  set F := ∑ m, ‖moment (B m)‖ ^ 2 with hFdef
  have hF0 : 0 < F := lt_of_lt_of_le (by positivity) hF
  have hA := nondegenerateOptimal_of_maximal hB hnn hmax hF0
  have hs : 0 < (√F)⁻¹ := inv_pos.2 (sqrt_pos.2 hF0)
  let v : Fin 4 → EuclideanSpace ℝ (Fin 3) := fun j ↦ (√F)⁻¹ • moment (B j)
  let σ := Tuple.sort fun j ↦ -‖v j‖
  have hr : ∀ j, ‖v j‖ = ‖moment (B j)‖ / √F := fun j ↦ by
    simp only [v, norm_smul, norm_eq_abs, abs_of_pos hs]
    ring
  refine four_incompatibility (fun j ↦ v (σ j)) (fun j ↦ (stdGaussian _).real (B (σ j)))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [Equiv.sum_comp σ v]
    simp only [v, ← Finset.smul_sum, sum_moment hB, smul_zero]
  · rw [Equiv.sum_comp σ fun j ↦ ‖v j‖ ^ 2]
    simp_rw [hr, div_pow, sq_sqrt hF0.le]
    rw [← Finset.sum_div, ← hFdef, div_self hF0.ne']
  · exact fun j ↦ smul_ne_zero hs.ne' (moment_ne_zero_of_maximal hB hmax hF0 (hnn (σ j)))
  · exact fun i j hij ↦ neg_le_neg_iff.1 (Tuple.monotone_sort (fun j ↦ -‖v j‖) hij)
  · intro i j hij
    simp only [v, real_inner_smul_left, real_inner_smul_right]
    exact mul_neg_of_pos_of_neg hs (mul_neg_of_pos_of_neg hs
      (inner_moment_neg_of_maximal hB hmax hF0 (σ.injective.ne hij) (hnn _) (hnn _)))
  · exact fun j ↦ (hr (σ j)).trans_le (norm_moment_div_le (hB.1 _) hF)
  · rw [Equiv.sum_comp σ fun j ↦ (stdGaussian (EuclideanSpace ℝ (Fin 3))).real (B j)]
    exact sum_measureReal_eq_one hB
  · exact fun j ↦ (active_probability_mem (by norm_num) hA hF0 (hnn (σ j))).2
  · intro j
    rw [hr]
    exact minimal_cap_three hA hF hnn (σ j)
  · intro j
    rw [hr]
    exact (linear_lt_measure_of_maximal (by norm_num) hB hnn hmax hF (σ j)).le
  · intro j
    rw [hr]
    obtain ⟨x, hx, hpx, hl⟩ := minimal_loss_constraint (by norm_num) hA hF hnn (σ j)
    refine ⟨x, hx, hpx, le_trans ?_ hl⟩
    norm_num only [Nat.cast_ofNat] at hl ⊢
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hF (sq_nonneg _))
      (by positivity)
  · exact fun i j l hij hil ↦
      normalized_tuple_pair hA hF hnn (σ.injective.ne hij) (σ.injective.ne hil)

theorem propeller_equality : PropellerEquality :=
  propellerEquality_of_four_of_lower_bound sum_norm_sq_lt_of_four_cells
    fun _ _ _ hc B hB hnn hmax hF i ↦
      linear_le_measure_of_maximal (by omega) hB hnn hmax hF i

end B0172
