module

public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

namespace B0206.Polynomial

open Finset Filter Topology Set MeasureTheory Interval
open scoped ContDiff Nat

variable {E F X V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V]
  [NormedSpace ℝ V]

theorem iteratedFDeriv_comp_add_continuousLinearMap {f : F → V} (hf : ContDiff ℝ ∞ f) (a : F)
    (L : E →L[ℝ] F) (m : ℕ) (y : E) :
    iteratedFDeriv ℝ m (fun y => f (a + L y)) y =
      (iteratedFDeriv ℝ m f (a + L y)).compContinuousLinearMap (fun _ => L) := by
  have h : (fun y => f (a + L y)) = (fun z => f (a + z)) ∘ L := rfl
  have hc : ContDiff ℝ ∞ (fun z => f (a + z)) := hf.comp (contDiff_const.add contDiff_id)
  rw [h, L.iteratedFDeriv_comp_right hc y (by exact_mod_cast le_top),
    iteratedFDeriv_comp_add_left]

theorem iteratedFDeriv_slice_right {f : X × E → V} (hf : ContDiff ℝ ∞ f) (x : X) (m : ℕ)
    (y : E) : iteratedFDeriv ℝ m (fun y => f (x, y)) y =
      (iteratedFDeriv ℝ m f (x, y)).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inr ℝ X E) := by
  have h := iteratedFDeriv_comp_add_continuousLinearMap hf (x, 0)
    (ContinuousLinearMap.inr ℝ X E) m y
  simpa using h

theorem iteratedFDeriv_slice_left {f : E × X → V} (hf : ContDiff ℝ ∞ f) (x : X) (m : ℕ)
    (y : E) : iteratedFDeriv ℝ m (fun y => f (y, x)) y =
      (iteratedFDeriv ℝ m f (y, x)).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inl ℝ E X) := by
  have h := iteratedFDeriv_comp_add_continuousLinearMap hf (0, x)
    (ContinuousLinearMap.inl ℝ E X) m y
  simpa using h

theorem continuous_iteratedFDeriv_slice_right {f : X × E → V} (hf : ContDiff ℝ ∞ f) (m : ℕ)
    {g : X → E} (hg : Continuous g) :
    Continuous fun x => iteratedFDeriv ℝ m (fun y => f (x, y)) (g x) := by
  simp only [iteratedFDeriv_slice_right hf]
  exact (ContinuousMultilinearMap.compContinuousLinearMapL
    (fun _ : Fin m => ContinuousLinearMap.inr ℝ X E)).continuous.comp
    ((hf.continuous_iteratedFDeriv (by exact_mod_cast le_top)).comp
      (continuous_id.prodMk hg))

theorem contDiff_iteratedFDeriv_slice_right {f : X × E → V} (hf : ContDiff ℝ ∞ f) (m : ℕ)
    {g : X → E} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun x => iteratedFDeriv ℝ m (fun y => f (x, y)) (g x) := by
  simp only [iteratedFDeriv_slice_right hf]
  exact (ContinuousMultilinearMap.compContinuousLinearMapL
    (fun _ : Fin m => ContinuousLinearMap.inr ℝ X E)).contDiff.comp
    ((hf.iteratedFDeriv_right (m := ∞) (i := m) (by simp)).comp (contDiff_id.prodMk hg))

theorem exists_norm_sub_sum_iteratedFDeriv_le [FiniteDimensional ℝ E] [CompleteSpace V]
    {f : E → V} (hf : ContDiff ℝ ∞ f) (n : ℕ) : ∃ C : ℝ, ∀ x : E, ‖x‖ ≤ 1 →
      ‖f x - ∑ k ∈ range (n + 1), (k ! : ℝ)⁻¹ • iteratedFDeriv ℝ k f 0 (fun _ => x)‖ ≤
        C * ‖x‖ ^ (n + 1) := by
  have hcont : Continuous (iteratedFDeriv ℝ (n + 1) f) :=
    hf.continuous_iteratedFDeriv (by exact_mod_cast le_top)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨(n ! : ℝ)⁻¹ * M, fun x hx => ?_⟩
  have hT := map_add_eq_sum_add_integral_iteratedFDeriv (f := f) (x := 0) (y := x) (n := n)
    fun t _ => hf.contDiffAt.of_le (by exact_mod_cast le_top)
  rw [zero_add] at hT
  rw [hT, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
    mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hb : ∀ t ∈ Ι (0 : ℝ) 1, ‖(1 - t) ^ n • iteratedFDeriv ℝ (n + 1) f (0 + t • x)
      (fun _ => x)‖ ≤ M * ‖x‖ ^ (n + 1) := by
    intro t ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    have h1 : ‖(1 - t) ^ n‖ ≤ 1 := by
      rw [norm_pow, Real.norm_eq_abs, abs_of_nonneg (by linarith [ht.2])]
      exact pow_le_one₀ (by linarith [ht.2]) (by linarith [ht.1])
    have h2 : 0 + t • x ∈ Metric.closedBall (0 : E) 1 := by
      rw [zero_add, Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos ht.1]
      nlinarith [norm_nonneg x, ht.2]
    have h3 : ‖iteratedFDeriv ℝ (n + 1) f (0 + t • x) (fun _ => x)‖ ≤ M * ‖x‖ ^ (n + 1) := by
      refine ((iteratedFDeriv ℝ (n + 1) f (0 + t • x)).le_opNorm _).trans ?_
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact mul_le_mul_of_nonneg_right (hM _ h2) (by positivity)
    rw [norm_smul]
    calc ‖(1 - t) ^ n‖ * ‖iteratedFDeriv ℝ (n + 1) f (0 + t • x) fun _ => x‖
        ≤ 1 * (M * ‖x‖ ^ (n + 1)) := mul_le_mul h1 h3 (norm_nonneg _) zero_le_one
      _ = M * ‖x‖ ^ (n + 1) := one_mul _
  have := intervalIntegral.norm_integral_le_of_norm_le_const hb
  simpa using this

theorem contDiff_intervalIntegral {X V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ X] [CompleteSpace V]
    {f : ℝ × X → V} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ fun x => ∫ u in (0 : ℝ)..1, f (u, x) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing V with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x u => f (u, x)) (hf.continuous.comp continuous_swap) 0 1
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_hasFDerivAt]
    set f' : ℝ × X → X →L[ℝ] V := fun p => (fderiv ℝ f p).comp (ContinuousLinearMap.inr ℝ ℝ X)
    have hf' : ContDiff ℝ ∞ f' :=
      (hf.fderiv_right (m := ∞) (by simp)).clm_comp contDiff_const
    refine ⟨fun x => ∫ u in (0 : ℝ)..1, f' (u, x), ih hf', fun x₀ => ?_⟩
    obtain ⟨M, hM⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
      (isCompact_closedBall x₀ 1)).exists_bound_of_continuousOn hf'.continuous.continuousOn
    refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ)
      (μ := volume) (F := fun x u => f (u, x)) (F' := fun x u => f' (u, x)) (bound := fun _ => M)
      (Metric.closedBall_mem_nhds x₀ one_pos) ?_ ?_ ?_ ?_ intervalIntegrable_const ?_
    · exact Filter.Eventually.of_forall fun x =>
        (hf.continuous.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
    · exact (hf.continuous.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
    · exact (hf'.continuous.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun t ht x hx => hM (t, x) ⟨?_, hx⟩
      rw [Set.uIoc_of_le zero_le_one] at ht
      exact ⟨ht.1.le, ht.2⟩
    · refine Filter.Eventually.of_forall fun t _ x _ => ?_
      have hd : HasFDerivAt f (fderiv ℝ f (t, x)) (t, x) :=
        (hf.differentiable (by simp)).differentiableAt.hasFDerivAt
      exact hd.comp x (hasFDerivAt_prodMk_right t x)

end B0206.Polynomial
