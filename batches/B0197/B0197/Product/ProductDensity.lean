module

public import B0197.Product.FactorBounds
public import B0197.Calculus.ProductBound

@[expose] public section

namespace B0197

open Statements MeasureTheory Filter Topology
open scoped ContDiff

noncomputable section

variable {k : ℕ}

theorem exists_cutoff_deriv_bound (N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ i ≤ N,
    ∀ w : CoordinateSpace k, ‖w‖ ≤ 1 → ‖iteratedFDeriv ℝ i (cutoff k) w‖ ≤ C := by
  have h : ∀ i : ℕ, ∃ C : ℝ, ∀ w ∈ Metric.closedBall (0 : CoordinateSpace k) 1,
      ‖iteratedFDeriv ℝ i (cutoff k) w‖ ≤ C := fun i =>
    (isCompact_closedBall _ _).exists_bound_of_continuousOn
      ((contDiff_cutoff (k := k)).continuous_iteratedFDeriv (natCast_le_infinity i)).continuousOn
  choose C hC using h
  refine ⟨∑ i ∈ Finset.range (N + 1), max (C i) 0,
    Finset.sum_nonneg fun i _ => le_max_right _ _, fun i hi w hw => ?_⟩
  refine ((hC i w (mem_closedBall_zero_iff.2 hw)).trans (le_max_left (C i) 0)).trans ?_
  exact Finset.single_le_sum (f := fun i => max (C i) 0) (fun i _ => le_max_right _ _)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hi))

def derivOrder (k : ℕ) : ℕ := 2 * Fintype.card (CoordinateIndex k)

theorem abs_representationDensity_le (hk : 0 < k) (p : (Fin k → ℝ) × (Fin k → ℝ)) (m : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (j : ℤ) (b : Lp ℝ 2 (volume : Measure (Heis k)))
      (g : Fin m → Heis k → ℝ) (B : ℝ), 0 ≤ B →
      (∀ t ζ, ContDiff ℝ ∞ fun w => g t (rescaledPoint (scale j) ζ w)) →
      (∀ t ζ (w : CoordinateSpace k), ‖w‖ ≤ 1 → ∀ i ≤ derivOrder k,
        ‖iteratedFDeriv ℝ i (fun w => g t (rescaledPoint (scale j) ζ w)) w‖ ≤ B) →
      ∀ (z : Heis k) (w : CoordinateSpace k),
        |representationDensity (scale j) (fun x => layerComponent j p b x * ∏ t, g t x) (z, w)|
          ≤ K * B ^ m * ((scale j)⁻¹ ^ (k + 1) *
            ∫ u, (layerSupport k).indicator (fun _ => (1 : ℝ)) (chart (scale j) z u) * |b u|) := by
  obtain ⟨M, hM0, hM⟩ := norm_iteratedFDeriv_layerComponent_le_uniform hk p (derivOrder k)
  obtain ⟨Cc, hCc0, hCc⟩ := exists_cutoff_deriv_bound (k := k) (derivOrder k)
  refine ⟨productConstant m (derivOrder k) * (2 ^ derivOrder k * Cc * M),
    mul_nonneg (productConstant_nonneg _ _) (by positivity),
    fun j b g B hB0 hgs hgB z w => ?_⟩
  have hs := scale_pos j
  obtain ⟨G, hGdef⟩ : ∃ G : ℝ, G = (scale j)⁻¹ ^ (k + 1) *
      ∫ u, (layerSupport k).indicator (fun _ => (1 : ℝ)) (chart (scale j) z u) * |b u| :=
    ⟨_, rfl⟩
  rw [← hGdef]
  have hG0 : 0 ≤ G := by
    rw [hGdef]
    exact mul_nonneg (by positivity) (integral_nonneg fun u =>
      mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _) (abs_nonneg _))
  have hh := contDiff_layerComponent_rescaled hk j p b (scale j) z
  have hT : ContDiff ℝ ∞ fun w => layerComponent j p b (rescaledPoint (scale j) z w) *
      ∏ t, g t (rescaledPoint (scale j) z w) :=
    hh.mul (contDiff_prod fun t _ => hgs t z)
  have hRHS : 0 ≤ productConstant m (derivOrder k) * (2 ^ derivOrder k * Cc * M) * B ^ m * G :=
    mul_nonneg (mul_nonneg (mul_nonneg (productConstant_nonneg _ _) (by positivity))
      (pow_nonneg hB0 _)) hG0
  by_cases hw : ‖w‖ ≤ 1
  · have hloc : localProfile (scale j) (fun x => layerComponent j p b x * ∏ t, g t x) z =
        fun w => (cutoff k w * layerComponent j p b (rescaledPoint (scale j) z w)) *
          ∏ t, g t (rescaledPoint (scale j) z w) := by
      funext w
      simp only [localProfile, mul_assoc]
    have hd := abs_coordinateSecondDeriv_le (contDiff_localProfile (r := scale j)
      (g := fun x => layerComponent j p b x * ∏ t, g t x) (z := z) hT) w
    rw [hloc] at hd
    show |coordinateSecondDeriv (localProfile (scale j)
      (fun x => layerComponent j p b x * ∏ t, g t x) z) w| ≤ _
    rw [hloc]
    have hA : ∀ i ≤ derivOrder k, ‖iteratedFDeriv ℝ i
        (fun w => cutoff k w * layerComponent j p b (rescaledPoint (scale j) z w)) w‖ ≤
        2 ^ derivOrder k * Cc * (M * G) := by
      intro i hi
      refine (norm_iteratedFDeriv_mul_le contDiff_cutoff hh w (natCast_le_infinity i)).trans ?_
      calc ∑ i' ∈ Finset.range (i + 1), (i.choose i' : ℝ) *
            ‖iteratedFDeriv ℝ i' (cutoff k) w‖ *
            ‖iteratedFDeriv ℝ (i - i') (fun w =>
              layerComponent j p b (rescaledPoint (scale j) z w)) w‖ ≤
            ∑ i' ∈ Finset.range (i + 1), (i.choose i' : ℝ) * Cc * (M * G) := by
            refine Finset.sum_le_sum fun i' hi' => ?_
            have hi'i : i' ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi')
            have hMb := hM j z b w hw (i - i') ((Nat.sub_le i i').trans hi)
            rw [← hGdef] at hMb
            exact mul_le_mul (mul_le_mul_of_nonneg_left (hCc i' (hi'i.trans hi) w hw)
              (Nat.cast_nonneg _)) hMb
              (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hCc0)
        _ = (2 : ℝ) ^ i * Cc * (M * G) := by
            rw [← Finset.sum_mul, ← Finset.sum_mul]
            congr 2
            exact_mod_cast Nat.sum_range_choose i
        _ ≤ 2 ^ derivOrder k * Cc * (M * G) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (pow_le_pow_right₀ one_le_two hi) hCc0) (mul_nonneg hM0 hG0)
    have hP := norm_iteratedFDeriv_mul_prod_le (N := derivOrder k)
      (contDiff_cutoff.mul hh) (fun t => hgs t z) hA (fun t i hi => hgB t z w hw i hi)
    calc |coordinateSecondDeriv (fun w => cutoff k w *
          layerComponent j p b (rescaledPoint (scale j) z w) *
            ∏ t, g t (rescaledPoint (scale j) z w)) w|
          ≤ productConstant m (derivOrder k) * (2 ^ derivOrder k * Cc * (M * G)) * B ^ m :=
          hd.trans hP
      _ = productConstant m (derivOrder k) * (2 ^ derivOrder k * Cc * M) * B ^ m * G := by ring
  · have hw' : bumpRadius k < ‖w‖ :=
      (bumpRadius_lt_half.trans (by norm_num : (1 / 2 : ℝ) < 1)).trans (not_le.1 hw)
    have hg' : ContDiff ℝ ∞ fun w =>
        (fun x => layerComponent j p b x * ∏ t, g t x) (rescaledPoint (scale j) z w) := hT
    rw [representationDensity_eq_zero hg' hw', abs_zero]
    exact hRHS

end

end B0197
