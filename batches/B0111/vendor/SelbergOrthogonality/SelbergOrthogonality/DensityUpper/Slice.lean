module

public import SelbergOrthogonality.DensityUpper.Detect
public import SelbergOrthogonality.DensityUpper.Decomp

@[expose] public section

noncomputable section
open Real Filter Set MeasureTheory
open scoped ENNReal
namespace Selberg

theorem slice_split {F A Mz : ℂ → ℂ} {P : ℕ → ℂ → ℂ} {J : ℕ} (hJ : 1 ≤ J) {e MB : ℝ}
    (he : 0 < e) (hMB : 0 < MB) {z : ℂ} (hM : ‖Mz z‖ ≤ MB)
    (hdec : A z * Mz z - 1 = ∑ j ∈ Finset.range J, P j z)
    (hz : e < ‖F z * Mz z - 1‖) :
    (e / (2 * MB)) ^ 2 ≤ ‖F z - A z‖ ^ 2 ∨
      ∃ j ∈ Finset.range J, (4 * J / e)⁻¹ < ‖P j z‖ := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  have h1' : ‖F z - A z‖ < e / (2 * MB) :=
    (pow_lt_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h1
  have hfirst : ‖(F z - A z) * Mz z‖ < e / 2 := by
    rw [norm_mul]
    calc ‖F z - A z‖ * ‖Mz z‖ ≤ ‖F z - A z‖ * MB := mul_le_mul_of_nonneg_left hM (norm_nonneg _)
      _ < e / (2 * MB) * MB := mul_lt_mul_of_pos_right h1' hMB
      _ = e / 2 := by field_simp
  have hsecond : ‖∑ j ∈ Finset.range J, P j z‖ ≤ e / 4 := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j ∈ Finset.range J, ‖P j z‖ ≤ ∑ j ∈ Finset.range J, (4 * J / e)⁻¹ :=
          Finset.sum_le_sum h2
      _ = e / 4 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ
          field_simp
  have e1 : F z * Mz z - 1 = (F z - A z) * Mz z + (A z * Mz z - 1) := by ring
  rw [e1, hdec] at hz
  have := (norm_add_le _ _).trans_lt (add_lt_add_of_lt_of_le hfirst hsecond) |>.trans_le'
    hz.le
  linarith

theorem slice_measure {F A Mz : ℂ → ℂ} {P : ℕ → ℂ → ℂ} {J : ℕ} (hJ : 1 ≤ J) {e MB : ℝ}
    (he : 0 < e) (hMB : 0 < MB) {v T I B₂ : ℝ} (hT : 0 < T) (hB₂ : 0 ≤ B₂)
    (hM : ∀ t : ℝ, ‖Mz (line v t)‖ ≤ MB)
    (hdec : ∀ t : ℝ, A (line v t) * Mz (line v t) - 1 = ∑ j ∈ Finset.range J, P j (line v t))
    (hcont : ContinuousOn (fun t : ℝ => ‖F (line v t) - A (line v t)‖ ^ 2) (Icc (T / 2) (4 * T)))
    (hI : ∫ t in (T / 2)..(4 * T), ‖F (line v t) - A (line v t)‖ ^ 2 ≤ I)
    (hB : ∀ j ∈ Finset.range J, volume {t : ℝ | t ∈ Icc (T / 2) (4 * T) ∧
      (4 * J / e)⁻¹ < ‖P j (line v t)‖} ≤ ENNReal.ofReal B₂) :
    volume {t : ℝ | t ∈ Ioc (T / 2) (4 * T) ∧ e < ‖F (line v t) * Mz (line v t) - 1‖} ≤
      ENNReal.ofReal (I / (e / (2 * MB)) ^ 2 + J * B₂) := by
  have hab : T / 2 ≤ 4 * T := by linarith
  have hI0 : 0 ≤ I := le_trans (intervalIntegral.integral_nonneg hab fun t _ => by positivity) hI
  have hsub : {t : ℝ | t ∈ Ioc (T / 2) (4 * T) ∧ e < ‖F (line v t) * Mz (line v t) - 1‖} ⊆
      {t : ℝ | t ∈ Ioc (T / 2) (4 * T) ∧ (e / (2 * MB)) ^ 2 ≤ ‖F (line v t) - A (line v t)‖ ^ 2} ∪
        ⋃ j ∈ Finset.range J, {t : ℝ | t ∈ Icc (T / 2) (4 * T) ∧
          (4 * J / e)⁻¹ < ‖P j (line v t)‖} := by
    intro t ⟨ht, hlt⟩
    rcases slice_split hJ he hMB (hM t) (hdec t) hlt with h | ⟨j, hj, hj'⟩
    · exact Or.inl ⟨ht, h⟩
    · refine Or.inr ?_
      simp only [mem_iUnion]
      exact ⟨j, hj, Ioc_subset_Icc_self ht, hj'⟩
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  have h1 := cheb (c := (e / (2 * MB)) ^ 2) hab (by positivity) hcont (fun t => by positivity) hI
  have h2 := (measure_biUnion_finset_le (Finset.range J) _).trans (Finset.sum_le_sum hB)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
  calc _ ≤ ENNReal.ofReal (I / (e / (2 * MB)) ^ 2) + (J : ℝ≥0∞) * ENNReal.ofReal B₂ :=
        add_le_add h1 h2
    _ = _ := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_natCast]

end Selberg
