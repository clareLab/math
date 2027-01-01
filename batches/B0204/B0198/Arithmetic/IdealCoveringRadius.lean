module

public import B0198.Arithmetic.IdealDilation

public section

namespace B0198.Arithmetic

open Module MeasureTheory Metric NumberField InfinitePlace mixedEmbedding
open scoped Classical

variable {K : Type*} [Field K] [NumberField K]
variable (m I : IntegralIdeal K) (d : InfinitePlace K → ℝ) (hd : ∀ w, 0 < d w)
variable (hu : ∏ w, d w ^ mult w = (idealNorm I)⁻¹)

include hu in
theorem dilatedLattice_covolume :
    ZLattice.covolume (dilatedLattice (m * I) d hd) volume =
      idealNorm m * (2⁻¹ : ℝ) ^ nrComplexPlaces K * Real.sqrt (absoluteDiscriminant K) := by
  rw [covolume_dilatedLattice, hu, ← div_eq_inv_mul, covolume_residue_lattice]

include hu in
theorem dilatedLattice_minimum (w : dilatedLattice (m * I) d hd) (h : ‖w.val‖ < 1) : w = 0 := by
  by_contra hn
  let e := placeDilation d hd
  have he : e.symm w.val ≠ 0 := by
    intro he
    apply hn
    apply Subtype.ext
    exact e.symm.injective (he.trans (map_zero _).symm)
  have hl := idealLattice_norm (m * I) (e.symm w.val) w.property he
  rw [idealNorm_mul] at hl
  have ht := placeDilation_norm d hd (e.symm w.val)
  rw [hu, show placeDilation d hd = e from rfl, e.apply_symm_apply] at ht
  have hm := mixed_norm_le_one h
  rw [ht, ← div_eq_inv_mul, div_lt_iff₀ (idealNorm_pos I), one_mul] at hm
  exact hm.not_ge ((le_mul_of_one_le_left (idealNorm_pos I).le (one_le_idealNorm m)).trans hl)

theorem mixed_ball_half (K : Type*) [Field K] [NumberField K] :
    1 ≤ volume.real (ball (0 : mixedSpace K) (1/2)) * 2 ^ finrank ℚ K := by
  rw [measureReal_def, Measure.addHaar_ball_of_pos _ _ (by norm_num : (0:ℝ) < 1/2),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← measureReal_def,
    mixed_ball_one, mixedEmbedding.finrank, one_div, inv_pow, mul_comm _ (convexBodyLTFactor K : ℝ),
    mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
  exact_mod_cast one_le_convexBodyLTFactor K

include hu in
theorem idealCoveringRadius (x : mixedSpace K) :
    ∃ w : dilatedLattice (m * I) d hd,
      ‖x - w.val‖ ≤ 2 ^ finrank ℚ K * idealNorm m * Real.sqrt (absoluteDiscriminant K) := by
  obtain ⟨w, hw⟩ := lattice_covering _ volume (dilatedLattice_minimum m I d hd hu) x
  rw [dilatedLattice_covolume m I d hd hu] at hw
  refine ⟨w, ?_⟩
  have hh := mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ (2 : ℝ) ^ finrank ℚ K)
  rw [mul_assoc ‖x - w.val‖] at hh
  refine (le_mul_of_one_le_right (norm_nonneg _) (mixed_ball_half K)).trans (hh.trans ?_)
  rw [mul_comm _ ((2 : ℝ) ^ finrank ℚ K), ← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (mul_nonneg (by positivity) (idealNorm_pos m).le)
      (pow_le_one₀ (by norm_num) (by norm_num))) (Real.sqrt_nonneg _)

end B0198.Arithmetic
