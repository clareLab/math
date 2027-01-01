module

public import B0198.Arithmetic.IntegerSector

@[expose] public section

namespace B0198.Arithmetic

open NumberField mixedEmbedding fundamentalCone MeasureTheory
open scoped Classical Pointwise

variable {K : Type*} [Field K] [NumberField K]

noncomputable def sectorVolumeRatio (K : Type*) [Field K] [NumberField K] : ℝ :=
  volume.real (plusPart (normLeOne K)) / ZLattice.covolume (integerLattice K)

theorem sectorVolumeRatio_pos (K : Type*) [Field K] [NumberField K] :
    0 < sectorVolumeRatio K :=
  div_pos (volume_real_plusPart_pos K) (ZLattice.covolume_pos _ _)

theorem integerLattice_discrepancy (K : Type*) [Field K] [NumberField K] :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : RealSigns K) (a : mixedSpace K) (r : ℝ), 1 ≤ r →
      |(Nat.card (latticePoints (integerLattice K) a (r • signedSector t)) : ℝ) /
        r ^ Module.finrank ℚ K - sectorVolumeRatio K| ≤ C / r * sectorVolumeRatio K := by
  have he (t : RealSigns K) := latticePoints_discrepancy volume (integerLattice K)
    (signedSector_bounded t) (signedSector_measurable t) (signedSector_boundary_bound t)
  choose C hp hc using he
  let D := (∑ t, C t) + 1
  have hd : 0 < D := add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun t _ => (hp t).le) one_pos
  have hv := sectorVolumeRatio_pos K
  refine ⟨D / sectorVolumeRatio K, div_pos hd hv, fun t a r hr => ?_⟩
  have h := hc t a r hr
  rw [mixedEmbedding.finrank, measureReal_def, signedSector_volume, ← measureReal_def] at h
  rw [div_right_comm, div_mul_cancel₀ _ hv.ne']
  have hl := Finset.single_le_sum (f := C) (fun i _ => (hp i).le) (Finset.mem_univ t)
  exact h.trans (div_le_div_of_nonneg_right (hl.trans (le_add_of_nonneg_right zero_le_one))
    (zero_le_one.trans hr))

noncomputable def generatorCoefficient (m L : IntegralIdeal K) : ℝ :=
  sectorVolumeRatio K * (idealNorm L / idealNorm (m * L) ^ Module.finrank ℚ K)

theorem generatorCoefficient_pos (m L : IntegralIdeal K) : 0 < generatorCoefficient m L :=
  mul_pos (sectorVolumeRatio_pos K) (div_pos (idealNorm_pos _) (pow_pos (idealNorm_pos _) _))

theorem generatorSector_discrepancy (K : Type*) [Field K] [NumberField K] :
    ∃ C : ℝ, 0 < C ∧ ∀ (m J L : IntegralIdeal K) (u : generatorResidues m J L)
      (Y : ℝ), 1 ≤ Y → idealNorm (m * L) ≤ Y ^ (1 / (Module.finrank ℚ K : ℝ)) →
      |(Nat.card (generatorSector u Y) : ℝ) / Y - generatorCoefficient m L| ≤
        C * idealNorm (m * L) / Y ^ (1 / (Module.finrank ℚ K : ℝ)) *
          generatorCoefficient m L := by
  obtain ⟨C, hc, h⟩ := integerLattice_discrepancy K
  refine ⟨C, hc, fun m J L u Y hy hm => ?_⟩
  let n := Module.finrank ℚ K
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr Module.finrank_pos
  let R := Y ^ (1 / (n : ℝ))
  let r := (Y * idealNorm L) ^ (1 / (n : ℝ))
  let M := idealNorm (m * L)
  have hM : 0 < M := idealNorm_pos _
  have hl := idealNorm_pos L
  have hY := one_pos.trans_le hy
  have hR : 0 < R := by unfold R; positivity
  have hr : R ≤ r := Real.rpow_le_rpow hY.le
    (le_mul_of_one_le_right hY.le (one_le_idealNorm L)) (by positivity)
  have hr' := hR.trans_le hr
  have hd : 1 ≤ r / M := (one_le_div hM).mpr (hm.trans hr)
  have he : r ^ n = Y * idealNorm L := by
    unfold r
    rw [← Real.rpow_natCast, one_div, Real.rpow_inv_rpow (mul_pos hY hl).le hn.ne']
  have hh := h u.val.2 (M⁻¹ • mixedEmbedding K (generatorLift u).val) _ hd
  rw [← integerSector_card (m * L) (generatorLift u) u.val.2 hr', div_pow, he] at hh
  let B := idealNorm L / M ^ n
  have hb : 0 < B := div_pos hl (pow_pos hM _)
  have ha (x : ℝ) :
      |x / Y - generatorCoefficient m L| =
        |x / (Y * idealNorm L / M ^ n) - sectorVolumeRatio K| * B := by
    rw [← abs_of_pos hb, ← abs_mul, sub_mul]
    apply congrArg abs
    apply congrArg (· - generatorCoefficient m L)
    unfold B
    field_simp
  rw [ha]
  refine (mul_le_mul_of_nonneg_right hh hb.le).trans ?_
  rw [div_div_eq_mul_div, mul_assoc (C * M / r)]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (mul_pos hc hM).le hR hr)
    (generatorCoefficient_pos m L).le

end B0198.Arithmetic
