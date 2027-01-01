module

public import B0198.Arithmetic.RayDecomposition

@[expose] public section

namespace B0198.Arithmetic

open NumberField InfinitePlace mixedEmbedding fundamentalCone MeasureTheory Filter
open scoped Classical Topology

variable {K : Type*} [Field K] [NumberField K]

theorem volume_real_plusPart_pos (K : Type*) [Field K] [NumberField K] :
    0 < volume.real (plusPart (normLeOne K)) := by
  have he (x : mixedSpace K) : x ∈ normLeOne K ↔ (fun w => ‖x.1 w‖, x.2) ∈ normLeOne K := by
    have hx : (fun w => ‖x.1 w‖, x.2) = negAt (signSet x) x := by
      ext w
      · exact (negAt_signSet_apply_isReal x w).symm
      · rfl
    rw [hx, mem_normLeOne, mem_normLeOne, norm_negAt]
    exact and_congr_left fun _ =>
      ⟨fun h => mem_of_normAtPlace_eq h (fun _ => normAtPlace_negAt _ _ _),
       fun h => mem_of_normAtPlace_eq h (fun _ => (normAtPlace_negAt _ _ _).symm)⟩
  have hf : 0 < volume.real (normLeOne K) := by
    rw [measureReal_def, volume_normLeOne, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.coe_toReal,
      NNReal.coe_real_pi, ENNReal.toReal_ofReal (Units.regulator_pos K).le]
    exact mul_pos (mul_pos (by positivity) (by positivity)) (Units.regulator_pos K)
  rw [measureReal_def, volume_eq_two_pow_mul_volume_plusPart he (measurableSet_normLeOne K),
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat] at hf
  exact pos_of_mul_pos_right hf (by positivity)

noncomputable def sectorCoefficient (m : IntegralIdeal K) : ℝ :=
  volume.real (plusPart (normLeOne K)) /
    (idealNorm m * (2⁻¹ : ℝ) ^ nrComplexPlaces K * Real.sqrt (absoluteDiscriminant K))

theorem sectorCoefficient_pos (m : IntegralIdeal K) : 0 < sectorCoefficient m := by
  apply div_pos (volume_real_plusPart_pos K)
  rw [← covolume_residue_lattice (1 : IntegralIdeal K) m]
  exact div_pos (ZLattice.covolume_pos _ _) (idealNorm_pos _)

theorem raySector_limit {m : IntegralIdeal K} (L : IntegralIdeal K) (w : 𝓞 K)
    (u : UnitResidue m) :
    Tendsto (fun Y : ℝ => (Nat.card (raySector L w Y u) : ℝ) / Y)
      atTop (𝓝 (sectorCoefficient m)) := by
  let b := w * (residueUnit u).val
  have h := (sectorPoints_limit (m * L) b (signSet (mixedEmbedding K b.val))).comp
    (tendsto_id.atTop_mul_const' (idealNorm_pos L))
  rw [sectorCoefficient, ← covolume_residue_lattice L m, div_div_eq_mul_div,
    mul_div_right_comm]
  apply (h.mul_const (idealNorm L)).congr'
  filter_upwards with Y
  rw [Function.comp_apply, id_eq, div_mul_eq_div_div, div_mul_cancel₀ _ (idealNorm_pos L).ne']
  rfl

end B0198.Arithmetic
