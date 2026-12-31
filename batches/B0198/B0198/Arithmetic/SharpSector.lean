module

public import B0198.Arithmetic.SectorBoundary
public import B0198.Arithmetic.LatticeDiscrepancy
public import B0198.Arithmetic.PowerSaving
public import B0198.Arithmetic.RayLimit

public section

namespace B0198.Arithmetic

open NumberField mixedEmbedding fundamentalCone MeasureTheory NumberField.Units
open scoped Classical Pointwise

variable {K : Type*} [Field K] [NumberField K]

theorem sectorPoints_sharp (I : IntegralIdeal K) (b : 𝓞 K) (t : RealSigns K) :
    PowerSaving (Module.finrank ℚ K) (fun Y => (Nat.card (sectorPoints I b t Y) : ℝ))
      (volume.real (plusPart (normLeOne K)) /
        ZLattice.covolume (idealLattice K (FractionalIdeal.mk0 K I))) := by
  obtain ⟨C, hc, he⟩ := latticePoints_discrepancy volume
    (idealLattice K (FractionalIdeal.mk0 K I)) (signedSector_bounded t)
    (signedSector_measurable t) (signedSector_boundary_bound t)
  have hn : (0 : ℝ) < Module.finrank ℚ K := Nat.cast_pos.mpr Module.finrank_pos
  apply powerSaving_of_div
  refine ⟨C, hc, fun Y hy => ?_⟩
  let r := Y ^ (1 / (Module.finrank ℚ K : ℝ))
  have hr : 1 ≤ r := Real.one_le_rpow hy (by positivity)
  have hr' : r ^ Module.finrank ℚ K = Y := by
    rw [← Real.rpow_natCast]
    unfold r
    rw [one_div, Real.rpow_inv_rpow (one_pos.trans_le hy).le hn.ne']
  have hl := he (mixedEmbedding K b.val) r hr
  rw [← sectorPoints_card I b t (one_pos.trans_le hr), mixedEmbedding.finrank, hr',
    measureReal_def, signedSector_volume] at hl
  exact hl

theorem raySector_sharp {m : IntegralIdeal K} (L : IntegralIdeal K) (w : 𝓞 K)
    (u : UnitResidue m) :
    PowerSaving (Module.finrank ℚ K) (fun Y => (Nat.card (raySector L w Y u) : ℝ))
      (sectorCoefficient m) := by
  let b := w * (residueUnit u).val
  rw [sectorCoefficient, ← covolume_residue_lattice L m, div_div_eq_mul_div,
    mul_div_right_comm]
  exact (sectorPoints_sharp (m * L) b (signSet (mixedEmbedding K b.val))).scale
    (one_le_idealNorm L)

theorem rayCount_sharp (m J : IntegralIdeal K) (hj : IsCoprime J.val m.val) :
    PowerSaving (Module.finrank ℚ K) (rayCount m J (fun _ => True)) (rayCoefficient m) := by
  have := unitResidue_finite m
  let _ := Fintype.ofFinite (UnitResidue m)
  obtain ⟨L, hl, he⟩ := exists_inverse_class hj
  obtain ⟨w, _, hw⟩ := ClassGroup.mk0_eq_mk0_inv_iff.mp
    (eq_inv_iff_mul_eq_one.mpr he)
  rw [rayCoefficient, Nat.card_eq_fintype_card]
  exact (powerSaving_sum (fun u : UnitResidue m => raySector_sharp L w u)).div
    (Nat.cast_pos.mpr (torsionOrder_pos K)) fun Y hy =>
      rayCount_eq_sum hj hl hw (zero_le_one.trans hy)

end B0198.Arithmetic
