module

public import B0198.Arithmetic.IdealCoveringRadius
public import B0198.Arithmetic.SharpLatticeSum
public import B0198.Arithmetic.SmoothLatticeSum

@[expose] public section

namespace B0198.Arithmetic

open Module MeasureTheory Metric NumberField InfinitePlace mixedEmbedding
open scoped Classical ContDiff

variable {K : Type*} [Field K] [NumberField K]

noncomputable def residueCovolume (m : IntegralIdeal K) : ℝ :=
  idealNorm m * (2⁻¹ : ℝ) ^ nrComplexPlaces K * Real.sqrt (absoluteDiscriminant K)

noncomputable def residueRadius (m : IntegralIdeal K) : ℝ :=
  2 ^ finrank ℚ K * idealNorm m * Real.sqrt (absoluteDiscriminant K)

theorem residueRadius_pos (m : IntegralIdeal K) : 0 < residueRadius m := by
  have hp : 0 < absoluteDiscriminant K := abs_pos.mpr
    (by exact_mod_cast NumberField.discr_ne_zero K)
  unfold residueRadius
  have := idealNorm_pos m
  positivity

theorem mem_dilatedLattice (I : IntegralIdeal K) (d : InfinitePlace K → ℝ)
    (hd : ∀ w, 0 < d w) (x : mixedSpace K) :
    x ∈ dilatedLattice I d hd ↔
      ∃ z : 𝓞 K, z ∈ I.val ∧ placeDilation d hd (mixedEmbedding K z.val) = x := by
  change (placeDilation d hd).symm x ∈ idealLattice K (FractionalIdeal.mk0 K I) ↔ _
  rw [mem_integral_lattice]
  simp only [ContinuousLinearEquiv.eq_symm_apply]

variable (m I : IntegralIdeal K) (d : InfinitePlace K → ℝ) (hd : ∀ w, 0 < d w)
variable {R : ℝ} (hr : 0 < R)
variable (hu : ∏ w, d w ^ mult w = (idealNorm I * R ^ finrank ℚ K)⁻¹)

include hu in
theorem scaledCovolume :
    ZLattice.covolume (dilatedLattice (m * I) d hd) volume =
      residueCovolume m / R ^ finrank ℚ K := by
  rw [covolume_dilatedLattice, hu, residueCovolume, ← covolume_residue_lattice I m]
  ring

include hr hu in
theorem scaledCoveringRadius (x : mixedSpace K) :
    ∃ w : dilatedLattice (m * I) d hd, ‖x - w.val‖ ≤ residueRadius m / R := by
  let c (w : InfinitePlace K) := R * d w
  have hc (w) : 0 < c w := mul_pos hr (hd w)
  have he : ∏ w, c w ^ mult w = (idealNorm I)⁻¹ := by
    simp only [c, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, sum_mult_eq, hu]
    have := idealNorm_pos I
    field_simp
  obtain ⟨w, hw⟩ := idealCoveringRadius m I c hc he (R • x)
  obtain ⟨z, hz, he'⟩ := (mem_dilatedLattice _ _ _ _).mp w.property
  let y := placeDilation d hd (mixedEmbedding K z.val)
  have hy : w.val = R • y := by
    rw [← he']
    exact Prod.ext (funext fun _ => mul_smul _ _ _) (funext fun _ => mul_smul _ _ _)
  refine ⟨⟨y, (mem_dilatedLattice _ _ _ y).mpr ⟨z, hz, rfl⟩⟩, ?_⟩
  rw [hy, ← smul_sub, _root_.norm_smul, Real.norm_eq_abs, abs_of_pos hr, mul_comm] at hw
  exact (le_div_iff₀ hr).mpr hw

include hr hu in
theorem sharpIdealLattice {s : Set (mixedSpace K)} (hs : Bornology.IsBounded s)
    (hm : MeasurableSet s) (x : mixedSpace K) :
    |(Nat.card (latticePoints (dilatedLattice (m * I) d hd) x s) : ℝ) *
      (residueCovolume m / R ^ finrank ℚ K) - volume.real s| ≤
        volume.real (cthickening (residueRadius m / R) (frontier s)) := by
  rw [← scaledCovolume m I d hd hu]
  exact sharpLatticeSum _ _ hs hm (scaledCoveringRadius m I d hd hr hu) x

include hr hu in
theorem smoothIdealLattice {f : mixedSpace K → ℂ} {r C : ℝ} (n : ℕ)
    (hf : Function.support f ⊆ closedBall 0 r) (hs : ContDiff ℝ ∞ f)
    (hc : 0 ≤ C) (hb : ∀ x, ‖iteratedFDeriv ℝ (n + 1) f x‖ ≤ C)
    (hR : residueRadius m ≤ R) (x : mixedSpace K) :
    ‖(residueCovolume m / R ^ finrank ℚ K) • latticeSum (dilatedLattice (m * I) d hd) f x -
      ∫ y, f y‖ ≤ volume.real (closedBall (0 : mixedSpace K) (r + 2)) * C *
        (residueRadius m / R) ^ (n + 1) := by
  rw [← scaledCovolume m I d hd hu]
  exact smoothLatticeSum _ volume n hf hs hc hb (div_pos (residueRadius_pos m) hr).le
    ((div_le_one hr).mpr hR) (scaledCoveringRadius m I d hd hr hu) x

end B0198.Arithmetic
