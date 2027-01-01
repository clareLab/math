module

public import B0198.Arithmetic.IdealLattice
public import B0198.Arithmetic.CoveringRadius
public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.ConvexBody

public section

namespace B0198.Arithmetic

open Module MeasureTheory Metric NumberField InfinitePlace mixedEmbedding
open scoped NNReal Classical

theorem covolume_linear_image {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (e : E ≃L[ℝ] E) :
    ZLattice.covolume (ZLattice.comap ℝ L e.symm.toLinearMap) μ =
      |LinearMap.det e.toLinearMap| * ZLattice.covolume L μ := by
  let b := Free.chooseBasis ℤ L
  rw [ZLattice.covolume_eq_measure_fundamentalDomain _ _
    (ZLattice.isAddFundamentalDomain (b.ofZLatticeComap ℝ L e.symm.toLinearEquiv) μ),
    ZLattice.covolume_eq_measure_fundamentalDomain L μ (ZLattice.isAddFundamentalDomain b μ)]
  have he := μ.addHaar_image_continuousLinearEquiv e (ZSpan.fundamentalDomain
    (b.ofZLatticeBasis ℝ))
  have h : e '' ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ) =
      ZSpan.fundamentalDomain ((b.ofZLatticeComap ℝ L e.symm.toLinearEquiv).ofZLatticeBasis ℝ) := by
    rw [Basis.ofZLatticeBasis_comap]
    exact ZSpan.map_fundamentalDomain _ e.toLinearEquiv
  rw [← h, measureReal_def, measureReal_def, he, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _)]

variable {K : Type*} [Field K] [NumberField K]

theorem mixed_ball_mem (x : mixedSpace K) (r : ℝ) :
    x ∈ ball (0 : mixedSpace K) r ↔ ∀ w, normAtPlace w x < r := by
  rw [mem_ball_zero_iff, norm_eq_sup'_normAtPlace, Finset.sup'_lt_iff]
  simp

omit [NumberField K] in
theorem mixed_body_mem (x : mixedSpace K) (d : InfinitePlace K → ℝ≥0) :
    x ∈ convexBodyLT K d ↔ ∀ w, normAtPlace w x < d w := by
  constructor
  · intro hx w
    rcases w.isReal_or_isComplex with h | h
    · rw [normAtPlace_apply_of_isReal h]
      exact mem_ball_zero_iff.mp (hx.1 ⟨w, h⟩ (Set.mem_univ _))
    · rw [normAtPlace_apply_of_isComplex h]
      exact mem_ball_zero_iff.mp (hx.2 ⟨w, h⟩ (Set.mem_univ _))
  · intro h
    constructor
    · intro w _
      rw [mem_ball_zero_iff, ← normAtPlace_apply_of_isReal w.property]
      exact h _
    · intro w _
      rw [mem_ball_zero_iff, ← normAtPlace_apply_of_isComplex w.property]
      exact h _

theorem mixed_ball_one (K : Type*) [Field K] [NumberField K] :
    volume.real (ball (0 : mixedSpace K) 1) = convexBodyLTFactor K := by
  have he : ball (0 : mixedSpace K) 1 = convexBodyLT K (fun _ => 1) := by
    ext x
    rw [mixed_ball_mem, mixed_body_mem]; rfl
  rw [measureReal_def, he, convexBodyLT_volume]
  simp

theorem mixed_dilation_det (e : mixedSpace K ≃L[ℝ] mixedSpace K)
    (d : InfinitePlace K → ℝ) (hd : ∀ w, 0 < d w)
    (he : ∀ w x, normAtPlace w (e x) = d w * normAtPlace w x) :
    |LinearMap.det e.toLinearMap| = ∏ w, d w ^ mult w := by
  let t (w : InfinitePlace K) : ℝ≥0 := ⟨d w, (hd w).le⟩
  have hh : e '' ball (0 : mixedSpace K) 1 = convexBodyLT K t := by
    ext y
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [show e x ∈ e '' ball (0 : mixedSpace K) 1 ↔ x ∈ ball 0 1 from
      ⟨fun ⟨_, hy, e'⟩ => e.injective e' ▸ hy, fun h => ⟨x, h, rfl⟩⟩,
      mixed_ball_mem, mixed_body_mem]
    refine forall_congr' fun w => ?_
    rw [he]
    exact (mul_lt_iff_lt_one_right (hd w)).symm
  have h := volume.addHaar_image_continuousLinearEquiv e (ball 0 1)
  apply_fun ENNReal.toReal at h
  rw [hh, convexBodyLT_volume, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _), ← measureReal_def, mixed_ball_one] at h
  have hp : (0 : ℝ) < convexBodyLTFactor K :=
    zero_lt_one.trans_le (by exact_mod_cast one_le_convexBodyLTFactor K)
  apply mul_right_cancel₀ hp.ne'
  rw [h.symm]
  rw [mul_comm]
  congr 1
  rw [ENNReal.coe_toReal, NNReal.coe_prod]
  exact Finset.prod_congr rfl fun w _ => NNReal.coe_pow _ _

end B0198.Arithmetic
