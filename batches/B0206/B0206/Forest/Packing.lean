module

public import B0206.Forest.Facts
public import B0206.Base.Homogeneous.Ball
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

namespace B0206.Forest

open B0206.Base MeasureTheory

variable {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [FiniteDimensional ℝ 𝔤] (σ : Stratification 𝔤)

theorem det_dilation (r : ℝ) : LinearMap.det (σ.dilation r) = r ^ homDim σ := by
  classical
  set b := σ.isInternal.collectedBasis fun j => Module.finBasis ℝ (σ.layer ((j : ℕ) + 1))
  have hb : ∀ a, σ.dilation r (b a) = r ^ ((a.1 : ℕ) + 1) • b a := fun a =>
    σ.dilation_of_mem r (σ.isInternal.collectedBasis_mem _ a)
  have hm : LinearMap.toMatrix b b (σ.dilation r) =
      Matrix.diagonal fun a => r ^ ((a.1 : ℕ) + 1) := by
    ext a a'
    rw [LinearMap.toMatrix_apply, hb, map_smul, b.repr_self, Matrix.diagonal_apply]
    by_cases h : a = a'
    · subst h
      simp
    · simp [h]
  rw [← LinearMap.det_toMatrix b, hm, Matrix.det_diagonal, Fintype.prod_sigma, homDim,
    ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← pow_mul, mul_comm]

theorem det_coordinateDilation (r : ℝ) :
    LinearMap.det (σ.coordinateDilation r : CoordinateSpace 𝔤 →ₗ[ℝ] CoordinateSpace 𝔤) =
      r ^ homDim σ := by
  have e : (σ.coordinateDilation r : CoordinateSpace 𝔤 →ₗ[ℝ] CoordinateSpace 𝔤) =
      ((coordinateEquiv 𝔤 : 𝔤 →ₗ[ℝ] CoordinateSpace 𝔤) ∘ₗ σ.dilation r ∘ₗ
        ((coordinateEquiv 𝔤).symm : CoordinateSpace 𝔤 →ₗ[ℝ] 𝔤)) := by
    ext x
    simp only [ContinuousLinearMap.coe_coe, LinearMap.comp_apply, LinearEquiv.coe_coe,
      σ.coordinateDilation_apply]
  rw [e, LinearMap.det_conj, det_dilation]

def openBall (x : CoordinateSpace 𝔤) (R : ℝ) : Set (CoordinateSpace 𝔤) :=
  {y | σ.coordinateDist x y < R}

variable (h2 : 2 ≤ σ.step)
include h2

theorem isOpen_openBall (x : CoordinateSpace 𝔤) (R : ℝ) : IsOpen (openBall σ x R) :=
  isOpen_lt (continuous_coordinateDist_left σ h2 x) continuous_const

theorem isCompact_closedBall (x : CoordinateSpace 𝔤) {R : ℝ} (hR : 0 < R) :
    IsCompact {y | σ.coordinateDist x y ≤ R} := by
  let _ : HomogeneousGroup (CoordinateSpace 𝔤) σ.horizontalRank := σ.homogeneousGroup h2
  have hc := HomogeneousGroup.isCompact_homogeneousBall (E := CoordinateSpace 𝔤) hR
  have hi := hc.image (σ.continuous_coordinateMul_comp continuous_const continuous_id
    (f := fun _ => x))
  convert hi using 1
  ext y
  constructor
  · intro hy
    refine ⟨σ.coordinateMul (-x) y, ?_, σ.coordinateMul_cancel_left h2 x y⟩
    show σ.coordinateDist 0 (σ.coordinateMul (-x) y) ≤ R
    rw [coordinateDist_zero_neg_mul σ h2]
    exact hy
  · rintro ⟨w, hw, rfl⟩
    have hw' : σ.coordinateDist 0 w ≤ R := hw
    show σ.coordinateDist x (σ.coordinateMul x w) ≤ R
    rw [← σ.coordinateDist_coordinateMul_left h2 x 0 w, σ.coordinateMul_zero_right h2] at hw'
    exact hw'

theorem openBall_eq_preimage (x : CoordinateSpace 𝔤) {R : ℝ} (hR : 0 < R) :
    openBall σ x R = (fun y => σ.coordinateMul (-x) y) ⁻¹'
      ((σ.coordinateDilation R⁻¹) ⁻¹' openBall σ 0 1) := by
  ext y
  simp only [openBall, Set.mem_ofPred_eq, Set.mem_preimage]
  rw [coordinateDist_zero_dilation_neg_mul σ h2 (inv_pos.2 hR), inv_mul_lt_iff₀ hR, mul_one]

theorem volume_openBall (x : CoordinateSpace 𝔤) {R : ℝ} (hR : 0 < R) :
    volume (openBall σ x R) = ENNReal.ofReal (R ^ homDim σ) * volume (openBall σ 0 1) := by
  have hdet : LinearMap.det (σ.coordinateDilation R⁻¹ : CoordinateSpace 𝔤 →ₗ[ℝ]
      CoordinateSpace 𝔤) = R⁻¹ ^ homDim σ := det_coordinateDilation σ R⁻¹
  have hne : LinearMap.det (σ.coordinateDilation R⁻¹ : CoordinateSpace 𝔤 →ₗ[ℝ]
      CoordinateSpace 𝔤) ≠ 0 := by
    rw [hdet]
    exact pow_ne_zero _ (inv_ne_zero hR.ne')
  rw [openBall_eq_preimage σ h2 x hR]
  rw [(σ.measurePreserving_coordinateMul_left h2 (-x)).measure_preimage
    ((isOpen_openBall σ h2 0 1).preimage (σ.coordinateDilation R⁻¹).continuous
      |>.measurableSet.nullMeasurableSet)]
  rw [Measure.addHaar_preimage_continuousLinearMap volume hne, hdet, inv_pow, inv_inv,
    abs_of_pos (pow_pos hR _)]

theorem volume_openBall_pos : 0 < volume (openBall σ 0 1) :=
  (isOpen_openBall σ h2 0 1).measure_pos volume
    ⟨0, show σ.coordinateDist 0 0 < 1 by rw [coordinateDist_self]; norm_num⟩

theorem volume_openBall_lt_top : volume (openBall σ 0 1) < ⊤ :=
  lt_of_le_of_lt (measure_mono fun y (hy : σ.coordinateDist 0 y < 1) =>
    (show σ.coordinateDist 0 y ≤ 1 from hy.le)) (isCompact_closedBall σ h2 0 one_pos).measure_lt_top

theorem card_le_of_separated (Z : Finset (CoordinateSpace 𝔤)) {r : ℝ} (hr : 0 < r)
    (hZ : ∀ z ∈ Z, ∀ z' ∈ Z, z ≠ z' → r ≤ σ.coordinateDist z z') (x : CoordinateSpace 𝔤)
    {R : ℝ} (hR : 0 < R) :
    ((Z.filter fun z => σ.coordinateDist x z < R).card : ℝ) ≤ (2 * R / r + 1) ^ homDim σ := by
  classical
  set Z' := Z.filter fun z => σ.coordinateDist x z < R
  have hr2 : 0 < r / 2 := half_pos hr
  have hdisj : (Z' : Set (CoordinateSpace 𝔤)).PairwiseDisjoint fun z => openBall σ z (r / 2) := by
    intro z hz z' hz' hne
    refine Set.disjoint_left.2 fun y hy hy' => ?_
    have h1 : σ.coordinateDist z z' < r := by
      have := σ.coordinateDist_triangle h2 z y z'
      have hy2 : σ.coordinateDist z' y < r / 2 := hy'
      rw [σ.coordinateDist_comm h2 z' y] at hy2
      have hy1 : σ.coordinateDist z y < r / 2 := hy
      linarith
    exact absurd (hZ z (Finset.mem_filter.1 hz).1 z' (Finset.mem_filter.1 hz').1 hne) (not_le.2 h1)
  have hsub : (⋃ z ∈ Z', openBall σ z (r / 2)) ⊆ openBall σ x (R + r / 2) := by
    intro y hy
    simp only [Set.mem_iUnion] at hy
    obtain ⟨z, hz, hyz⟩ := hy
    have h1 := (Finset.mem_filter.1 hz).2
    have h2' : σ.coordinateDist z y < r / 2 := hyz
    show σ.coordinateDist x y < R + r / 2
    linarith [σ.coordinateDist_triangle h2 x z y]
  have hvol := measure_mono (μ := volume) hsub
  rw [measure_biUnion_finset hdisj fun z _ => (isOpen_openBall σ h2 z _).measurableSet] at hvol
  simp only [volume_openBall σ h2 _ hr2, volume_openBall σ h2 _ (by positivity : 0 < R + r / 2),
    Finset.sum_const, nsmul_eq_mul] at hvol
  have hV0 := (volume_openBall_pos σ h2).ne'
  have hVt := (volume_openBall_lt_top σ h2).ne
  rw [← mul_assoc] at hvol
  have h3 := (ENNReal.mul_le_mul_iff_left hV0 hVt).1 hvol
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
  have hq : (2 * R / r + 1) ^ homDim σ = (R + r / 2) ^ homDim σ / (r / 2) ^ homDim σ := by
    rw [← div_pow]
    congr 1
    field_simp
  rw [hq, le_div_iff₀ (pow_pos hr2 _)]
  exact h3

end B0206.Forest
