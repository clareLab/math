module

public import B0172.Gaussian.Partition
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

namespace B0172

open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace

variable {n d k : ℕ}

theorem map_stdGaussian_of_inner_eq
    (P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (Q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (hPQ : ∀ x t, ⟪P x, t⟫ = ⟪x, Q t⟫) (hQ : ∀ t, ‖Q t‖ = ‖t‖) :
    (stdGaussian (EuclideanSpace ℝ (Fin n))).map P =
      stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  rw [charFun_apply, integral_map P.continuous.aemeasurable
    (Continuous.aestronglyMeasurable (by fun_prop)), charFun_stdGaussian]
  simp_rw [hPQ]
  rw [← charFun_apply, charFun_stdGaussian, hQ]

theorem moment_eq_map_moment
    (P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hP : (stdGaussian (EuclideanSpace ℝ (Fin n))).map P =
      stdGaussian (EuclideanSpace ℝ (Fin d)))
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B) :
    moment B = P (moment (P ⁻¹' B)) := by
  rw [moment, moment, ← hP, setIntegral_map hB (Continuous.aestronglyMeasurable (by fun_prop))
    P.continuous.aemeasurable, P.integral_comp_comm integrable_id_stdGaussian.integrableOn]

theorem measure_preimage_eq
    (P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hP : (stdGaussian (EuclideanSpace ℝ (Fin n))).map P =
      stdGaussian (EuclideanSpace ℝ (Fin d)))
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B) :
    stdGaussian (EuclideanSpace ℝ (Fin n)) (P ⁻¹' B) =
      stdGaussian (EuclideanSpace ℝ (Fin d)) B := by
  rw [← hP, Measure.map_apply P.continuous.measurable hB]

theorem isPartition_preimage
    (P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hP : (stdGaussian (EuclideanSpace ℝ (Fin n))).map P =
      stdGaussian (EuclideanSpace ℝ (Fin d)))
    {B : Fin k → Set (EuclideanSpace ℝ (Fin d))} (hB : IsPartition B) :
    IsPartition fun i ↦ P ⁻¹' B i := by
  refine ⟨fun i ↦ P.continuous.measurable (hB.1 i), ?_⟩
  have h := hB.2
  rw [← hP] at h
  exact ae_of_ae_map P.continuous.aemeasurable h

theorem isPartition_of_preimage
    (P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hP : (stdGaussian (EuclideanSpace ℝ (Fin n))).map P =
      stdGaussian (EuclideanSpace ℝ (Fin d)))
    {B : Fin k → Set (EuclideanSpace ℝ (Fin d))} (hBm : ∀ i, MeasurableSet (B i))
    (hB : IsPartition fun i ↦ P ⁻¹' B i) : IsPartition B := by
  refine ⟨hBm, ?_⟩
  rw [← hP]
  refine (ae_map_iff P.continuous.aemeasurable ?_).2 hB.2
  have h : {y : EuclideanSpace ℝ (Fin d) | ∃! i, y ∈ B i} =
      ⋃ i, (B i ∩ ⋂ j ∈ ({i}ᶜ : Set (Fin k)), (B j)ᶜ) := by
    ext y
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_iInter, mem_compl_iff,
      mem_singleton_iff]
    exact ⟨fun ⟨i, hi, hu⟩ ↦ ⟨i, hi, fun j hj hy ↦ hj (hu j hy)⟩,
      fun ⟨i, hi, hu⟩ ↦ ⟨i, hi, fun j hy ↦ by_contra fun hj ↦ hu j hj hy⟩⟩
  rw [h]
  exact MeasurableSet.iUnion fun i ↦ (hBm i).inter
    (MeasurableSet.biInter (to_countable _) fun j _ ↦ (hBm j).compl)

theorem isPartition_congr {A A' : Fin k → Set (EuclideanSpace ℝ (Fin n))} (hA : IsPartition A)
    (hm : ∀ i, MeasurableSet (A' i))
    (h : ∀ i, A' i =ᵐ[stdGaussian (EuclideanSpace ℝ (Fin n))] A i) : IsPartition A' := by
  refine ⟨hm, ?_⟩
  filter_upwards [hA.2, ae_all_iff.2 fun i ↦ Filter.eventuallyEqSet_iff.1 (h i)] with x hx hxi
  simp_rw [hxi]
  exact hx

noncomputable def orthonormalCoordinates (W : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ W)) :=
  ((stdOrthonormalBasis ℝ W).repr.toContinuousLinearEquiv :
    W →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ W))).comp W.orthogonalProjectionOnto

variable (W : Submodule ℝ (EuclideanSpace ℝ (Fin n)))

theorem inner_orthonormalCoordinates (x : EuclideanSpace ℝ (Fin n))
    (t : EuclideanSpace ℝ (Fin (Module.finrank ℝ W))) :
    ⟪orthonormalCoordinates W x, t⟫ =
      ⟪x, (((stdOrthonormalBasis ℝ W).repr.symm t : W) : EuclideanSpace ℝ (Fin n))⟫ := by
  change ⟪(stdOrthonormalBasis ℝ W).repr (W.orthogonalProjectionOnto x), t⟫ = _
  rw [LinearIsometryEquiv.inner_map_eq_flip,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right (K := W)]

theorem map_stdGaussian_orthonormalCoordinates :
    (stdGaussian (EuclideanSpace ℝ (Fin n))).map (orthonormalCoordinates W) =
      stdGaussian (EuclideanSpace ℝ (Fin (Module.finrank ℝ W))) :=
  map_stdGaussian_of_inner_eq _ _ (inner_orthonormalCoordinates W) fun t ↦
    (stdOrthonormalBasis ℝ W).repr.symm.norm_map t

theorem inner_orthonormalCoordinates_of_mem {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ W)
    (x : EuclideanSpace ℝ (Fin n)) :
    ⟪orthonormalCoordinates W z, orthonormalCoordinates W x⟫ = ⟪z, x⟫ := by
  rw [inner_orthonormalCoordinates]
  change ⟪z, (((stdOrthonormalBasis ℝ W).repr.symm
    ((stdOrthonormalBasis ℝ W).repr (W.orthogonalProjectionOnto x)) : W) :
      EuclideanSpace ℝ (Fin n))⟫ = _
  rw [LinearIsometryEquiv.symm_apply_apply]
  have h := Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (K := W) ⟨z, hz⟩ x
  rw [Submodule.coe_inner] at h
  exact h

theorem norm_orthonormalCoordinates_of_mem {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ W) :
    ‖orthonormalCoordinates W z‖ ^ 2 = ‖z‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    inner_orthonormalCoordinates_of_mem W hz]

theorem norm_orthonormalCoordinates_le (x : EuclideanSpace ℝ (Fin n)) :
    ‖orthonormalCoordinates W x‖ ≤ ‖x‖ := by
  change ‖(stdOrthonormalBasis ℝ W).repr (W.orthogonalProjectionOnto x)‖ ≤ ‖x‖
  rw [LinearIsometryEquiv.norm_map]
  exact Submodule.norm_orthogonalProjectionOnto_apply_le (K := W) x

end B0172
