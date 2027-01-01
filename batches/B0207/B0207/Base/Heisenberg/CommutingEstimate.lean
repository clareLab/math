module

public import B0207.Base.Heisenberg.CommutingPart

@[expose] public section

namespace B0207

open MeasureTheory Set ComplexConjugate ContinuousLinearMap
open scoped ContDiff ComplexOrder InnerProductSpace

variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  {F : ℝ × ℝ × ℝ → StrongDual ℂ B} {u : Fin 2 → B} {κ : ℝ}

noncomputable def vectorState (hA : ColumnNormAttained F u κ) (η : ℝ × ℝ × ℝ → ℝ)
    (E : (referenceState hA).GNS →L[ℂ] (referenceState hA).GNS) (y : ℝ × ℝ × ℝ) : ℝ :=
  (⟪gnsCyclicVector (referenceState hA),
    (E * smoothedOperator hA η y) (gnsCyclicVector (referenceState hA))⟫_ℂ).re

def pairingBound (a : Fin 2 → ℝ) (γ : ℝ) (v : ℝ × ℝ) : ℝ :=
  |v.1 * a 0 + v.2 * a 1| + (|v.1| + |v.2|) * γ

structure IsPartitionPiece (hA : ColumnNormAttained F u κ) (hF : Continuous F)
    (hsa : ∀ x b, F x (star b) = conj (F x b))
    (E : (referenceState hA).GNS →L[ℂ] (referenceState hA).GNS) (a : Fin 2 → ℝ) (γ : ℝ) :
    Prop where
  nonneg : 0 ≤ E
  bound : ∀ i, 0 ≤ γ • E - (columnRightMul hA hF hsa i - algebraMap ℝ _ (a i)) * E ∧
    0 ≤ (columnRightMul hA hF hsa i - algebraMap ℝ _ (a i)) * E + γ • E
  commute : ∀ T, (∀ i, Commute T (columnRightMul hA hF hsa i *
    commutatorComplementProjection hA hF hsa)) →
    Commute T (commutatorComplementProjection hA hF hsa) → Commute T E

variable (hA : ColumnNormAttained F u κ) (hF : Continuous F)
  (hsa : ∀ x b, F x (star b) = conj (F x b))
  {η : ℝ × ℝ × ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)

include hF hη hηc in
theorem continuous_vectorState (E : (referenceState hA).GNS →L[ℂ] (referenceState hA).GNS) :
    Continuous (vectorState hA η E) :=
  (continuous_re_inner_mul_apply _ E).comp (continuous_smoothedOperator hA hF hη hηc)

namespace IsPartitionPiece

variable {hA hF hsa} {E : (referenceState hA).GNS →L[ℂ] (referenceState hA).GNS}
  {a : Fin 2 → ℝ} {γ : ℝ}

theorem commute_of_commute (hE : IsPartitionPiece hA hF hsa E a γ)
    {T : (referenceState hA).GNS →L[ℂ] (referenceState hA).GNS}
    (hT : ∀ i, Commute T (columnRightMul hA hF hsa i))
    (hTQ : Commute T (commutatorProjection hA hF hsa)) : Commute T E := by
  have hTP : Commute T (commutatorComplementProjection hA hF hsa) :=
    (Commute.one_right T).sub_right hTQ
  exact hE.commute T (fun i => (hT i).mul_right hTP) hTP

theorem commute_columnRightMul (hE : IsPartitionPiece hA hF hsa E a γ) (i : Fin 2) :
    Commute E (columnRightMul hA hF hsa i) :=
  (hE.commute _ (fun j => commute_columnRightMul_mul_commutatorComplementProjection hA hF hsa i j)
    (commute_columnRightMul_commutatorComplementProjection hA hF hsa i)).symm

theorem commute_gnsStarAlgHom (hE : IsPartitionPiece hA hF hsa E a γ) (c : B) :
    Commute E ((referenceState hA).gnsStarAlgHom c) :=
  (hE.commute_of_commute (fun _ => (commute_gnsRightMul _ _ _ c).symm)
    (commute_commutatorProjection_gnsStarAlgHom hA hF hsa c).symm).symm

include hη hηc in
theorem commute_smoothedOperator (hE : IsPartitionPiece hA hF hsa E a γ) (y : ℝ × ℝ × ℝ) :
    Commute (smoothedOperator hA η y) E :=
  hE.commute_of_commute (fun i => commute_columnOperator_columnRightMul hA hF hsa
    (contDiff_convolutionKernel hη y) (hasCompactSupport_convolutionKernel hηc y) i)
    (commute_commutatorProjection_columnOperator hA hF hsa (contDiff_convolutionKernel hη y)
      (hasCompactSupport_convolutionKernel hηc y)).symm

end IsPartitionPiece

include hF hη hηc in
theorem smoothedOperator_nonneg (hη0 : ∀ y, 0 ≤ η y) (y : ℝ × ℝ × ℝ) :
    0 ≤ smoothedOperator hA η y :=
  columnOperator_nonneg hA hF (contDiff_convolutionKernel hη y)
    (hasCompactSupport_convolutionKernel hηc y) (fun _ => hη0 _)

include hη hηc in
theorem norm_vectorFunctional_mul_segmentIntegral_le
    {E : (referenceState hA).GNS →L[ℂ] (referenceState hA).GNS} {a : Fin 2 → ℝ} {γ : ℝ}
    (hE : IsPartitionPiece hA hF hsa E a γ) (hη0 : ∀ y, 0 ≤ η y) (p : ℝ × ℝ × ℝ) (v : ℝ × ℝ) :
    ‖vectorFunctional (referenceState hA) (E * segmentIntegral hA hF hsa η p v)‖ ≤
      pairingBound a γ v *
        ∫ τ in (0 : ℝ)..1, vectorState hA η E (realHeisenbergMul p (horizontalPoint (τ • v))) := by
  have hc := continuous_segmentIntegrand hA hF hsa hη hηc p v
  have hc' : Continuous fun τ : ℝ => E * (columnRightMulVector hA hF hsa v *
      smoothedOperator hA η (realHeisenbergMul p (horizontalPoint (τ • v)))) :=
    (ContinuousLinearMap.mul ℂ _ E).continuous.comp hc
  have hpath : Continuous fun τ : ℝ => realHeisenbergMul p (horizontalPoint (τ • v)) := by
    unfold realHeisenbergMul horizontalPoint
    fun_prop
  rw [segmentIntegral, mul_intervalIntegral hc, vectorFunctional_intervalIntegral _ hc',
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (Filter.Eventually.of_forall fun τ _ => ?_)
    ((((continuous_vectorState hA hF hη hηc E).comp hpath).const_mul _).intervalIntegrable 0 1)
  exact norm_vectorFunctional_mul_combination_mul_le (referenceState hA) hE.nonneg hE.bound
    hE.commute_columnRightMul hE.commute_gnsStarAlgHom
    (fun i c => (commute_gnsRightMul _ _ _ c)) (smoothedOperator_nonneg hA hF hη hηc hη0 _)
    (hE.commute_smoothedOperator hη hηc _)
    (fun i => commute_columnOperator_columnRightMul hA hF hsa
      (contDiff_convolutionKernel hη _) (hasCompactSupport_convolutionKernel hηc _) i)
    (commute_smoothedOperator_gnsStarAlgHom hA hF hη hηc _) v

include hη hηc in
theorem norm_vectorFunctional_mul_commutatorPathIntegral_le
    {E : (referenceState hA).GNS →L[ℂ] (referenceState hA).GNS} {a : Fin 2 → ℝ} {γ : ℝ}
    (hE : IsPartitionPiece hA hF hsa E a γ) (hη0 : ∀ y, 0 ≤ η y) (x : ℝ × ℝ × ℝ)
    (v w : ℝ × ℝ) :
    ‖vectorFunctional (referenceState hA) (E * commutatorPathIntegral hA hF hsa η x v w)‖ ≤
      pairingBound a γ v *
          (∫ τ in (0 : ℝ)..1, vectorState hA η E (realHeisenbergMul x (horizontalPoint (τ • v)))) +
        pairingBound a γ w * (∫ τ in (0 : ℝ)..1, vectorState hA η E
          (realHeisenbergMul (realHeisenbergMul x (horizontalPoint v))
            (horizontalPoint (τ • w)))) +
        pairingBound a γ (-v) * (∫ τ in (0 : ℝ)..1, vectorState hA η E
          (realHeisenbergMul (realHeisenbergMul (realHeisenbergMul x (horizontalPoint v))
            (horizontalPoint w)) (horizontalPoint (τ • -v)))) +
        pairingBound a γ (-w) * (∫ τ in (0 : ℝ)..1, vectorState hA η E
          (realHeisenbergMul (realHeisenbergMul (realHeisenbergMul (realHeisenbergMul x
            (horizontalPoint v)) (horizontalPoint w)) (horizontalPoint (-v)))
            (horizontalPoint (τ • -w)))) := by
  have h := fun p v => norm_vectorFunctional_mul_segmentIntegral_le hA hF hsa hη hηc hE hη0 p v
  rw [commutatorPathIntegral, mul_add, mul_add, mul_add, vectorFunctional_add,
    vectorFunctional_add, vectorFunctional_add]
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add (h _ _) (h _ _))) (h _ _))) (h _ _))

theorem vectorFunctional_sum {ι : Type*} (s : Finset ι)
    (T : ι → (referenceState hA).GNS →L[ℂ] (referenceState hA).GNS) :
    vectorFunctional (referenceState hA) (∑ k ∈ s, T k) =
      ∑ k ∈ s, vectorFunctional (referenceState hA) (T k) := by
  have h := map_sum (vectorFunctionalCLM (referenceState hA)) T s
  simp only [vectorFunctionalCLM_apply] at h
  exact h

include hη hηc in
theorem norm_heisenbergConvolution_sub_le_sum {n : ℕ}
    {E : Fin n → (referenceState hA).GNS →L[ℂ] (referenceState hA).GNS}
    (hEs : ∑ k, E k = commutatorComplementProjection hA hF hsa) {v w : Fin n → ℝ × ℝ}
    (hvw : ∀ k, commutatorPoint (v k) (w k) = (0, 0, 1)) (x : ℝ × ℝ × ℝ) :
    ‖heisenbergConvolution η F (realHeisenbergMul x (0, 0, 1)) - heisenbergConvolution η F x‖ ≤
      ∑ k, ‖vectorFunctional (referenceState hA)
        (E k * commutatorPathIntegral hA hF hsa η x (v k) (w k))‖ := by
  have hz : commutatorPoint (1, 0) (0, 1) = (0, 0, 1) := by
    simp only [commutatorPoint, mul_one, mul_zero, sub_zero]
  have h1 := vectorFunctional_commutatorPathIntegral hA hF hsa hη hηc x (1, 0) (0, 1)
  rw [hz] at h1
  have hQ := commutatorProjection_mul_commutatorPathIntegral hA hF hsa hη hηc x (1, 0) (0, 1)
  have h2 : commutatorPathIntegral hA hF hsa η x (1, 0) (0, 1) =
      ∑ k, E k * commutatorPathIntegral hA hF hsa η x (v k) (w k) := by
    have e : ∀ k, E k * commutatorPathIntegral hA hF hsa η x (1, 0) (0, 1) =
        E k * commutatorPathIntegral hA hF hsa η x (v k) (w k) := fun k => by
      rw [commutatorPathIntegral_eq hA hF hsa hη hηc (hz.trans (hvw k).symm)]
    simp only [← e]
    rw [← Finset.sum_mul, hEs, commutatorComplementProjection, sub_mul, one_mul, hQ, sub_zero]
  rw [← h1, h2, vectorFunctional_sum]
  exact norm_sum_le _ _

include hF hη hηc in
theorem vectorState_nonneg {E : (referenceState hA).GNS →L[ℂ] (referenceState hA).GNS}
    {a : Fin 2 → ℝ} {γ : ℝ} (hE : IsPartitionPiece hA hF hsa E a γ) (hη0 : ∀ y, 0 ≤ η y)
    (y : ℝ × ℝ × ℝ) : 0 ≤ vectorState hA η E y := by
  have h := norm_vectorFunctional_of_nonneg
    (fun c => (hE.commute_gnsStarAlgHom c).mul_left
      (commute_smoothedOperator_gnsStarAlgHom hA hF hη hηc y c))
    (Commute.mul_nonneg hE.nonneg (smoothedOperator_nonneg hA hF hη hηc hη0 y)
      (hE.commute_smoothedOperator hη hηc y).symm)
  rw [vectorState, ← h]
  exact norm_nonneg _

include hF hη hηc in
theorem sum_vectorState_le {n : ℕ}
    {E : Fin n → (referenceState hA).GNS →L[ℂ] (referenceState hA).GNS}
    (hEs : ∑ k, E k = commutatorComplementProjection hA hF hsa) (hη0 : ∀ y, 0 ≤ η y)
    (y : ℝ × ℝ × ℝ) : ∑ k, vectorState hA η (E k) y ≤ κ * ∫ z, η z := by
  set S := smoothedOperator hA η y
  set ξ := gnsCyclicVector (referenceState hA)
  have hS0 : 0 ≤ S := smoothedOperator_nonneg hA hF hη hηc hη0 y
  have hQS : Commute (commutatorProjection hA hF hsa) S :=
    commute_commutatorProjection_columnOperator hA hF hsa (contDiff_convolutionKernel hη y)
      (hasCompactSupport_convolutionKernel hηc y)
  have hQSπ : ∀ c, Commute (commutatorProjection hA hF hsa * S)
      ((referenceState hA).gnsStarAlgHom c) := fun c =>
    (commute_commutatorProjection_gnsStarAlgHom hA hF hsa c).mul_left
      (commute_smoothedOperator_gnsStarAlgHom hA hF hη hηc y c)
  have hQS0 := norm_vectorFunctional_of_nonneg hQSπ
    (Commute.mul_nonneg (isStarProjection_commutatorProjection hA hF hsa).nonneg hS0 hQS)
  have hsum : ∑ k, vectorState hA η (E k) y =
      (⟪ξ, S ξ⟫_ℂ).re - (⟪ξ, (commutatorProjection hA hF hsa * S) ξ⟫_ℂ).re := by
    simp only [vectorState, ← Complex.re_sum, ← inner_sum, ← _root_.sum_apply,
      ← Finset.sum_mul, hEs, commutatorComplementProjection, sub_mul, one_mul, sub_apply,
      inner_sub_right, Complex.sub_re]
    rfl
  have hv : ⟪ξ, S ξ⟫_ℂ = ((κ * ∫ z, convolutionKernel η y z : ℝ) : ℂ) := by
    have e1 : vectorFunctional (referenceState hA) (columnOperator hA (convolutionKernel η y)) =
        columnDerivative F u (convolutionKernel η y) :=
      vectorFunctional_columnOperator hA hF (contDiff_convolutionKernel hη y)
        (hasCompactSupport_convolutionKernel hηc y)
    have e2 := hA.apply_one_of_nonneg (contDiff_convolutionKernel hη y)
      (hasCompactSupport_convolutionKernel hηc y) (fun _ => hη0 _)
    exact (congrArg (fun f => f 1) e1).trans e2
  rw [hsum, hv, Complex.ofReal_re, integral_convolutionKernel, ← hQS0]
  linarith [norm_nonneg (vectorFunctional (referenceState hA)
    (commutatorProjection hA hF hsa * S))]

end B0207
