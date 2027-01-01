module

public import B0207.Base.Heisenberg.Convolution
public import B0207.Base.Heisenberg.Rigidity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

namespace B0207

open MeasureTheory Set Metric ComplexConjugate ContinuousLinearMap
open scoped ContDiff ComplexOrder InnerProductSpace

section
section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem intervalIntegrable_continuousLinearMap {E G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedAddCommGroup G] [NormedSpace ℂ G] {T : ℝ → E →L[ℂ] G}
    (hT : Continuous T) (a b : ℝ) : IntervalIntegrable T volume a b :=
  hT.intervalIntegrable a b

theorem continuous_continuousLinearMap_of_norm_sub_lt {X : Type*} [PseudoMetricSpace X]
    {T : X → H →L[ℂ] H}
    (h : ∀ x₀, ∀ ε > 0, ∃ δ > 0, ∀ x, dist x x₀ < δ → ‖T x - T x₀‖ < ε) : Continuous T :=
  Metric.continuous_iff.2 fun x₀ ε hε => by
    obtain ⟨δ, hδ, h'⟩ := h x₀ ε hε
    exact ⟨δ, hδ, fun x hx => by rw [dist_eq_norm]; exact h' x hx⟩

end


variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] (ρ : A →ₚ[ℂ] ℂ)

noncomputable def vectorFunctionalCLM : (ρ.GNS →L[ℂ] ρ.GNS) →L[ℂ] StrongDual ℂ A :=
  (ContinuousLinearMap.compL ℂ A ρ.GNS ℂ (innerSL ℂ (gnsCyclicVector ρ))).comp
    ((ContinuousLinearMap.compL ℂ A ρ.GNS ρ.GNS).flip (toGNS ρ))

theorem vectorFunctionalCLM_apply (K : ρ.GNS →L[ℂ] ρ.GNS) :
    vectorFunctionalCLM ρ K = vectorFunctional ρ K :=
  rfl

theorem continuous_vectorFunctional_comp {X : Type*} [TopologicalSpace X]
    {T : X → ρ.GNS →L[ℂ] ρ.GNS} (hT : Continuous T) :
    Continuous fun τ => vectorFunctional ρ (T τ) := by
  have h := (vectorFunctionalCLM ρ).continuous.comp hT
  simp only [Function.comp_def, vectorFunctionalCLM_apply] at h
  exact h

theorem vectorFunctional_intervalIntegral {T : ℝ → ρ.GNS →L[ℂ] ρ.GNS} (hT : Continuous T)
    (a b : ℝ) :
    vectorFunctional ρ (∫ τ in a..b, T τ) = ∫ τ in a..b, vectorFunctional ρ (T τ) := by
  have h := (vectorFunctionalCLM ρ).intervalIntegral_comp_comm
    (intervalIntegrable_continuousLinearMap hT a b)
  simp only [vectorFunctionalCLM_apply] at h
  exact h.symm

end

theorem commute_intervalIntegral {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {T : ℝ → H →L[ℂ] H} (hT : Continuous T) {a b : ℝ} {X : H →L[ℂ] H}
    (h : ∀ τ, Commute (T τ) X) : Commute (∫ τ in a..b, T τ) X := by
  have hi : IntervalIntegrable T volume a b := hT.intervalIntegrable a b
  have e1 : (∫ τ in a..b, T τ) * X = ∫ τ in a..b, T τ * X :=
    (((ContinuousLinearMap.mul ℂ (H →L[ℂ] H)).flip X).intervalIntegral_comp_comm hi).symm
  have e2 : X * (∫ τ in a..b, T τ) = ∫ τ in a..b, X * T τ :=
    ((ContinuousLinearMap.mul ℂ (H →L[ℂ] H) X).intervalIntegral_comp_comm hi).symm
  rw [Commute, SemiconjBy, e1, e2]
  exact intervalIntegral.integral_congr fun τ _ => (h τ).eq

theorem mul_intervalIntegral {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {T : ℝ → H →L[ℂ] H} (hT : Continuous T) (a b : ℝ) (X : H →L[ℂ] H) :
    X * (∫ τ in a..b, T τ) = ∫ τ in a..b, X * T τ :=
  ((ContinuousLinearMap.mul ℂ (H →L[ℂ] H) X).intervalIntegral_comp_comm
    (hT.intervalIntegrable a b)).symm

variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  {F : ℝ × ℝ × ℝ → StrongDual ℂ B} {u : Fin 2 → B} {κ : ℝ}

noncomputable def smoothedOperator (hA : ColumnNormAttained F u κ) (η : ℝ × ℝ × ℝ → ℝ)
    (x : ℝ × ℝ × ℝ) : (referenceState hA).GNS →L[ℂ] (referenceState hA).GNS :=
  columnOperator hA (convolutionKernel η x)

noncomputable def columnRightMulVector (hA : ColumnNormAttained F u κ) (hF : Continuous F)
    (hsa : ∀ x b, F x (star b) = conj (F x b)) (v : ℝ × ℝ) :
    (referenceState hA).GNS →L[ℂ] (referenceState hA).GNS :=
  (v.1 : ℂ) • columnRightMul hA hF hsa 0 + (v.2 : ℂ) • columnRightMul hA hF hsa 1

noncomputable def segmentIntegral (hA : ColumnNormAttained F u κ) (hF : Continuous F)
    (hsa : ∀ x b, F x (star b) = conj (F x b)) (η : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ)
    (v : ℝ × ℝ) : (referenceState hA).GNS →L[ℂ] (referenceState hA).GNS :=
  ∫ τ in (0 : ℝ)..1, columnRightMulVector hA hF hsa v *
    smoothedOperator hA η (realHeisenbergMul p (horizontalPoint (τ • v)))

def commutatorPoint (v w : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (0, 0, v.1 * w.2 - v.2 * w.1)

noncomputable def commutatorPathIntegral (hA : ColumnNormAttained F u κ) (hF : Continuous F)
    (hsa : ∀ x b, F x (star b) = conj (F x b)) (η : ℝ × ℝ × ℝ → ℝ) (x : ℝ × ℝ × ℝ)
    (v w : ℝ × ℝ) : (referenceState hA).GNS →L[ℂ] (referenceState hA).GNS :=
  segmentIntegral hA hF hsa η x v +
    segmentIntegral hA hF hsa η (realHeisenbergMul x (horizontalPoint v)) w +
    segmentIntegral hA hF hsa η
      (realHeisenbergMul (realHeisenbergMul x (horizontalPoint v)) (horizontalPoint w)) (-v) +
    segmentIntegral hA hF hsa η (realHeisenbergMul (realHeisenbergMul
      (realHeisenbergMul x (horizontalPoint v)) (horizontalPoint w)) (horizontalPoint (-v))) (-w)

theorem realHeisenbergMul_commutatorPoint (x : ℝ × ℝ × ℝ) (v w : ℝ × ℝ) :
    realHeisenbergMul (realHeisenbergMul (realHeisenbergMul (realHeisenbergMul x
      (horizontalPoint v)) (horizontalPoint w)) (horizontalPoint (-v))) (horizontalPoint (-w)) =
      realHeisenbergMul x (commutatorPoint v w) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp only [realHeisenbergMul, horizontalPoint, commutatorPoint, Prod.fst_neg,
      Prod.snd_neg] <;> ring

variable (hA : ColumnNormAttained F u κ) (hF : Continuous F)
  (hsa : ∀ x b, F x (star b) = conj (F x b))
  {η : ℝ × ℝ × ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)

include hF hη hηc in
theorem continuous_smoothedOperator : Continuous (smoothedOperator hA η) := by
  suffices h : ∀ x₀ : ℝ × ℝ × ℝ, ∀ ε > 0, ∃ δ > 0, ∀ x, dist x x₀ < δ →
      ‖smoothedOperator hA η x - smoothedOperator hA η x₀‖ < ε from
    continuous_continuousLinearMap_of_norm_sub_lt h
  intro x₀ ε hε
  set K := (fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => realHeisenbergMul p.1 p.2) ''
    (tsupport η ×ˢ closedBall x₀ 1)
  have hK : IsCompact K :=
    (hηc.isCompact.prod (isCompact_closedBall x₀ 1)).image continuous_realHeisenbergMul
  obtain ⟨C, hC⟩ := exists_local_bound_columnOperator hA hF hK
  have hδ : 0 < ε / (2 * (|C| + 1)) := by positivity
  obtain ⟨r, hr, h⟩ := exists_forall_abs_convolutionKernel_sub_lt hη.continuous hηc x₀ hδ
  refine ⟨min r 1, lt_min hr one_pos, fun x hx => ?_⟩
  have hx1 : x ∈ closedBall x₀ 1 := mem_closedBall.2 (hx.le.trans (min_le_right _ _))
  have hs : ContDiff ℝ ∞ ((-1 : ℝ) • convolutionKernel η x₀ + convolutionKernel η x) :=
    ((contDiff_convolutionKernel hη x₀).const_smul (-1 : ℝ)).add (contDiff_convolutionKernel hη x)
  have hsc : HasCompactSupport ((-1 : ℝ) • convolutionKernel η x₀ + convolutionKernel η x) :=
    ((hasCompactSupport_convolutionKernel hηc x₀).mono
      (Function.support_const_smul_subset _ _)).add (hasCompactSupport_convolutionKernel hηc x)
  have hb := hC _ hs hsc (ε / (2 * (|C| + 1)))
    (fun y hy => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [convolutionKernel_eq_zero_of_notMem η hx1 hy,
        convolutionKernel_eq_zero_of_notMem η (mem_closedBall_self zero_le_one) hy, mul_zero,
        add_zero])
    (fun y => by
      have := (h x (hx.trans_le (min_le_left _ _)) y).le
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [neg_one_mul, neg_add_eq_sub]
      exact this)
  rw [columnOperator_smul_add hA hF (contDiff_convolutionKernel hη x₀)
    (hasCompactSupport_convolutionKernel hηc x₀) (contDiff_convolutionKernel hη x)
    (hasCompactSupport_convolutionKernel hηc x)] at hb
  have e : smoothedOperator hA η x - smoothedOperator hA η x₀ =
      (((-1 : ℝ) : ℂ) • columnOperator hA (convolutionKernel η x₀) +
        columnOperator hA (convolutionKernel η x)) := by
    rw [Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul, neg_add_eq_sub]
    rfl
  rw [e]
  calc _ ≤ C * (ε / (2 * (|C| + 1))) := hb
    _ ≤ |C| * (ε / (2 * (|C| + 1))) := mul_le_mul_of_nonneg_right (le_abs_self C) hδ.le
    _ < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith [abs_nonneg C]

theorem columnRightMulVector_neg (v : ℝ × ℝ) :
    columnRightMulVector hA hF hsa (-v) = -columnRightMulVector hA hF hsa v := by
  simp only [columnRightMulVector, Prod.fst_neg, Prod.snd_neg, Complex.ofReal_neg, neg_smul,
    neg_add]

theorem vectorFunctional_columnRightMulVector_mul {ψ : ℝ × ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (v : ℝ × ℝ) :
    vectorFunctional (referenceState hA) (columnRightMulVector hA hF hsa v * columnOperator hA ψ) =
      distributionalDerivative v F ψ := by
  have h1 : ContDiff ℝ 1 ψ := hψ.of_le (by exact_mod_cast le_top)
  have hv : v = v.1 • standardBasis 0 + v.2 • standardBasis 1 := by
    refine Prod.ext ?_ ?_ <;> simp [standardBasis]
  rw [columnRightMulVector, add_mul, smul_mul_assoc, smul_mul_assoc, vectorFunctional_add,
    vectorFunctional_smul, vectorFunctional_smul,
    vectorFunctional_columnRightMul_mul hA hF hsa hψ hψc,
    vectorFunctional_columnRightMul_mul hA hF hsa hψ hψc, coe_smul_strongDual,
    coe_smul_strongDual]
  conv_rhs => rw [hv]
  rw [distributionalDerivative_add_left _ _ hF h1 hψc, distributionalDerivative_smul_left,
    distributionalDerivative_smul_left]
  rfl

include hF hη hηc in
theorem commute_smoothedOperator_gnsStarAlgHom (x : ℝ × ℝ × ℝ) (c : B) :
    Commute (smoothedOperator hA η x) ((referenceState hA).gnsStarAlgHom c) :=
  commute_columnOperator hA hF (contDiff_convolutionKernel hη x)
    (hasCompactSupport_convolutionKernel hηc x) c

theorem commute_columnRightMulVector_gnsStarAlgHom (v : ℝ × ℝ) (c : B) :
    Commute (columnRightMulVector hA hF hsa v) ((referenceState hA).gnsStarAlgHom c) :=
  (((commute_gnsRightMul _ _ _ c).smul_left _).add_left
    ((commute_gnsRightMul _ _ _ c).smul_left _))

include hη hηc in
theorem commute_smoothedOperator_columnRightMulVector (x : ℝ × ℝ × ℝ) (v : ℝ × ℝ) :
    Commute (smoothedOperator hA η x) (columnRightMulVector hA hF hsa v) :=
  (((commute_columnOperator_columnRightMul hA hF hsa (contDiff_convolutionKernel hη x)
    (hasCompactSupport_convolutionKernel hηc x) 0).smul_right _).add_right
    ((commute_columnOperator_columnRightMul hA hF hsa (contDiff_convolutionKernel hη x)
    (hasCompactSupport_convolutionKernel hηc x) 1).smul_right _))

include hη hηc in
theorem continuous_segmentIntegrand (p : ℝ × ℝ × ℝ) (v : ℝ × ℝ) :
    Continuous fun τ : ℝ => columnRightMulVector hA hF hsa v *
      smoothedOperator hA η (realHeisenbergMul p (horizontalPoint (τ • v))) := by
  refine (ContinuousLinearMap.mul ℂ _ (columnRightMulVector hA hF hsa v)).continuous.comp
    ((continuous_smoothedOperator hA hF hη hηc).comp ?_)
  unfold realHeisenbergMul horizontalPoint
  fun_prop

include hη hηc in
theorem hasDerivAt_heisenbergConvolution_line (p : ℝ × ℝ × ℝ) (v : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (fun s => heisenbergConvolution η F (realHeisenbergMul p (horizontalPoint (s • v))))
      (vectorFunctional (referenceState hA) (columnRightMulVector hA hF hsa v *
        smoothedOperator hA η (realHeisenbergMul p (horizontalPoint (t • v))))) t := by
  rw [smoothedOperator, vectorFunctional_columnRightMulVector_mul hA hF hsa
    (contDiff_convolutionKernel hη _) (hasCompactSupport_convolutionKernel hηc _)]
  exact hasDerivAt_heisenbergConvolution hη hηc hF p v t

include hη hηc in
theorem vectorFunctional_segmentIntegral (p : ℝ × ℝ × ℝ) (v : ℝ × ℝ) :
    vectorFunctional (referenceState hA) (segmentIntegral hA hF hsa η p v) =
      heisenbergConvolution η F (realHeisenbergMul p (horizontalPoint v)) -
        heisenbergConvolution η F p := by
  have hc := continuous_segmentIntegrand hA hF hsa hη hηc p v
  rw [segmentIntegral, vectorFunctional_intervalIntegral (referenceState hA) hc,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hasDerivAt_heisenbergConvolution_line hA hF hsa hη hηc p v t)
    (intervalIntegrable_continuousLinearMap
      (continuous_vectorFunctional_comp (referenceState hA) hc) 0 1),
    one_smul, realHeisenbergMul_horizontalPoint_zero]

include hη hηc in
theorem commute_segmentIntegral_gnsStarAlgHom (p : ℝ × ℝ × ℝ) (v : ℝ × ℝ) (c : B) :
    Commute (segmentIntegral hA hF hsa η p v) ((referenceState hA).gnsStarAlgHom c) :=
  commute_intervalIntegral (continuous_segmentIntegrand hA hF hsa hη hηc p v) fun _ =>
    (commute_columnRightMulVector_gnsStarAlgHom hA hF hsa v c).mul_left
      (commute_smoothedOperator_gnsStarAlgHom hA hF hη hηc _ c)

include hη hηc in
theorem vectorFunctional_commutatorPathIntegral (x : ℝ × ℝ × ℝ) (v w : ℝ × ℝ) :
    vectorFunctional (referenceState hA) (commutatorPathIntegral hA hF hsa η x v w) =
      heisenbergConvolution η F (realHeisenbergMul x (commutatorPoint v w)) -
        heisenbergConvolution η F x := by
  rw [commutatorPathIntegral, vectorFunctional_add, vectorFunctional_add, vectorFunctional_add,
    vectorFunctional_segmentIntegral hA hF hsa hη hηc,
    vectorFunctional_segmentIntegral hA hF hsa hη hηc,
    vectorFunctional_segmentIntegral hA hF hsa hη hηc,
    vectorFunctional_segmentIntegral hA hF hsa hη hηc,
    realHeisenbergMul_commutatorPoint]
  abel

include hη hηc in
theorem commute_commutatorPathIntegral_gnsStarAlgHom (x : ℝ × ℝ × ℝ) (v w : ℝ × ℝ) (c : B) :
    Commute (commutatorPathIntegral hA hF hsa η x v w) ((referenceState hA).gnsStarAlgHom c) :=
  (((commute_segmentIntegral_gnsStarAlgHom hA hF hsa hη hηc _ _ c).add_left
    (commute_segmentIntegral_gnsStarAlgHom hA hF hsa hη hηc _ _ c)).add_left
    (commute_segmentIntegral_gnsStarAlgHom hA hF hsa hη hηc _ _ c)).add_left
    (commute_segmentIntegral_gnsStarAlgHom hA hF hsa hη hηc _ _ c)

include hη hηc in
theorem commutatorPathIntegral_eq {v w v' w' : ℝ × ℝ}
    (h : commutatorPoint v w = commutatorPoint v' w') (x : ℝ × ℝ × ℝ) :
    commutatorPathIntegral hA hF hsa η x v w = commutatorPathIntegral hA hF hsa η x v' w' :=
  eq_of_vectorFunctional_eq (commute_commutatorPathIntegral_gnsStarAlgHom hA hF hsa hη hηc x v w)
    (commute_commutatorPathIntegral_gnsStarAlgHom hA hF hsa hη hηc x v' w')
    (by rw [vectorFunctional_commutatorPathIntegral hA hF hsa hη hηc,
      vectorFunctional_commutatorPathIntegral hA hF hsa hη hηc, h])

theorem commute_columnRightMulVector_commutatorProjection (v : ℝ × ℝ) :
    Commute (columnRightMulVector hA hF hsa v) (commutatorProjection hA hF hsa) :=
  commute_starProjection_closedSpanRange_of_mem _
    (add_mem (SMulMemClass.smul_mem _ (columnRightMul_mem_columnAlgebra hA hF hsa 0))
      (SMulMemClass.smul_mem _ (columnRightMul_mem_columnAlgebra hA hF hsa 1)))

include hη hηc in
theorem commutatorProjection_mul_smoothedOperator (x : ℝ × ℝ × ℝ) :
    commutatorProjection hA hF hsa * smoothedOperator hA η x =
      commutatorProjection hA hF hsa * columnOperator hA η :=
  commutatorProjection_mul_columnOperator_comp hA hF hsa (-x) hη hηc

include hη hηc in
theorem commutatorProjection_mul_segmentIntegral (p : ℝ × ℝ × ℝ) (v : ℝ × ℝ) :
    commutatorProjection hA hF hsa * segmentIntegral hA hF hsa η p v =
      columnRightMulVector hA hF hsa v *
        (commutatorProjection hA hF hsa * columnOperator hA η) := by
  rw [segmentIntegral, mul_intervalIntegral (continuous_segmentIntegrand hA hF hsa hη hηc p v)]
  have e : ∀ τ : ℝ, commutatorProjection hA hF hsa * (columnRightMulVector hA hF hsa v *
      smoothedOperator hA η (realHeisenbergMul p (horizontalPoint (τ • v)))) =
      columnRightMulVector hA hF hsa v *
        (commutatorProjection hA hF hsa * columnOperator hA η) := fun τ => by
    rw [← mul_assoc, ← (commute_columnRightMulVector_commutatorProjection hA hF hsa v).eq,
      mul_assoc, commutatorProjection_mul_smoothedOperator hA hF hsa hη hηc]
  simp only [e, intervalIntegral.integral_const, sub_zero, one_smul]

include hη hηc in
theorem commutatorProjection_mul_commutatorPathIntegral (x : ℝ × ℝ × ℝ) (v w : ℝ × ℝ) :
    commutatorProjection hA hF hsa * commutatorPathIntegral hA hF hsa η x v w = 0 := by
  rw [commutatorPathIntegral, mul_add, mul_add, mul_add,
    commutatorProjection_mul_segmentIntegral hA hF hsa hη hηc,
    commutatorProjection_mul_segmentIntegral hA hF hsa hη hηc,
    commutatorProjection_mul_segmentIntegral hA hF hsa hη hηc,
    commutatorProjection_mul_segmentIntegral hA hF hsa hη hηc,
    columnRightMulVector_neg, columnRightMulVector_neg]
  noncomm_ring

end B0207
